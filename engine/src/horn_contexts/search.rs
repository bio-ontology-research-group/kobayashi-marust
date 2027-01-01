//! From the Horn fixpoint to the full answer: model runs give upper bounds,
//! case distinctions give more proved facts, until both agree for every class
//! (docs sections 4 and 5).

use super::base::Base;
use super::clauses::{Program, NONE};
use super::choose::Choices;
use super::nodes::{union, Engine, Node};
use super::snapshot::Saved;
use super::tables::Tables;
use super::{timing, Limits, Refusal};
use crate::fxhash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::{Duration, Instant};

/// Result for one class: `None` if unsatisfiable, else its named superclasses.
pub type Answer = Vec<(u32, Option<Vec<u32>>)>;

const PHASES: usize = 8;
const RUNS: usize = 60;
/// Most alternatives opened in one phase, and contexts one look-ahead may add.
const MOST_ALTERNATIVES: usize = 400_000;
const MOST_NEW_NODES: usize = 1_500_000;

#[derive(Default)]
struct State {
    /// Contexts of the classes still undecided, with the superclasses proved so far.
    open: BTreeSet<u32>,
    low: BTreeMap<u32, Vec<u32>>,
    /// Superclasses in every model found so far.
    high: BTreeMap<u32, Vec<u32>>,
    unsat: BTreeSet<u32>,
    /// A model run verified a structure with all individuals.
    individuals: bool,
    /// The shape of structure the check accepted last (`export::verified`): tried first next time.
    stage: usize,
}

/// Classifies every class of `p`, or says why it did not.
pub fn classify(p: &Program, limits: Limits, check: Option<&super::export::Check>) -> Result<Answer, Refusal> {
    let t = Tables::new(p);
    // Was some structure with all individuals of the source verified?
    let mut individuals = false;
    let mut base = Base::new(&t);
    let roots: Vec<u32> = (0..p.atoms as u32).filter(|a| p.class[*a as usize]).collect();
    let mut steps = 0u32;
    for a in &roots {
        base.class(*a);
    }
    while base.step() {
        steps += 1;
        if steps & 0xFFF == 0 {
            limits.exceeded().map_or(Ok(()), Err)?;
        }
    }
    timing(|| format!("base labels: {} contexts", base.ctx.len()));
    let mut contexts: Vec<u32> = (0..base.ctx.len() as u32).filter(|c| base.ctx[*c as usize].need == NONE).collect();
    if let Ok(only) = std::env::var("KM_HORN_CONTEXTS_ROOTS") {
        // For tests: these classes only (the caller refuses an answer without the others).
        let only: Vec<&str> = only.split(',').collect();
        contexts.retain(|c| only.contains(&p.names[base.ctx[*c as usize].root as usize].as_str()));
    }
    let mut answer: BTreeMap<u32, Option<Vec<u32>>> = BTreeMap::new();
    let (mut known, mut choice) = (BTreeMap::new(), Choices::default());
    loop {
        let mut e = Engine::new(&t, base, limits.clone());
        e.choice = choice;
        e.check = check;
        let mut s = State::default();
        e.work_on(&mut s, &contexts, known)?;
        individuals |= s.individuals;
        // Everything about the classes that are left, by the context of the class.
        let class = |n: u32| e.z[n].base;
        let name = |n: u32| e.base.ctx[class(n) as usize].root;
        answer.extend(s.unsat.iter().map(|n| (name(*n), None)));
        let left: Vec<u32> = s.open.iter().map(|n| class(*n)).collect();
        known = BTreeMap::new();
        for (n, low) in std::mem::take(&mut s.low) {
            if s.open.contains(&n) {
                known.insert(class(n), (low, s.high.remove(&n)));
            } else if !s.unsat.contains(&n) {
                answer.insert(name(n), Some(low));
            }
        }
        if left.is_empty() {
            if check.is_some_and(|c| !c.individuals.is_empty()) && !individuals {
                return Err("no checked model with the individuals of the source".into());
            }
            return Ok(answer.into_iter().collect());
        }
        if left.len() >= contexts.len() {
            return Err(format!("{} classes are not decided", left.len()));
        }
        // Few are left: go on with these alone, on a much smaller set of contexts.
        contexts = left;
        choice = Choices { clashes: e.choice.clashes, clashes_by_type: e.choice.clashes_by_type, ..Choices::default() };
        base = e.base;
    }
}

/// Proved superclasses of an undecided class, and those in all models so far.
type Known = BTreeMap<u32, (Vec<u32>, Option<Vec<u32>>)>;

impl State {
    fn proved(&self) -> usize {
        self.unsat.len() + self.low.values().map(Vec::len).sum::<usize>()
    }
    /// Reads off what is proved now; closes classes whose bounds agree.
    fn update(&mut self, e: &Engine) {
        for n in self.open.clone() {
            if e.z[n].dead || e.has(n, e.t.bot) {
                self.unsat.insert(n);
                self.open.remove(&n);
                continue;
            }
            // What an earlier engine proved stays proved.
            let names = union(&e.names(n), self.low.get(&n).map_or(&[], |v| v));
            if self.high.get(&n) == Some(&names) {
                self.open.remove(&n);
            }
            self.low.insert(n, names);
        }
    }
}

/// What a model run reports for a class, and the choices to avoid.
#[derive(Default)]
struct Report {
    classes: Vec<(u32, Vec<u32>)>,
    blamed: Vec<(u64, (u32, u32, u32))>,
    /// The classes were verified in a structure with all individuals.
    individuals: bool,
    /// The shape of the structure that was accepted (`export::verified`).
    stage: usize,
}
const COMPLETE: u64 = 0x4b4d_5f4d_4f44_454c;

/// For tests of what happens when a model run does not end well:
/// `KM_HC_TEST_RUN=<n>:stop` ends the n-th model run of the process (from 1)
/// at once, as a limit reached in the middle does; `<n>:panic` lets it fail;
/// `<n>:damage` changes one bit of the state file while the run is made in
/// place, as a fault of the disk would.
#[derive(Clone, Copy, PartialEq)]
enum Fault {
    Stop,
    Panic,
    Damage,
}
impl Fault {
    fn of_this_run() -> Option<Fault> {
        static RUNS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let asked = std::env::var("KM_HC_TEST_RUN").ok()?;
        let (number, kind) = asked.split_once(':')?;
        let this = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
        (number.parse() == Ok(this)).then_some(())?;
        match kind {
            "stop" => Some(Fault::Stop),
            "panic" => Some(Fault::Panic),
            "damage" => Some(Fault::Damage),
            _ => None,
        }
    }
}
impl Report {
    fn write(&self) -> Vec<u8> {
        let mut v: Vec<u64> = vec![self.classes.len() as u64];
        for (n, names) in &self.classes {
            v.extend([*n as u64, names.len() as u64]);
            v.extend(names.iter().map(|a| *a as u64));
        }
        v.push(self.blamed.len() as u64);
        for (place, (a, b, c)) in &self.blamed {
            v.extend([*place, *a as u64, *b as u64, *c as u64]);
        }
        v.extend([self.individuals as u64, self.stage as u64, COMPLETE]);
        v.iter().flat_map(|x| x.to_le_bytes()).collect()
    }
    fn read(bytes: &[u8]) -> Option<Report> {
        let mut it = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()));
        let mut r = Report::default();
        for _ in 0..it.next()? {
            let (n, len) = (it.next()? as u32, it.next()? as usize);
            let names: Vec<u32> = it.by_ref().take(len).map(|x| x as u32).collect();
            if names.len() != len {
                return None;
            }
            r.classes.push((n, names));
        }
        for _ in 0..it.next()? {
            let place = it.next()?;
            r.blamed.push((place, (it.next()? as u32, it.next()? as u32, it.next()? as u32)));
        }
        r.individuals = it.next()? == 1;
        r.stage = it.next()? as usize;
        (it.next()? == COMPLETE && it.next().is_none()).then_some(r)
    }
}

impl Engine<'_, '_> {
    /// Decides the classes with these contexts, until few or none are left or
    /// nothing helps.
    fn work_on(&mut self, s: &mut State, classes: &[u32], mut known: Known) -> Result<(), Refusal> {
        let start = Instant::now();
        for c in classes {
            let n = self.root(*c);
            if !self.z[n].dead {
                self.run(n);
            }
            s.open.insert(n);
            if let Some((low, high)) = known.remove(c) {
                s.low.insert(n, low);
                if let Some(high) = high {
                    s.high.insert(n, high);
                }
            }
        }
        self.settle()?;
        s.update(self);
        timing(|| {
            let (all, dead) = (self.z.len(), s.unsat.len());
            format!("Horn fixpoint for {} classes: {all} contexts, {dead} classes contradictory", classes.len())
        });
        let few = classes.len() / 40;
        // With few classes a run is cheap, and worth repeating with other choices.
        let time = if s.high.is_empty() { Duration::ZERO } else { start.elapsed() };
        // What the previous phase had reached. If a phase changes nothing, the clashes met
        // so far do not name the disjunctions that matter, and the next one takes all.
        let (mut reached, mut same) = (None, 0);
        for phase in 0..PHASES {
            let now = Some((s.open.len(), s.proved()));
            same = if std::mem::replace(&mut reached, now) == now { same + 1 } else { 0 };
            if s.open.len() <= few || same == 4 {
                break;
            }
            // While deeper case distinctions prove more, the dear look-ahead runs wait:
            // most classes they would work on are contradictory one level further down.
            let mut deepen = false;
            if phase > 0 {
                let before = s.proved();
                self.case_distinctions(s, phase as u32, same > 0)?;
                s.update(self);
                deepen = s.proved() > before && phase + 1 < PHASES;
                timing(|| format!("case distinctions of depth {phase}: {} classes open", s.open.len()));
            } else {
                for _ in 0..2 {
                    let (used, nodes) = self.reachable(&s.open);
                    let pairs = self.without_witness(&nodes, &used);
                    if pairs.is_empty() {
                        break;
                    }
                    self.give_successors(&pairs, &nodes, false);
                    self.settle()?;
                }
                s.update(self);
            }
            self.model_runs(s, phase, if deepen { 1 } else { RUNS }, few, time)?;
            timing(|| format!("model runs of phase {phase}: {} classes open", s.open.len()));
        }
        Ok(())
    }
    /// Runs everything scheduled, or reports the limit that was hit.
    fn settle(&mut self) -> Result<(), Refusal> {
        self.drain();
        self.check_limits();
        self.stop.clone().map_or(Ok(()), Err)
    }
    /// Named superclasses at the context of a class, sorted.
    pub(super) fn names(&self, n: u32) -> Vec<u32> {
        let root = self.base.ctx[self.z[n].base as usize].root;
        let all = self.label(n).iter().chain(self.z[n].delta.iter());
        let mut v: Vec<u32> =
            all.filter(|a| *a != self.t.bot && *a != root && self.t.p.class[*a as usize]).collect();
        v.sort_unstable();
        v
    }
    fn unfinished(&self, n: u32) -> bool {
        let z: &Node = &self.z[n];
        !z.init || !z.todo.is_empty() || !z.wait.is_empty()
    }
    /// Contexts reachable from `from`: flags for all, and the live ones in order.
    fn reachable(&self, from: &BTreeSet<u32>) -> (Vec<bool>, Vec<u32>) {
        let mut used = vec![false; self.z.len()];
        let mut stack: Vec<u32> = from.iter().copied().collect();
        stack.iter().for_each(|n| used[*n as usize] = true);
        while let Some(n) = stack.pop() {
            if self.z[n].dead {
                continue;
            }
            for c in self.z[n].tg.iter().filter(|c| **c != NONE) {
                if !std::mem::replace(&mut used[*c as usize], true) {
                    stack.push(*c);
                }
            }
        }
        let live = (0..used.len() as u32).filter(|n| used[*n as usize] && !self.z[*n].dead).collect();
        (used, live)
    }

    /// Proves more facts at the contexts below the open classes: a context with
    /// an open disjunction gets one copy per alternative, and what holds in all
    /// copies that are not contradictory holds in it. Also counts successors.
    /// Takes the disjunctions met in clashes, or `all` of them.
    fn case_distinctions(&mut self, s: &State, depth: u32, all: bool) -> Result<(), Refusal> {
        let t = self.t;
        let involved: BTreeSet<u32> = if all {
            (0..t.p.disj.len() as u32).collect()
        } else {
            self.choice.clashes_by_type.keys().map(|k| k.1).filter(|q| *q != NONE).collect()
        };
        let mut cases: BTreeMap<(u32, u32), Vec<u32>> = BTreeMap::new();
        self.choice.common.clear();
        let mut count = 0;
        for _ in 0..200 {
            let mut changed = false;
            // Contexts within `depth` nested distinctions of an open class.
            let mut below: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
            for ((n, _), v) in &cases {
                below.entry(*n).or_default().extend(v);
            }
            // Two successors are different if a context for both is contradictory.
            for (n, v) in &self.choice.common {
                below.entry(*n).or_default().extend(v);
            }
            let mut level = vec![u32::MAX; self.z.len()];
            let mut queue: VecDeque<(u32, u32)> = VecDeque::new();
            for n in s.open.iter().filter(|n| !self.z[**n].dead) {
                level[*n as usize] = 0;
                queue.push_back((*n, 0));
            }
            while let Some((n, d)) = queue.pop_front() {
                if d > level[n as usize] || self.z[n].dead {
                    continue;
                }
                for c in self.z[n].tg.iter().filter(|c| **c != NONE) {
                    if level[*c as usize] > d {
                        level[*c as usize] = d;
                        queue.push_front((*c, d));
                    }
                }
                if d < depth {
                    for c in below.get(&n).into_iter().flatten() {
                        if level[*c as usize] > d + 1 {
                            level[*c as usize] = d + 1;
                            queue.push_back((*c, d + 1));
                        }
                    }
                }
            }
            for n in 0..level.len() as u32 {
                if level[n as usize] == u32::MAX || self.z[n].dead || !self.z[n].init {
                    continue;
                }
                let mut hit = false;
                for l in &t.p.at_most {
                    if (l.trig == NONE || self.has(n, l.trig))
                        && !self.has(n, t.bot)
                        && self.certain(n, l.role, l.inv, l.d, l.max as usize + 1, &mut changed)
                    {
                        hit |= self.add(n, t.bot);
                    }
                }
                for g in &t.p.pairs {
                    if !self.has(n, g.sat)
                        && !self.has(n, g.add)
                        && self.certain(n, g.role, g.inv, g.d, 2, &mut changed)
                    {
                        hit |= self.add(n, g.add);
                    }
                }
                if hit {
                    self.sched(n);
                    changed = true;
                }
                if self.has(n, t.bot) || level[n as usize] >= depth {
                    continue;
                }
                for q in &involved {
                    let d = &t.p.disj[*q as usize];
                    if count > MOST_ALTERNATIVES
                        || !self.is_open(n, d)
                        || cases.contains_key(&(n, *q))
                        || self.free_alternative(n, d).is_some()
                    {
                        continue;
                    }
                    let mut v = Vec::with_capacity(d.add.len());
                    for a in &d.add {
                        let c = self.with(n, *a);
                        self.z[c].refs += 1;
                        if !self.z[c].init {
                            self.sched(c);
                        }
                        v.push(c);
                    }
                    count += v.len();
                    cases.insert((n, *q), v);
                    changed = true;
                }
            }
            self.settle()?;
            for ((n, _), copies) in &cases {
                if self.z[*n].dead || self.z[*n].refs == 0 {
                    continue;
                }
                let live: Vec<u32> = copies.iter().copied().filter(|c| !self.z[*c].dead).collect();
                let gained: Vec<u32> = match live.split_first() {
                    None => vec![t.bot],
                    Some((c, rest)) => self.z[*c]
                        .delta
                        .iter()
                        .filter(|a| !self.has(*n, *a) && rest.iter().all(|r| self.has(*r, *a)))
                        .collect(),
                };
                // What every alternative says about the predecessor holds as well.
                let sent: Vec<u32> = match live.split_first() {
                    None => Vec::new(),
                    Some((c, rest)) => {
                        let all = |a: &u32| rest.iter().all(|r| self.z[*r].outs.contains(a));
                        self.z[*c].outs.iter().copied().filter(all).collect()
                    }
                };
                let mut new = false;
                for a in gained {
                    new |= self.add(*n, a);
                }
                for a in sent {
                    new |= self.send_up(*n, a);
                }
                if new {
                    self.sched(*n);
                    changed = true;
                }
            }
            self.settle()?;
            if !changed {
                break;
            }
        }
        Ok(())
    }

    /// Repeated model runs, each in a forked copy of the proved state, until few
    /// classes are left, or for at least `time` while they gain little.
    fn model_runs(&mut self, s: &mut State, phase: usize, runs: usize, few: usize, time: Duration) -> Result<(), Refusal> {
        // Contexts to check even if they do not change: those with something to
        // decide already, and all that are not in use now. A choice can bring
        // such a context into use, and nobody has looked at it.
        let (used, nodes) = self.reachable(&s.open);
        let mut start: Vec<bool> = used.iter().map(|u| !u).collect();
        for n in nodes {
            start[n as usize] =
                self.unfinished(n) || self.undecided(n) || self.exceeded(n) || self.pairs_open(n);
        }
        // The proved state in its file (model runs in place only), which is
        // removed when this is dropped.
        let mut saved = None;
        self.model_runs_from(s, phase, runs, few, time, &start, &mut saved)
    }
    #[allow(clippy::too_many_arguments)]
    fn model_runs_from(
        &mut self,
        s: &mut State,
        phase: usize,
        runs: usize,
        few: usize,
        time: Duration,
        start: &[bool],
        saved: &mut Option<Saved>,
    ) -> Result<(), Refusal> {
        let begin = Instant::now();
        let mut idle = 0;
        for run in 0..runs {
            if s.open.len() <= few || (idle >= if phase > 0 { 2 } else { 1 } && (phase == 0 || begin.elapsed() >= time)) {
                break;
            }
            self.check_limits();
            self.stop.clone().map_or(Ok(()), Err)?;
            let bytes = self.trial(s, start, phase > 0 && run > 0, saved)?;
            let report = Report::read(&bytes).ok_or("a model run ended early")?;
            s.individuals |= report.individuals;
            s.stage = s.stage.max(report.stage);
            let mut gain = 0;
            for (n, names) in report.classes {
                if !s.open.contains(&n) {
                    return Err("a model run answered for a closed class".into());
                }
                let high = match s.high.remove(&n) {
                    None => {
                        gain += 1;
                        names
                    }
                    Some(mut old) => {
                        let before = old.len();
                        old.retain(|a| names.binary_search(a).is_ok());
                        gain += (old.len() < before) as usize;
                        old
                    }
                };
                if s.low.get(&n) == Some(&high) {
                    s.open.remove(&n);
                }
                s.high.insert(n, high);
            }
            let stuck = report.blamed.is_empty() && gain == 0;
            for (place, kind) in report.blamed {
                *self.choice.clashes.entry(place).or_default() += 1;
                if kind.1 != NONE {
                    *self.choice.clashes_by_type.entry(kind).or_default() += 1;
                }
            }
            idle = if gain * 10 >= s.open.len().max(1) { 0 } else { idle + 1 };
            timing(|| format!("  model run {run}: {gain} classes gained, {} open", s.open.len()));
            if stuck {
                break;
            }
        }
        Ok(())
    }

    /// One model run on the proved state, which is the same afterwards: what
    /// the run wrote ([`Report::write`]), or why there is nothing.
    ///
    /// In a forked copy of the process where [`Limits::state`] is `None`. Else
    /// in place: the state is written to a file before the first run of a
    /// series (`saved`) and read back after every run, whatever the run did
    /// and also if a limit stopped it. A file that is not what was written
    /// ends the method (`snapshot`). A run that panics ends the process, here
    /// and in a forked copy alike (the program is built to abort); the
    /// process that started this one then goes on without the method.
    /// Between two runs of a series the caller changes only the two clash
    /// counts of the engine (and `s`, which is no part of it); those are kept
    /// past the reading.
    fn trial(&mut self, s: &State, start: &[bool], ahead: bool, saved: &mut Option<Saved>) -> Result<Vec<u8>, Refusal> {
        let fault = Fault::of_this_run();
        // Read before a copy of the process is made, which must not read the environment.
        super::settings();
        let Some(file) = self.limits.state.clone() else {
            return in_copy(|| self.faulty_model_run(fault, s, start, ahead).write());
        };
        if saved.is_none() {
            let begin = Instant::now();
            let written = self.save(&file)?;
            timing(|| {
                let (size, seconds) = (written.len() >> 20, begin.elapsed().as_secs_f64());
                format!("  proved state written for model runs in place: {size} MiB in {seconds:.1} s")
            });
            *saved = Some(written);
        }
        let Some(written) = saved.as_ref() else { return Err("no state file".into()) };
        let counts = (self.choice.clashes.clone(), self.choice.clashes_by_type.clone());
        let report = self.faulty_model_run(fault, s, start, ahead).write();
        if fault == Some(Fault::Damage) {
            written.flip(written.len() / 2, 0).map_err(|e| e.to_string())?;
        }
        let begin = Instant::now();
        self.restore(written)?;
        if cfg!(test) || std::env::var_os("KM_HC_TRIAL_CHECK").is_some() {
            // What was read is written again: the two files must be the same, byte for byte.
            let same = self.save(&file).and_then(|again| written.same(&again).map_err(|e| e.to_string()));
            if same != Ok(true) {
                return Err(format!("the state read back is not the state written ({same:?})"));
            }
        }
        (self.choice.clashes, self.choice.clashes_by_type) = counts;
        timing(|| format!("  proved state read back in {:.1} s", begin.elapsed().as_secs_f64()));
        Ok(report)
    }

    fn faulty_model_run(&mut self, fault: Option<Fault>, s: &State, start: &[bool], ahead: bool) -> Report {
        match fault {
            None => {}
            // As when a limit is reached in the middle of the run.
            Some(Fault::Stop) => self.stop = Some("stopped by the test switch".into()),
            Some(Fault::Panic) => panic!("a model run failed by the test switch"),
            // Made by the caller, which has the file.
            Some(Fault::Damage) => {}
        }
        self.model_run(s, start, ahead)
    }

    /// Has something at `n` changed since the proved state in which it had nothing to decide?
    fn to_check(&self, n: u32, start: &[bool]) -> bool {
        start.get(n as usize).copied().unwrap_or(true)
            || self.trace.changed.get(n)
            || self.z[n].tg.iter().any(|c| *c != NONE && (*c as usize >= start.len() || self.trace.counted.get(*c)))
    }

    /// Decides everything open below the open classes, then checks every
    /// context that is part of the result. Only classes from which no
    /// unchecked or failed context can be reached are reported.
    fn model_run(&mut self, s: &State, start: &[bool], ahead: bool) -> Report {
        let known = start.len();
        self.trace.on = true;
        for n in &s.open {
            if let Some(high) = s.high.get(n) {
                let mut v: Vec<u32> = high.iter().copied().filter(|a| s.low[n].binary_search(a).is_err()).collect();
                v.sort_unstable();
                if !v.is_empty() {
                    self.choice.avoid.insert(*n, v);
                }
            }
        }
        let roots: Vec<u32> = s.open.iter().copied().collect();
        let mut work = Vec::new();
        if ahead {
            self.look_ahead(&roots, known + MOST_NEW_NODES);
        } else {
            work = self.reachable(&s.open).1;
            work.retain(|n| start.get(*n as usize).copied().unwrap_or(true));
        }
        // Contexts lacking a witness, once the check has been made on the final graph.
        let mut no_witness: Option<Vec<u32>> = None;
        let mut progress = false;
        let mut last: Vec<u32> = Vec::new();
        let mut merges: FxHashMap<u32, u32> = FxHashMap::default();
        let (mut witness_rounds, mut passes) = (0, 0);
        const PASSES: usize = 20;
        while self.stop.is_none() {
            let mut chosen = Vec::new();
            for n in work.drain(..) {
                let z = &self.z[n];
                if z.refs > 0 && !z.dead && z.init && self.choose(n) {
                    self.sched(n);
                    chosen.push(n);
                }
            }
            progress |= !chosen.is_empty();
            self.trace.next_round();
            if chosen.is_empty() && self.queue.is_empty() {
                // Nothing pending: look at everything the classes can reach now.
                let (used, nodes) = self.reachable(&s.open);
                let mut open = Vec::new();
                for n in &nodes {
                    if self.unfinished(*n) {
                        self.sched(*n);
                    } else if self.to_check(*n, start) && !self.trace.quiet.get(*n) {
                        if self.undecided(*n) {
                            open.push(*n);
                        } else {
                            self.trace.quiet.set(*n, true);
                        }
                    }
                }
                if open.is_empty() && self.queue.is_empty() {
                    self.shares.clear();
                    let mut too_many = Vec::new();
                    for n in &nodes {
                        if self.to_check(*n, start) && (self.exceeded(*n) || self.pairs_open(*n)) {
                            self.share_successors(*n);
                            if self.exceeded(*n) && merges.get(n).copied().unwrap_or(0) < 12 {
                                too_many.push(*n);
                            }
                        }
                    }
                    let mut merged = false;
                    for n in &too_many {
                        *merges.entry(*n).or_default() += 1;
                        merged |= !self.z[*n].dead && self.merge_successors(*n);
                    }
                    if merged {
                        self.shares.clear();
                        last.clear();
                        for n in too_many {
                            if !self.z[n].dead {
                                self.sched(n);
                            }
                        }
                        self.drain();
                        continue;
                    }
                    let pairs = self.without_witness(&nodes, &used);
                    witness_rounds += 1;
                    if self.give_successors(&pairs, &nodes, witness_rounds >= 3) == 0 {
                        no_witness = Some(pairs.iter().map(|p| p.0).collect());
                        break;
                    }
                    self.shares.clear();
                    last.clear();
                }
                if ahead && !open.is_empty() && self.queue.is_empty() && passes < PASSES {
                    passes += 1;
                    let before = self.choice.made.len();
                    self.look_ahead(&roots, known + MOST_NEW_NODES);
                    last.clear();
                    if self.choice.made.len() > before || !self.queue.is_empty() {
                        continue;
                    }
                }
                if open == last && self.queue.is_empty() && !progress {
                    break;
                }
                progress = false;
                last.clone_from(&open);
                if !open.is_empty() {
                    work = open;
                    continue;
                }
            }
            self.drain();
            chosen.iter().for_each(|n| self.trace.touch(*n));
            if !(ahead && passes < PASSES) {
                work.clone_from(&self.trace.touched);
            }
        }
        self.report(s, start, no_witness)
    }

    /// What keeps class `n` open after this run (for `KM_TIMING`).
    fn why_open(&self, s: &State, n: u32, failed: &[u32], no_witness: &[u32]) -> String {
        let name = |a: u32| self.t.p.names.get(a as usize).map_or("false", |s| s.as_str());
        let list = |v: &mut dyn Iterator<Item = u32>| v.map(name).collect::<Vec<_>>().join(" ");
        let mut text = format!("    {}: ", name(self.base.ctx[self.z[n].base as usize].root));
        if self.z[n].dead {
            text += "contradictory in this run; choices blamed:";
            for b in self.trace.blamed.iter().filter(|b| **b != 0) {
                let (need, q, a) = self.choice.made[*b as usize - 1].kind;
                let at = self.t.need.get(need as usize).map_or("a class".into(), |k| list(&mut k.fills.iter().copied()));
                let of = self.t.p.disj.get(q as usize).map_or(String::new(), |d| list(&mut d.add.iter().copied()));
                text += &format!(" {} of [{of}] at [{at}] ({b});", name(a));
            }
            return text;
        }
        let names = self.names(n);
        text += &format!("extra [{}]", list(&mut names.iter().copied().filter(|a| s.low[&n].binary_search(a).is_err())));
        if let Some(high) = s.high.get(&n) {
            text += &format!(", extra in all runs [{}]", list(&mut high.iter().copied().filter(|a| s.low[&n].binary_search(a).is_err())));
        }
        for g in self.t.p.pairs.iter().filter(|g| self.has(n, g.add) || self.has(n, g.sat)) {
            let z = &self.z[n];
            let neighbours = (0..z.ks.len()).filter(|i| self.t.edge_of(z.ks[*i]).to_child(g.role, g.inv));
            let show = neighbours.map(|i| {
                let k = &self.t.need[z.ks[i] as usize];
                format!("{}x{}{}", list(&mut k.fills.iter().copied()), self.share(n, i), if self.has(z.tg[i], g.d) { "*" } else { "" })
            });
            text += &format!("; two in {} give {}: {}", name(g.d), name(g.add), show.collect::<Vec<_>>().join(", "));
        }
        let (_, below) = self.reachable(&BTreeSet::from([n]));
        for c in below.iter().filter(|c| failed.binary_search(c).is_ok()).take(3) {
            let z = &self.z[*c];
            let p = self.t.p;
            let disj = p.disj.iter().filter(|d| self.is_open(*c, d) && self.free_alternative(*c, d).is_none());
            text += &format!(
                "; context {c} of {} (key [{}]): unfinished {}, no witness {}, too many {}, pairs {}, open [{}]",
                name(self.base.ctx[z.base as usize].root),
                list(&mut self.keys[z.key as usize].iter().copied()),
                self.unfinished(*c),
                no_witness.contains(c),
                self.exceeded(*c),
                self.pairs_open(*c),
                disj.map(|d| list(&mut d.add.iter().copied())).collect::<Vec<_>>().join(" | "),
            );
        }
        text
    }

    /// The final check of a model run.
    fn report(&mut self, s: &State, start: &[bool], no_witness: Option<Vec<u32>>) -> Report {
        let mut r = Report::default();
        if self.stop.is_some() || !self.queue.is_empty() {
            return r;
        }
        let (used, nodes) = self.reachable(&s.open);
        // The loop can also end with contexts it cannot decide. The other classes
        // are reported all the same, so the witnesses are checked in that case too.
        let no_witness =
            no_witness.unwrap_or_else(|| self.without_witness(&nodes, &used).iter().map(|p| p.0).collect());
        let mut bad = vec![false; self.z.len()];
        no_witness.iter().for_each(|n| bad[*n as usize] = true);
        for n in &nodes {
            bad[*n as usize] |= self.unfinished(*n)
                || self.z[*n].tg.iter().any(|c| *c == NONE || self.z[*c].dead)
                || (self.to_check(*n, start) && (self.undecided(*n) || self.exceeded(*n) || self.pairs_open(*n)));
        }
        let failed: Vec<u32> = (0..bad.len() as u32).filter(|n| bad[*n as usize]).collect();
        if s.open.len() <= 12 {
            for n in &s.open {
                timing(|| self.why_open(s, *n, &failed, &no_witness));
            }
        }
        let mut stack = failed;
        while let Some(n) = stack.pop() {
            for (p, i) in &self.z[n].preds {
                if self.z[*p].tg[*i as usize] == n && !self.z[*p].dead && !bad[*p as usize] {
                    bad[*p as usize] = true;
                    stack.push(*p);
                }
            }
        }
        let mut blamed: FxHashSet<u32> = std::mem::take(&mut self.trace.blamed);
        // The engine's own test of the run chooses the candidates; what is reported for a class is read
        // from the structure the independent check accepted.
        let candidates: Vec<u32> = s.open.iter().copied().filter(|n| !self.z[*n].dead && !bad[*n as usize]).collect();
        for n in s.open.iter().filter(|n| self.z[**n].dead) {
            blamed.insert(self.trace.of(*n, self.t.bot));
        }
        // Which choices to avoid is a heuristic: read from the run as it is.
        for n in &candidates {
            let names = self.names(*n);
            let more = names.iter().filter(|a| s.low[n].binary_search(a).is_err());
            blamed.extend(more.map(|a| self.trace.of(*n, *a)));
        }
        r.classes = match self.check {
            None => candidates.iter().map(|n| (*n, self.names(*n))).collect(),
            Some(check) => {
                // Only a class whose upper bound this run would lower needs a verified model.
                let lowers = |n: &u32| match s.high.get(n) {
                    None => true,
                    Some(old) => {
                        let names = self.names(*n);
                        old.iter().any(|a| names.binary_search(a).is_err())
                    }
                };
                let useful: Vec<u32> = candidates.iter().copied().filter(lowers).collect();
                let root_of: FxHashMap<u32, u32> =
                    s.open.iter().map(|n| (self.base.ctx[self.z[*n].base as usize].root, *n)).collect();
                r.stage = s.stage;
                let (found, individuals) =
                    self.verified(check, &candidates, &useful, &root_of, !s.individuals, &mut r.stage);
                r.individuals = individuals;
                let mut out = Vec::with_capacity(found.len());
                for (n, mut names) in found {
                    // The element must be in the class itself: only then does the structure show the
                    // class satisfiable and not below the classes the element lacks.
                    let root = self.base.ctx[self.z[n].base as usize].root;
                    if names.contains(&root) {
                        names.retain(|a| *a != root);
                        out.push((n, names));
                    }
                }
                out
            }
        };
        let made = &self.choice.made;
        let blamed: BTreeSet<u32> = blamed.into_iter().filter(|b| *b != 0).collect();
        r.blamed = blamed.iter().map(|b| made[*b as usize - 1]).filter(|m| m.place != 0).map(|m| (m.place, m.kind)).collect();
        r
    }
}

/// Runs `f` in a forked copy of this process and returns what it wrote. Must be
/// called while no other thread of the process runs (`super::worker`).
#[cfg(unix)]
fn in_copy(f: impl FnOnce() -> Vec<u8>) -> Result<Vec<u8>, Refusal> {
    use std::io::{Read, Write};
    use std::os::fd::FromRawFd;
    let mut ends = [0; 2];
    // SAFETY: plain system calls; both descriptors are owned by the `File`s below.
    let (mut reader, mut writer, pid) = unsafe {
        if libc::pipe(ends.as_mut_ptr()) != 0 {
            return Err("no pipe for a model run".into());
        }
        let files = (std::fs::File::from_raw_fd(ends[0]), std::fs::File::from_raw_fd(ends[1]));
        (files.0, files.1, libc::fork())
    };
    if pid == 0 {
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).ok();
        let ok = done.is_some_and(|v| writer.write_all(&v).is_ok());
        // SAFETY: ends the copy without running the parent's exit handlers.
        unsafe { libc::_exit(if ok { 0 } else { 1 }) }
    }
    drop(writer);
    if pid < 0 {
        return Err("no memory for a model run".into());
    }
    let mut out = Vec::new();
    let read = reader.read_to_end(&mut out);
    let mut status = 0;
    // SAFETY: waits for the child made above.
    let waited = unsafe { libc::waitpid(pid, &mut status, 0) };
    if read.is_err() || waited != pid || status != 0 {
        return Err(format!("a model run failed (status {status})"));
    }
    Ok(out)
}

/// A system without `fork` makes its model runs in place (`Engine::trial`,
/// [`Limits::state`] is never `None` there).
#[cfg(not(unix))]
fn in_copy(_: impl FnOnce() -> Vec<u8>) -> Result<Vec<u8>, Refusal> {
    Err("a model run needs a copy of the process (fork), which this system does not have".into())
}
