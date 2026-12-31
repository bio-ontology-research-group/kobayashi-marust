//! Decisions of a model run (which disjunct, which successors are shared) and
//! the counting rules. Choices are heuristic: the finished model is checked.
//! `certain` is used for proofs and is exact (docs section 6).

use super::clauses::{AtMost, Disj, Pair, NONE};
use super::nodes::{union, Engine};
use super::snapshot::{In, Out, Snap};
use crate::fxhash::{FxHashMap, FxHashSet};

const MERGES: u32 = 12;
/// Cost of a name to avoid.
const UNWANTED: usize = 3_000_000;

/// A choice made in a model run.
#[derive(Clone, Copy)]
pub struct Made {
    /// Heuristic identity of the context, disjunction and alternative; 0 if not to be remembered.
    pub place: u64,
    pub kind: (u32, u32, u32),
}

#[derive(Default)]
pub struct Choices {
    pub made: Vec<Made>,
    pub class_alternative: FxHashMap<(u32, u32), u32>,
    /// Names a class should not get in this run, because they are still open for it.
    pub avoid: FxHashMap<u32, Vec<u32>>,
    /// How often a choice led to a clash: at this place, and at contexts of this type.
    pub clashes: FxHashMap<u64, u32>,
    pub clashes_by_type: FxHashMap<(u32, u32, u32), u32>,
    /// How often successors were merged at a context to keep a pair rule from firing.
    pub merged: FxHashMap<u32, u32>,
    /// Contexts made to see if two successors of a context can be one element.
    pub common: FxHashMap<u32, FxHashSet<u32>>,
    pub cached: Option<(u32, u64)>,
}
impl Snap for Made {
    const LEAST: u64 = 20;
    fn put(&self, w: &mut Out) {
        let Made { place, kind } = self;
        (*place, *kind).put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        let (place, kind) = Snap::get(r)?;
        Some(Made { place, kind })
    }
}
impl Snap for Choices {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Choices { made, class_alternative, avoid, clashes, clashes_by_type, merged, common, cached } = self;
        made.put(w);
        class_alternative.put(w);
        avoid.put(w);
        clashes.put(w);
        clashes_by_type.put(w);
        merged.put(w);
        common.put(w);
        cached.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        let (made, class_alternative, avoid, clashes) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        let (clashes_by_type, merged, common, cached) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        Some(Choices { made, class_alternative, avoid, clashes, clashes_by_type, merged, common, cached })
    }
}

fn mix(h: u64, x: u64) -> u64 {
    let h = (h ^ x).wrapping_mul(1_099_511_628_211);
    h ^ (h >> 31)
}

impl Engine<'_, '_> {
    /// Local consequences of adding `atoms`: a cost, or `None` for a contradiction.
    /// Names to avoid only cost more: one model need not be without all of them.
    pub fn try_add(&self, n: u32, atoms: &[u32]) -> Option<usize> {
        let t = self.t;
        let avoid = self.choice.avoid.get(&n);
        let (mut stack, mut seen, mut extra) = (atoms.to_vec(), atoms.to_vec(), 0);
        while let Some(x) = stack.pop() {
            if x == t.bot {
                return None;
            }
            if avoid.is_some_and(|v| v.binary_search(&x).is_ok()) {
                extra += UNWANTED;
            }
            extra += t.need_of[x as usize].len() * 20;
            let mut add = |y: u32, seen: &mut Vec<u32>| {
                if !self.has(n, y) && !seen.contains(&y) {
                    seen.push(y);
                    stack.push(y);
                }
            };
            for y in &t.implied[x as usize] {
                add(*y, &mut seen);
            }
            for i in &t.horn_of[x as usize] {
                let h = &t.horn[*i as usize];
                if h.body.iter().all(|y| self.has(n, *y) || seen.contains(y)) {
                    add(h.head, &mut seen);
                }
            }
            for l in &t.at_most_of[x as usize] {
                let l = &t.p.at_most[*l as usize];
                if self.neighbours(n, l.role, l.inv, l.d) > l.max as usize {
                    return None;
                }
            }
        }
        Some(seen.len() + extra)
    }
    /// Does `a` lead to a contradiction or a name to avoid?
    fn unwanted(&self, n: u32, a: u32) -> bool {
        self.try_add(n, &[a]).is_none_or(|cost| cost >= UNWANTED)
    }
    /// Can `a` at `n` matter to anything but the clauses at `n`?
    fn observed(&self, n: u32, a: u32) -> bool {
        let need = self.need(n);
        self.t.observed[a as usize] || (need != NONE && self.t.edge_of(need).up_mask.has(a))
    }
    /// How many elements the successor at edge `i` stands for.
    pub fn share(&self, n: u32, i: usize) -> u32 {
        match self.shares.get(&n) {
            Some(w) => w[i],
            None => self.t.need[self.z[n].ks[i] as usize].weight,
        }
    }
    /// Upper count of `r`-successors in `d`.
    pub fn successors(&self, n: u32, role: u32, inv: bool, d: u32) -> usize {
        let z = &self.z[n];
        (0..z.ks.len())
            .filter(|i| {
                self.t.edge_of(z.ks[*i]).to_child(role, inv) && (d == NONE || (z.tg[*i] != NONE && self.has(z.tg[*i], d)))
            })
            .map(|i| self.share(n, i) as usize)
            .sum()
    }
    /// The same with the predecessor, taken to be in `d`.
    fn neighbours(&self, n: u32, role: u32, inv: bool, d: u32) -> usize {
        let need = self.need(n);
        self.successors(n, role, inv, d) + (need != NONE && self.t.edge_of(need).to_parent(role, inv)) as usize
    }
    fn applies(&self, n: u32, l: &AtMost) -> bool {
        l.trig == NONE || self.has(n, l.trig)
    }
    fn violated(&self, n: u32, l: &AtMost) -> bool {
        self.applies(n, l) && self.neighbours(n, l.role, l.inv, l.d) > l.max as usize
    }
    pub fn exceeded(&self, n: u32) -> bool {
        self.t.p.at_most.iter().any(|l| self.violated(n, l))
    }
    fn pair_open(&self, n: u32, g: &Pair) -> bool {
        !self.has(n, g.sat) && self.neighbours(n, g.role, g.inv, g.d) >= 2
    }
    pub fn pairs_open(&self, n: u32) -> bool {
        self.t.p.pairs.iter().any(|g| self.pair_open(n, g))
    }
    pub fn is_open(&self, n: u32, d: &Disj) -> bool {
        d.body.iter().all(|b| self.has(n, *b)) && !d.sat.iter().any(|b| self.has(n, *b))
    }
    /// An alternative of a disjunction without body that has no consequence
    /// anywhere at `n`: the disjunction may be read as true.
    pub fn free_alternative(&self, n: u32, d: &Disj) -> Option<u32> {
        if !d.body.is_empty() {
            return None;
        }
        d.add.iter().copied().find(|a| !self.observed(n, *a) && self.try_add(n, &[*a]) == Some(1))
    }

    /// Two successors are counted as different, and the rule's head is missing.
    fn pair_fires(&self, n: u32, g: &Pair) -> bool {
        !self.has(n, g.sat) && self.successors(n, g.role, g.inv, g.d) >= 2
    }
    /// The head is unnecessary because successors can be shared. (It would ask
    /// for two successors, and so on: a model with less to satisfy is better.)
    fn pair_shared(&self, n: u32, g: &Pair) -> bool {
        self.shared_weights(n).is_some_and(|w| {
            let z = &self.z[n];
            let need = self.need(n);
            let parent = need != NONE && self.t.edge_of(need).to_parent(g.role, g.inv);
            let counts =
                |i: &usize| self.t.edge_of(z.ks[*i]).to_child(g.role, g.inv) && self.has(z.tg[*i], g.d);
            (0..w.len()).filter(counts).map(|i| w[i]).sum::<u32>() + (parent as u32) < 2
        })
    }

    fn place(&mut self, n: u32, q: u32, a: u32) -> u64 {
        let h = match self.choice.cached {
            Some((m, h)) if m == n => h,
            _ => {
                let c = &self.base.ctx[self.z[n].base as usize];
                let h = mix(mix(1_469_598_103_934_665_603, c.need as u64), c.root as u64);
                let h = self.keys[self.z[n].key as usize].iter().fold(h, |h, x| mix(h, *x as u64));
                self.choice.cached = Some((n, h));
                h
            }
        };
        mix(mix(h, q as u64), a as u64)
    }
    fn make(&mut self, place: u64, kind: (u32, u32, u32)) {
        self.choice.made.push(Made { place, kind });
        self.trace.tag = self.choice.made.len() as u32;
    }
    /// Would `choose` add something?
    pub fn undecided(&self, n: u32) -> bool {
        let p = self.t.p;
        let mut free = Vec::new();
        for d in p.disj.iter().filter(|d| self.is_open(n, d)) {
            match self.free_alternative(n, d) {
                Some(a) => free.push(a),
                None => return true,
            }
        }
        (!free.is_empty() && !self.together_free(n, &mut free))
            || p.pairs.iter().any(|g| self.pair_fires(n, g) && !self.pair_shared(n, g))
    }
    /// Are the free alternatives also without consequence when all are true at once?
    fn together_free(&self, n: u32, free: &mut Vec<u32>) -> bool {
        free.sort_unstable();
        free.dedup();
        self.try_add(n, free) == Some(free.len())
    }
    /// Decides one open disjunction of `n`; true if something was added.
    pub fn choose(&mut self, n: u32) -> bool {
        let t = self.t;
        let mut free = Vec::new();
        for (q, d) in t.p.disj.iter().enumerate() {
            if !self.is_open(n, d) {
                continue;
            }
            if let Some(a) = self.free_alternative(n, d) {
                free.push(a);
                continue;
            }
            let (q, need) = (q as u32, self.need(n));
            let mut best: Option<(usize, u32)> = None;
            for a in &d.add {
                let Some(mut cost) = self.try_add(n, &[*a]) else { continue };
                let place = self.place(n, q, *a);
                cost += 1_000_000 * self.choice.clashes.get(&place).copied().unwrap_or(0) as usize;
                let by_type = self.choice.clashes_by_type.get(&(need, q, *a)).copied().unwrap_or(0);
                cost += 1000 * by_type.min(500) as usize;
                if best.is_none_or(|(c, _)| cost < c) {
                    best = Some((cost, *a));
                }
            }
            let Some((_, a)) = best else {
                // Every alternative is contradictory with the facts at hand (and earlier choices).
                let tag = d.body.iter().map(|b| self.trace.of(n, *b)).find(|x| *x != 0);
                let tag = tag.or_else(|| self.z[n].delta.iter().map(|b| self.trace.of(n, b)).find(|x| *x != 0));
                self.trace.tag = tag.unwrap_or(0);
                self.trace.blamed.insert(self.trace.tag);
                self.add(n, t.bot);
                self.trace.tag = 0;
                return true;
            };
            let place = self.place(n, q, a);
            self.make(place, (need, q, a));
            let new = self.add(n, a);
            self.trace.tag = 0;
            if new {
                return true;
            }
        }
        if !free.is_empty() && !self.together_free(n, &mut free) {
            for a in free {
                self.make(0, (NONE, NONE, a));
                let new = self.add(n, a);
                self.trace.tag = 0;
                if new {
                    return true;
                }
            }
        }
        for g in &t.p.pairs {
            if self.pair_fires(n, g) {
                if self.pair_shared(n, g) {
                    continue;
                }
                // Before accepting an unwanted head: can two of them be one element?
                let tried = self.choice.merged.get(&n).copied().unwrap_or(0);
                if tried < MERGES && self.unwanted(n, g.add) {
                    self.choice.merged.insert(n, tried + 1);
                    if self.merge_two(n, g.role, g.inv, g.d) {
                        return true;
                    }
                }
                self.make(0, (NONE, NONE, g.add));
                let new = self.add(n, g.add);
                self.trace.tag = 0;
                if new {
                    return true;
                }
            }
        }
        false
    }

    /// Successors that can be shared. The most specific ones first; a successor
    /// needs `weight` elements with its fillers, and every element kept for
    /// another one that has all of them, and at least the same roles, is one.
    pub fn share_successors(&mut self, n: u32) {
        if let Some(w) = self.shared_weights(n) {
            self.shares.insert(n, w);
        }
    }
    fn shared_weights(&self, n: u32) -> Option<Vec<u32>> {
        let t = self.t;
        let z = &self.z[n];
        let m = z.ks.len();
        let mut w: Vec<u32> = z.ks.iter().map(|k| t.need[*k as usize].weight).collect();
        let size: Vec<usize> = z.tg.iter().map(|x| self.label(*x).count() + self.z[*x].delta.len()).collect();
        let mut order: Vec<usize> = (0..m).collect();
        order.sort_by_key(|i| std::cmp::Reverse((size[*i], w[*i])));
        let mut any = false;
        for (p, &i) in order.iter().enumerate() {
            let need = &t.need[z.ks[i] as usize];
            let served: u32 = order[..p]
                .iter()
                .filter(|j| {
                    w[**j] > 0
                        && t.covers(t.need[z.ks[**j] as usize].edge, need.edge)
                        && !self.z[z.tg[**j]].dead
                        && need.fills.iter().all(|a| self.has(z.tg[**j], *a))
                })
                .map(|j| w[*j])
                .sum();
            if served > 0 {
                w[i] = w[i].saturating_sub(served);
                any = true;
            }
        }
        any.then_some(w)
    }
    /// Key of successor `i` when it is also the element successor `j` stands for.
    fn both(&mut self, n: u32, i: usize, j: usize) -> u32 {
        let z = &self.z[n];
        let (a, b) = (z.tg[i], z.tg[j]);
        let label = self.label(a);
        let extra: Vec<u32> = self.keys[self.z[b].key as usize]
            .iter()
            .chain(&self.t.need[z.ks[j] as usize].fills)
            .copied()
            .filter(|x| !label.has(*x))
            .collect();
        let key = union(&self.key_of(a), &extra);
        self.key(key)
    }
    /// Are there certainly `want` different `r`-successors in `d`? Successors of
    /// one existential are different by its clauses, those of two existentials
    /// if one element cannot be both. `pending`: a common context is not evaluated yet.
    pub fn certain(&mut self, n: u32, role: u32, inv: bool, d: u32, want: usize, pending: &mut bool) -> bool {
        let t = self.t;
        let z = &self.z[n];
        let count = |i: usize| t.need[z.ks[i] as usize].certain as usize;
        let mut ix: Vec<usize> = (0..z.ks.len())
            .filter(|i| {
                t.edge_of(z.ks[*i]).to_child(role, inv) && z.tg[*i] != NONE && (d == NONE || self.has(z.tg[*i], d))
            })
            .collect();
        if ix.iter().map(|i| count(*i)).sum::<usize>() < want || ix.len() > 24 {
            return false;
        }
        ix.sort_by_key(|i| std::cmp::Reverse(count(*i)));
        let size: Vec<usize> = ix.iter().map(|i| count(*i)).collect();
        let m = ix.len();
        let mut apart = vec![0u32; m];
        for x in 0..m {
            for y in 0..m {
                if x == y || apart[x] >> y & 1 != 0 {
                    continue;
                }
                let key = self.both(n, ix[x], ix[y]);
                let c = self.node(self.z[n].ks[ix[x]], key, None);
                if self.z[c].refs == 0 {
                    self.z[c].refs = 1;
                }
                self.choice.common.entry(n).or_default().insert(c);
                if self.z[c].dead {
                    apart[x] |= 1 << y;
                    apart[y] |= 1 << x;
                } else if !self.z[c].init || !self.z[c].todo.is_empty() {
                    self.sched(c);
                    *pending = true;
                }
            }
        }
        fn clique(from: usize, sum: usize, among: u32, want: usize, size: &[usize], apart: &[u32], left: &mut u32) -> bool {
            if sum >= want {
                return true;
            }
            if *left == 0 {
                return false;
            }
            *left -= 1;
            (from..size.len()).any(|x| {
                among >> x & 1 != 0 && clique(x + 1, sum + size[x], among & apart[x], want, size, apart, left)
            })
        }
        clique(0, 0, u32::MAX, want, &size, &apart, &mut 20_000)
    }
    /// Too many successors at `n`: let two be one element, with the roles of the first,
    /// if that is not contradictory.
    pub fn merge_successors(&mut self, n: u32) -> bool {
        let t = self.t;
        for l in &t.p.at_most {
            if self.violated(n, l) {
                return self.merge_two(n, l.role, l.inv, l.d);
            }
        }
        false
    }
    fn merge_two(&mut self, n: u32, role: u32, inv: bool, d: u32) -> bool {
        let t = self.t;
        let z = &self.z[n];
        let mut ix: Vec<usize> = (0..z.ks.len())
            .filter(|i| {
                t.edge_of(z.ks[*i]).to_child(role, inv)
                    && self.share(n, *i) > 0
                    && (d == NONE || self.has(z.tg[*i], d))
            })
            .collect();
        ix.sort_by_key(|i| std::cmp::Reverse(self.share(n, *i)));
        for &i in &ix {
            for &j in &ix {
                let edge = |i: usize| t.need[self.z[n].ks[i] as usize].edge;
                if i == j || self.share(n, i) < self.share(n, j) || !t.covers(edge(i), edge(j)) {
                    continue;
                }
                let key = self.both(n, i, j);
                if key == self.z[self.z[n].tg[i]].key {
                    continue;
                }
                let c = self.node(self.z[n].ks[i], key, None);
                if !self.z[c].init && !self.z[c].dead {
                    self.run(c);
                }
                if self.z[c].dead || self.z[n].dead {
                    continue;
                }
                self.retarget(n, i, key, None);
                return true;
            }
        }
        false
    }

    /// Makes the choices of the contexts below the undecided classes edge by
    /// edge: the successor's alternatives are tried in copies, and one that
    /// clashes with the predecessor is passed over (docs section 6.3d).
    pub fn look_ahead(&mut self, roots: &[u32], most_nodes: usize) {
        let t = self.t;
        let mut seen = FxHashSet::default();
        let mut queue: std::collections::VecDeque<u32> = roots.iter().copied().collect();
        while let Some(n) = queue.pop_front() {
            if self.z.len() > most_nodes || self.stop.is_some() {
                return;
            }
            if !seen.insert(n) || self.z[n].dead || !self.z[n].init {
                continue;
            }
            for _ in 0..400 {
                if self.z[n].dead || !self.choose(n) {
                    break;
                }
                self.sched(n);
                self.drain();
            }
            let mut i = 0;
            while i < self.z[n].ks.len() && !self.z[n].dead {
                let c = self.z[n].tg[i];
                if !self.z[c].dead && self.z[c].init {
                    for _ in 0..40 {
                        let c = self.z[n].tg[i];
                        if self.z[c].dead || self.z[n].dead || self.stop.is_some() {
                            break;
                        }
                        if !(0..t.p.disj.len()).any(|q| self.decide_below(n, i, q)) {
                            break;
                        }
                    }
                    queue.push_back(self.z[n].tg[i]);
                }
                i += 1;
            }
        }
    }
    /// Decides disjunction `q` at the successor for edge `i`; true if it did.
    fn decide_below(&mut self, n: u32, i: usize, q: usize) -> bool {
        let t = self.t;
        let d = &t.p.disj[q];
        let (c, k) = (self.z[n].tg[i], self.z[n].ks[i]);
        if !self.is_open(c, d) || self.free_alternative(c, d).is_some() {
            return false;
        }
        let mut options = Vec::new();
        for (a, sat) in d.add.iter().zip(&d.sat) {
            let Some(cost) = self.try_add(c, &[*a]) else { continue };
            let own = self.has(n, *a) || self.has(n, *sat);
            let place = mix(self.place(n, q as u32, *a), k as u64) | 1;
            let clashes = self.choice.clashes.get(&place).copied().unwrap_or(0) as usize;
            options.push((cost + if own { 0 } else { 500 } + 100_000 * clashes, *a, place));
        }
        options.sort_unstable();
        for (_, a, place) in options {
            let key = union(&self.key_of(c), &[a]);
            let key = self.key(key);
            self.make(place, (NONE, NONE, a));
            let tags = FxHashMap::from_iter([(a, self.trace.tag)]);
            let m = self.node(k, key, Some(&tags));
            self.trace.tag = 0;
            self.z[m].refs += 1;
            if !self.z[m].init || !self.z[m].todo.is_empty() {
                self.run(m);
            }
            self.drain();
            self.z[m].refs -= 1;
            if self.z[m].dead || self.z[n].dead {
                continue;
            }
            let up: Vec<u32> =
                self.z[m].outs.iter().copied().filter(|y| *y != t.bot && !self.has(n, *y)).collect();
            if !up.is_empty() && self.try_add(n, &up).is_none_or(|cost| cost >= UNWANTED) {
                continue;
            }
            self.retarget(n, i, key, Some(&tags));
            self.drain();
            return true;
        }
        false
    }
}
