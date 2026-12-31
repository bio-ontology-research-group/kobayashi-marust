//! The check that every existential without a successor has a witness in the
//! unfolded model: its "recognised" atom must have a finite derivation from an
//! element with the filler (docs section 3b). What is found is kept as a list
//! of derivations in which premises come first, so a later check only repeats
//! those resting on a context that changed.

use super::clauses::NONE;
use super::nodes::Engine;
use super::snapshot::{In, Out, Snap};
use crate::fxhash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;

#[derive(Default)]
pub struct Witnesses {
    found: FxHashMap<(u32, u32), u32>,
    /// In the order found: fact, end of its premises in `premises`, still valid.
    facts: Vec<(u32, u32, u32, bool)>,
    premises: Vec<u32>,
    was_used: Vec<bool>,
    was_shared: Vec<u32>,
    searching: FxHashSet<(u32, u32)>,
    budget: u32,
    /// Base context -> skippable atoms in its label.
    in_base: FxHashMap<u32, Vec<u32>>,
}
impl Snap for Witnesses {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Witnesses { found, facts, premises, was_used, was_shared, searching, budget, in_base } = self;
        found.put(w);
        facts.put(w);
        premises.put(w);
        was_used.put(w);
        was_shared.put(w);
        searching.put(w);
        budget.put(w);
        in_base.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        let (found, facts, premises, was_used) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        let (was_shared, searching, budget, in_base) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        Some(Witnesses { found, facts, premises, was_used, was_shared, searching, budget, in_base })
    }
}
/// Proof of a derivation: `Real` needs none, else the index of the fact.
enum Found {
    Real,
    Fact(u32),
}

impl Engine<'_, '_> {
    /// Has `n` a successor made for `k`? (One shared away is served by a sibling.)
    pub fn has_successor(&self, n: u32, k: u32) -> bool {
        self.z[n].ks.contains(&k)
    }
    /// Depth-first search for a finite derivation of the path atom `a` at `n`.
    /// A fact being searched higher up does not count.
    fn derive(&mut self, used: &[bool], n: u32, a: u32, depth: u32) -> Option<Found> {
        if !self.t.path[a as usize] {
            return Some(Found::Real);
        }
        if let Some(i) = self.witness.found.get(&(n, a)) {
            return Some(Found::Fact(*i));
        }
        if depth == 0 || self.witness.budget == 0 || !self.witness.searching.insert((n, a)) {
            return None;
        }
        self.witness.budget -= 1;
        let mut from = Vec::new();
        let ok = self.derive_step(used, n, a, depth - 1, &mut from);
        self.witness.searching.remove(&(n, a));
        if !ok {
            return None;
        }
        let w = &mut self.witness;
        let id = w.facts.len() as u32;
        w.premises.extend(from);
        w.facts.push((n, a, w.premises.len() as u32, true));
        w.found.insert((n, a), id);
        Some(Found::Fact(id))
    }
    fn premise(&mut self, used: &[bool], n: u32, a: u32, depth: u32, from: &mut Vec<u32>) -> bool {
        match self.derive(used, n, a, depth) {
            Some(Found::Fact(i)) => from.push(i),
            Some(Found::Real) => {}
            None => return false,
        }
        true
    }
    fn derive_step(&mut self, used: &[bool], n: u32, a: u32, depth: u32, from: &mut Vec<u32>) -> bool {
        let t = self.t;
        let (mut skippable, mut rec, mut all) = (0, NONE, true);
        for k in &t.need_of[a as usize] {
            if t.need[*k as usize].rec != NONE {
                skippable += 1;
                rec = t.need[*k as usize].rec;
                all &= self.has_successor(n, *k);
            }
        }
        if skippable > 0 {
            return all || (skippable == 1 && self.has(n, rec) && self.premise(used, n, rec, depth, from));
        }
        let need = self.need(n);
        if need != NONE && (t.need[need as usize].fills.contains(&a) || t.edge_of(need).to_succ.contains(&a)) {
            return true;
        }
        for path in [false, true] {
            for b in &t.implied_by[a as usize] {
                if t.path[*b as usize] == path && self.has(n, *b) && self.premise(used, n, *b, depth, from) {
                    return true;
                }
            }
            for i in 0..self.z[n].ks.len() {
                let (k, c) = (self.z[n].ks[i], self.z[n].tg[i]);
                let Some(sources) = t.edge_of(k).up_from.get(&a) else { continue };
                if c == NONE || self.share(n, i) == 0 {
                    continue;
                }
                for b in sources {
                    if *b != t.bot
                        && t.path[*b as usize] == path
                        && self.has(c, *b)
                        && self.premise(used, c, *b, depth, from)
                    {
                        return true;
                    }
                }
            }
        }
        if need == NONE || self.key_of(n).binary_search(&a).is_err() {
            return false;
        }
        // Sent by the predecessor: every one in use must have it from a finite derivation.
        let Some(sources) = t.edge_of(need).down_from.get(&a) else { return false };
        let mut any = false;
        for i in 0..self.z[n].preds.len() {
            let (p, e) = self.z[n].preds[i];
            if !used.get(p as usize).is_some_and(|u| *u)
                || self.z[p].dead
                || self.z[p].tg[e as usize] != n
                || self.share(p, e as usize) == 0
            {
                continue;
            }
            any = true;
            let ok = [false, true].into_iter().any(|path| {
                sources.iter().any(|b| {
                    t.path[*b as usize] == path && self.has(p, *b) && self.premise(used, p, *b, depth, from)
                })
            });
            if !ok {
                return false;
            }
        }
        any
    }

    fn mark_with_targets(&mut self, n: u32) {
        self.dirty.set(n, true);
        for i in 0..self.z[n].tg.len() {
            let c = self.z[n].tg[i];
            if c != NONE {
                self.dirty.set(c, true);
            }
        }
    }
    /// The (context, existential) pairs in use without a successor and without
    /// a witness found. `used` marks the contexts `nodes`.
    pub fn without_witness(&mut self, nodes: &[u32], used: &[bool]) -> Vec<(u32, u32)> {
        let t = self.t;
        // A predecessor that came into use, or other shares, count as a change.
        for n in nodes {
            if !self.witness.was_used.get(*n as usize).is_some_and(|u| *u) {
                self.mark_with_targets(*n);
            }
        }
        let shared: Vec<u32> = self.shares.keys().copied().collect();
        for n in std::mem::replace(&mut self.witness.was_shared, shared.clone()).into_iter().chain(shared) {
            self.mark_with_targets(n);
        }
        self.witness.was_used = used.to_vec();
        let w = &mut self.witness;
        let mut start = 0;
        for i in 0..w.facts.len() {
            let (n, a, end, valid) = w.facts[i];
            let from = start as usize..end as usize;
            start = end;
            if valid && (self.dirty.get(n) || w.premises[from].iter().any(|j| !w.facts[*j as usize].3)) {
                w.facts[i].3 = false;
                w.found.remove(&(n, a));
            }
        }
        self.dirty.clear();
        let mut without = Vec::new();
        let mut hard = 0;
        for &n in nodes {
            let b = self.z[n].base;
            let mut atoms = match self.witness.in_base.get(&b) {
                Some(v) => v.clone(),
                None => {
                    let v: Vec<u32> = self.label(n).common(&t.skippable).collect();
                    self.witness.in_base.insert(b, v.clone());
                    v
                }
            };
            atoms.extend(self.z[n].delta.iter().filter(|a| t.skippable.has(*a)));
            for a in atoms {
                for &k in &t.need_of[a as usize] {
                    if self.has_successor(n, k) {
                        continue;
                    }
                    let rec = t.need[k as usize].rec;
                    if rec == NONE || !self.has(n, rec) {
                        without.push((n, k));
                        continue;
                    }
                    self.witness.budget = 300;
                    let mut ok = self.derive(used, n, rec, 200).is_some();
                    if !ok && hard < 3000 {
                        hard += 1;
                        self.witness.budget = 20_000;
                        ok = self.derive(used, n, rec, 400).is_some();
                    }
                    if !ok {
                        without.push((n, k));
                    }
                }
            }
        }
        without
    }
    /// Schedules real successors for these pairs. `widely`: also for every other
    /// context in use with the same base context, now and later.
    pub fn give_successors(&mut self, pairs: &[(u32, u32)], nodes: &[u32], widely: bool) -> usize {
        let mut new = 0;
        let mut give = |e: &mut Self, n: u32, k: u32| {
            if e.no_skip.insert((n, k)) {
                e.z[n].wait.push(k);
                e.sched(n);
                new += 1;
            }
        };
        for (n, k) in pairs {
            give(self, *n, *k);
        }
        if widely {
            let mut by_base: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
            for (b, k) in pairs.iter().map(|(n, k)| (self.z[*n].base, *k)).collect::<BTreeSet<_>>().into_iter().take(200) {
                self.no_skip_base.insert((b, k));
                by_base.entry(b).or_default().push(k);
            }
            for n in nodes {
                for k in by_base.get(&self.z[*n].base).into_iter().flatten() {
                    if self.has(*n, self.t.need[*k as usize].q) && !self.has_successor(*n, *k) {
                        give(self, *n, *k);
                    }
                }
            }
        }
        new
    }
}
