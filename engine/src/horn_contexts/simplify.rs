//! Exact simplification of the prepared Horn clauses (docs/HORN-CONTEXTS.md, section 1).
//!
//! Every step keeps, for each class, the kept atoms in its least model and
//! whether it is contradictory. Internal atoms are merged when they are derived
//! in the same places or used in the same way, and resolved away when all their
//! producers and consumers are plain implications.

use super::clauses::{AtMost, Disj, Exist, Pair, Program, Step, NONE};
use crate::fxhash::FxHashMap;
use std::collections::BTreeMap;

pub struct Simplifier {
    pub keep: Vec<bool>,
    pub names: Vec<String>,
    pub roles: usize,
    pub unary: Vec<(u32, u32)>,
    pub nary: Vec<(Vec<u32>, u32)>,
    pub exist: Vec<Exist>,
    pub steps: Vec<Step>,
    pub sub: Vec<(u32, u32)>,
    pub sub_inv: Vec<(u32, u32)>,
    pub domain: Vec<(u32, u32)>,
    pub range: Vec<(u32, u32)>,
    pub disjoint: Vec<(u32, u32)>,
    pub antisym: Vec<(u32, u32)>,
    pub facts: Vec<u32>,
    pub recm: Vec<(u32, u32)>,
    /// `Q(x) -> r(x,x)`, for the written model only; the atoms are kept.
    pub loops: Vec<(u32, u32)>,
    pub rep: Vec<u32>,
}

fn sorted<T: Ord>(v: &mut Vec<T>) {
    v.sort_unstable();
    v.dedup();
}

impl Simplifier {
    fn n(&self) -> usize {
        self.names.len()
    }
    /// Falsity has the index `n`, after all atoms; clauses store `NONE`.
    fn ix(&self, a: u32) -> usize {
        if a == NONE {
            self.n()
        } else {
            a as usize
        }
    }
    fn find(&mut self, a: u32) -> u32 {
        if a == NONE {
            return NONE;
        }
        let mut a = a;
        while self.rep[a as usize] != a {
            let p = self.rep[self.rep[a as usize] as usize];
            self.rep[a as usize] = p;
            a = p;
        }
        a
    }

    /// Applies the merges; removes duplicates and tautologies.
    fn normalise(&mut self) {
        let mut unary = std::mem::take(&mut self.unary);
        for p in &mut unary {
            *p = (self.find(p.0), self.find(p.1));
        }
        let mut nary = Vec::new();
        for (mut b, h) in std::mem::take(&mut self.nary) {
            for a in &mut b {
                *a = self.find(*a);
            }
            sorted(&mut b);
            let h = self.find(h);
            if b.binary_search(&h).is_ok() {
                continue;
            }
            if b.len() == 1 && h != NONE {
                unary.push((b[0], h));
            } else {
                nary.push((b, h));
            }
        }
        unary.retain(|p| p.0 != p.1);
        sorted(&mut unary);
        sorted(&mut nary);
        (self.unary, self.nary) = (unary, nary);
        // Equal existentials of one atom: the upper counts add up, the larger certain count stays.
        let mut e: BTreeMap<(u32, u32, bool, Vec<u32>, u32), (u32, u32)> = BTreeMap::new();
        for mut x in std::mem::take(&mut self.exist) {
            for f in &mut x.fills {
                *f = self.find(*f);
            }
            sorted(&mut x.fills);
            let c = e.entry((self.find(x.q), x.role, x.inv, x.fills, self.find(x.rec))).or_default();
            *c = (c.0 + x.weight, c.1.max(x.certain));
        }
        self.exist = e
            .into_iter()
            .map(|((q, role, inv, fills, rec), (weight, certain))| Exist { q, role, inv, fills, rec, weight, certain })
            .collect();
        let mut steps = std::mem::take(&mut self.steps);
        for s in &mut steps {
            (s.x, s.d) = (self.find(s.x), self.find(s.d));
        }
        sorted(&mut steps);
        self.steps = steps;
        for domain in [true, false] {
            let mut v = std::mem::take(if domain { &mut self.domain } else { &mut self.range });
            for p in &mut v {
                p.1 = self.find(p.1);
            }
            sorted(&mut v);
            *(if domain { &mut self.domain } else { &mut self.range }) = v;
        }
        let mut facts = std::mem::take(&mut self.facts);
        for f in &mut facts {
            *f = self.find(*f);
        }
        sorted(&mut facts);
        self.facts = facts;
    }

    fn size(&self) -> usize {
        self.unary.len() + self.nary.len() + self.exist.len() + self.steps.len()
    }

    /// Drops clauses with a body atom nobody makes or a head atom nobody reads.
    fn drop_dead(&mut self) {
        loop {
            let n = self.n();
            let (mut made, mut read) = (vec![false; n + 1], vec![false; n + 1]);
            read[n] = true;
            for (i, k) in self.keep.iter().enumerate() {
                if *k {
                    (made[i], read[i]) = (true, true);
                }
            }
            for f in &self.facts {
                made[*f as usize] = true;
            }
            for (_, d) in self.domain.iter().chain(&self.range) {
                made[*d as usize] = true;
            }
            for (a, b) in &self.unary {
                (made[*b as usize], read[*a as usize]) = (true, true);
            }
            for (b, h) in &self.nary {
                made[self.ix(*h)] = true;
                b.iter().for_each(|a| read[*a as usize] = true);
            }
            for e in &self.exist {
                read[e.q as usize] = true;
                e.fills.iter().for_each(|f| made[*f as usize] = true);
            }
            for s in &self.steps {
                (made[s.d as usize], read[s.x as usize]) = (true, true);
            }
            let before = self.size();
            self.unary.retain(|(a, b)| made[*a as usize] && read[*b as usize]);
            self.nary.retain(|(b, h)| (*h == NONE || read[*h as usize]) && b.iter().all(|a| made[*a as usize]));
            self.exist.retain(|e| made[e.q as usize]);
            self.steps.retain(|s| made[s.x as usize] && read[s.d as usize]);
            for e in &mut self.exist {
                e.fills.retain(|f| read[*f as usize]);
            }
            self.domain.retain(|p| read[p.1 as usize]);
            self.range.retain(|p| read[p.1 as usize]);
            self.facts.retain(|f| read[*f as usize]);
            if before == self.size() {
                return;
            }
        }
    }

    /// Merges atoms on a cycle of implications.
    fn merge_cycles(&mut self) -> bool {
        let n = self.n();
        let mut start = vec![0usize; n + 1];
        for (a, _) in &self.unary {
            start[*a as usize + 1] += 1;
        }
        for i in 0..n {
            start[i + 1] += start[i];
        }
        // `unary` is sorted by its first component after `normalise`
        let mut edges = self.unary.clone();
        edges.sort_unstable();
        let (mut index, mut low) = (vec![0u32; n], vec![0u32; n]);
        let mut on = vec![false; n];
        let (mut stack, mut count, mut changed) = (Vec::new(), 0u32, false);
        for s in 0..n {
            if index[s] != 0 || start[s] == start[s + 1] {
                continue;
            }
            let mut frames = vec![(s, start[s])];
            count += 1;
            (index[s], low[s], on[s]) = (count, count, true);
            stack.push(s);
            while let Some(&mut (v, ref mut i)) = frames.last_mut() {
                if *i < start[v + 1] {
                    let w = edges[*i].1 as usize;
                    *i += 1;
                    if index[w] == 0 {
                        count += 1;
                        (index[w], low[w], on[w]) = (count, count, true);
                        stack.push(w);
                        frames.push((w, start[w]));
                    } else if on[w] {
                        low[v] = low[v].min(index[w]);
                    }
                    continue;
                }
                frames.pop();
                if let Some((p, _)) = frames.last() {
                    low[*p] = low[*p].min(low[v]);
                }
                if low[v] == index[v] {
                    let at = stack.iter().rposition(|w| *w == v).unwrap();
                    let comp = stack.split_off(at);
                    comp.iter().for_each(|w| on[*w] = false);
                    let r = *comp.iter().find(|w| self.keep[**w]).unwrap_or(&comp[0]);
                    for w in comp {
                        if w != r && !self.keep[w] {
                            self.rep[w] = r as u32;
                            changed = true;
                        }
                    }
                }
            }
        }
        changed
    }

    /// Merges internal atoms with equal consumers (`by_use`) or equal producers:
    /// the greatest partition stable under the clauses.
    fn merge_equal(&mut self, by_use: bool) -> bool {
        let n = self.n();
        let mut block = vec![0u32; n + 1];
        let mut blocks = 1u32;
        for (i, b) in block.iter_mut().enumerate() {
            if i == n || self.keep[i] {
                *b = blocks;
                blocks += 1;
            }
        }
        loop {
            let of = |a: u32| block[self.ix(a)];
            let mut sig: Vec<Vec<Vec<u32>>> = vec![Vec::new(); n + 1];
            if by_use {
                for (a, b) in &self.unary {
                    sig[*a as usize].push(vec![0, of(*b)]);
                }
                for (b, h) in &self.nary {
                    for a in b {
                        let mut s = vec![1, of(*h)];
                        s.extend(b.iter().filter(|c| *c != a));
                        sig[*a as usize].push(s);
                    }
                }
                for e in &self.exist {
                    let mut f: Vec<u32> = e.fills.iter().map(|f| of(*f)).collect();
                    sorted(&mut f);
                    let mut s = vec![2, e.role, e.inv as u32, e.rec, e.certain];
                    s.extend(f);
                    sig[e.q as usize].push(s);
                }
                for s in &self.steps {
                    sig[s.x as usize].push(vec![3, s.down as u32, s.role, of(s.d)]);
                }
            } else {
                for (a, b) in &self.unary {
                    sig[*b as usize].push(vec![0, of(*a)]);
                }
                for (b, h) in &self.nary {
                    let mut s: Vec<u32> = b.iter().map(|a| of(*a)).collect();
                    sorted(&mut s);
                    s.insert(0, 1);
                    sig[self.ix(*h)].push(s);
                }
                for (i, e) in self.exist.iter().enumerate() {
                    for f in &e.fills {
                        sig[*f as usize].push(vec![2, i as u32]);
                    }
                }
                for s in &self.steps {
                    sig[s.d as usize].push(vec![3, s.down as u32, s.role, of(s.x)]);
                }
                for (r, d) in &self.domain {
                    sig[*d as usize].push(vec![4, *r]);
                }
                for (r, d) in &self.range {
                    sig[*d as usize].push(vec![5, *r]);
                }
                for f in &self.facts {
                    sig[*f as usize].push(vec![6]);
                }
            }
            let mut number: FxHashMap<(u32, Vec<Vec<u32>>), u32> = FxHashMap::default();
            let next: Vec<u32> = sig
                .into_iter()
                .enumerate()
                .map(|(i, mut s)| {
                    sorted(&mut s);
                    let k = number.len() as u32;
                    *number.entry((block[i], s)).or_insert(k)
                })
                .collect();
            let count = number.len() as u32;
            block = next;
            if count == blocks {
                break;
            }
            blocks = count;
        }
        let mut first = vec![NONE; blocks as usize];
        let mut changed = false;
        for i in 0..n {
            if self.rep[i] != i as u32 {
                continue;
            }
            let f = &mut first[block[i] as usize];
            if *f == NONE {
                *f = i as u32;
            } else if !self.keep[i] && !self.keep[*f as usize] {
                self.rep[i] = *f;
                changed = true;
            }
        }
        changed
    }

    /// Resolves away internal atoms between plain implications.
    fn resolve(&mut self) -> bool {
        const SLACK: usize = 2;
        let n = self.n();
        let (mut into, mut from) = (vec![Vec::new(); n], vec![Vec::new(); n]);
        for (a, b) in &self.unary {
            into[*b as usize].push(*a);
            from[*a as usize].push(*b);
        }
        // made or read by something other than an implication
        let (mut made, mut read) = (vec![false; n], vec![false; n]);
        for f in &self.facts {
            made[*f as usize] = true;
        }
        for (_, d) in self.domain.iter().chain(&self.range) {
            made[*d as usize] = true;
        }
        for e in &self.exist {
            read[e.q as usize] = true;
            e.fills.iter().for_each(|f| made[*f as usize] = true);
        }
        for (b, h) in &self.nary {
            if *h != NONE {
                made[*h as usize] = true;
            }
            b.iter().for_each(|a| read[*a as usize] = true);
        }
        for s in &self.steps {
            made[s.d as usize] = true;
            read[s.x as usize] = true;
        }
        let (mut lock, mut gone) = (vec![false; n], vec![false; n]);
        let (mut add, mut changed) = (Vec::new(), false);
        for q in 0..n {
            let (p, c) = (&into[q], &from[q]);
            if self.keep[q] || lock[q] || (p.is_empty() && c.is_empty()) {
                continue;
            }
            let free = |a: u32| !gone[a as usize] && !lock[a as usize];
            if !made[q] && !read[q] && p.len() * c.len() <= p.len() + c.len() + SLACK {
                if p.iter().chain(c).any(|a| gone[*a as usize]) {
                    continue;
                }
                for a in p {
                    for b in c {
                        add.push((*a, *b));
                    }
                }
                p.iter().chain(c).for_each(|a| lock[*a as usize] = true);
                gone[q] = true;
                changed = true;
            } else {
                let twin = if !made[q] && p.len() == 1 && free(p[0]) {
                    p[0]
                } else if !read[q] && c.len() == 1 && free(c[0]) {
                    c[0]
                } else {
                    continue;
                };
                if self.rep[q] == q as u32 {
                    self.rep[q] = twin;
                    (lock[q], lock[twin as usize]) = (true, true);
                    changed = true;
                }
            }
        }
        self.unary.retain(|(a, b)| !gone[*a as usize] && !gone[*b as usize]);
        self.unary.extend(add);
        changed
    }

    fn atoms_used(&self) -> usize {
        let mut m = vec![false; self.n() + 1];
        self.mark(&mut m);
        m.iter().filter(|x| **x).count()
    }
    fn mark(&self, m: &mut [bool]) {
        let mut a = |x: u32| {
            if x != NONE {
                m[x as usize] = true
            }
        };
        for (x, y) in &self.unary {
            a(*x);
            a(*y);
        }
        for (b, h) in &self.nary {
            b.iter().for_each(|x| a(*x));
            a(*h);
        }
        for e in &self.exist {
            a(e.q);
            e.fills.iter().for_each(|x| a(*x));
        }
        for s in &self.steps {
            a(s.x);
            a(s.d);
        }
        self.domain.iter().chain(&self.range).for_each(|p| a(p.1));
        self.facts.iter().for_each(|x| a(*x));
    }
}

/// Simplifies and renumbers.
pub fn simplify(mut s: Simplifier, disj: Vec<Disj>, pairs: Vec<Pair>, at_most: Vec<AtMost>) -> Program {
    let n = s.n();
    let class: Vec<bool> = s.names.iter().map(|x| !super::clauses::internal(x)).collect();
    s.drop_dead();
    // The automaton recogniser feeds the one the existential reads only if something else needs the automaton.
    let mut read = vec![false; n];
    s.unary.iter().for_each(|p| read[p.0 as usize] = true);
    s.nary.iter().for_each(|c| c.0.iter().for_each(|a| read[*a as usize] = true));
    s.steps.iter().for_each(|t| read[t.x as usize] = true);
    for (m, rec) in std::mem::take(&mut s.recm) {
        if read[m as usize] {
            s.unary.push((m, rec));
        }
    }
    for e in &s.exist {
        if e.rec != NONE {
            s.keep[e.rec as usize] = true;
        }
    }
    s.rep = (0..n as u32).collect();
    s.normalise();
    for _ in 0..30 {
        let before = (s.atoms_used(), s.unary.len() + s.nary.len() + s.steps.len());
        s.drop_dead();
        if s.merge_cycles() {
            s.normalise();
        }
        if s.resolve() {
            s.normalise();
        }
        for by_use in [true, false] {
            if s.merge_equal(by_use) {
                s.normalise();
            }
        }
        if before == (s.atoms_used(), s.unary.len() + s.nary.len() + s.steps.len()) {
            break;
        }
    }
    let mut used = vec![false; n + 1];
    s.mark(&mut used);
    let mut id = vec![NONE; n];
    let mut p = Program { roles: s.roles, ..Program::default() };
    for i in 0..n {
        if used[i] || s.keep[i] {
            id[i] = p.names.len() as u32;
            p.names.push(s.names[i].clone());
            p.class.push(class[i]);
            p.path.push(false);
        }
    }
    p.atoms = p.names.len();
    let bot = p.bot();
    for i in 0..n {
        let name = &s.names[i];
        let marker = name.starts_with("__") && !name.strip_prefix("__not__").is_some_and(|r| !r.starts_with("__"));
        let r = s.find(i as u32);
        if marker && id[r as usize] != NONE {
            p.path[id[r as usize] as usize] = true;
        }
    }
    let loops: Vec<(u32, u32)> = std::mem::take(&mut s.loops).into_iter().map(|(q, r)| (s.find(q), r)).collect();
    p.loops = loops.into_iter().filter(|(q, _)| id[*q as usize] != NONE).map(|(q, r)| (id[q as usize], r)).collect();
    let m = |a: u32| if a == NONE { NONE } else { id[a as usize] };
    let head = |a: u32| if a == NONE { bot } else { id[a as usize] };
    let all = |v: &[u32]| v.iter().map(|a| m(*a)).collect::<Vec<u32>>();
    p.unary = s.unary.iter().map(|(a, b)| (m(*a), m(*b))).collect();
    p.nary = s.nary.iter().map(|(b, h)| (all(b), head(*h))).collect();
    p.exist = s.exist.iter().map(|e| Exist { q: m(e.q), fills: all(&e.fills), rec: m(e.rec), ..e.clone() }).collect();
    p.steps = s.steps.iter().map(|t| Step { x: m(t.x), d: m(t.d), ..*t }).collect();
    p.domain = s.domain.iter().map(|(r, d)| (*r, m(*d))).collect();
    p.range = s.range.iter().map(|(r, d)| (*r, m(*d))).collect();
    p.facts = all(&s.facts);
    (p.sub, p.sub_inv, p.disjoint, p.antisym) = (s.sub, s.sub_inv, s.disjoint, s.antisym);
    p.disj = disj.iter().map(|d| Disj { body: all(&d.body), add: all(&d.add), sat: all(&d.sat) }).collect();
    p.pairs = pairs.iter().map(|q| Pair { d: m(q.d), add: m(q.add), sat: m(q.sat), ..q.clone() }).collect();
    p.at_most = at_most.iter().map(|a| AtMost { trig: m(a.trig), d: m(a.d), ..a.clone() }).collect();
    p
}
