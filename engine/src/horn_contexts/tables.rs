//! Read-only lookup tables for the engine, built once from a [`Program`].

use super::clauses::{Program, NONE};
use super::store::Bits;
use crate::fxhash::FxHashMap;
use std::collections::BTreeMap;

pub struct Horn {
    pub body: Vec<u32>,
    pub head: u32,
}
pub struct Need {
    pub q: u32,
    pub fills: Vec<u32>,
    /// "Recognised" atom that makes a successor unnecessary, or `NONE`.
    pub rec: u32,
    /// Index into `Tables::edge`.
    pub edge: u32,
    pub weight: u32,
    pub certain: u32,
}
type Map = FxHashMap<u32, Vec<u32>>;

/// What an edge made for `ex r^±` carries, with the role hierarchy applied.
pub struct Edge {
    pub fw: Vec<bool>,
    pub bw: Vec<bool>,
    /// The edge itself is contradictory.
    pub clash: bool,
    pub to_pred: Vec<u32>,
    pub to_succ: Vec<u32>,
    pub down: Map,
    pub up: Map,
    pub down_from: Map,
    pub up_from: Map,
    pub down_mask: Bits,
    pub up_mask: Bits,
}
impl Edge {
    /// Is the successor an `r`-neighbour (`inv`: `r^-`) of the predecessor?
    #[inline]
    pub fn to_child(&self, role: u32, inv: bool) -> bool {
        if inv { self.bw[role as usize] } else { self.fw[role as usize] }
    }
    /// Is the predecessor an `r`-neighbour of the successor?
    #[inline]
    pub fn to_parent(&self, role: u32, inv: bool) -> bool {
        if inv { self.fw[role as usize] } else { self.bw[role as usize] }
    }
}

pub struct Tables<'p> {
    pub p: &'p Program,
    pub bot: u32,
    pub atoms: usize,
    pub implied: Vec<Vec<u32>>,
    pub implied_by: Vec<Vec<u32>>,
    pub horn: Vec<Horn>,
    pub horn_of: Vec<Vec<u32>>,
    pub need: Vec<Need>,
    pub need_of: Vec<Vec<u32>>,
    pub edge: Vec<Edge>,
    pub at_most_of: Vec<Vec<u32>>,
    /// Atoms that may push something to a successor.
    pub down_atoms: Bits,
    /// Atoms with a skippable existential.
    pub skippable: Bits,
    /// Atoms that count only with a finite derivation.
    pub path: Vec<bool>,
    /// Atoms that can open or settle a decision at their own element.
    pub decides: Vec<bool>,
    /// Atoms counted at a neighbour.
    pub counted: Vec<bool>,
    pub edge_counts: Vec<bool>,
    /// Atoms whose truth can matter beyond the clauses at their own element:
    /// classes (they are reported), counted atoms, bodies of disjunctions, and
    /// what a successor is told. They are never read as true without being stored.
    pub observed: Vec<bool>,
}

fn invert(m: &Map) -> Map {
    let mut out = Map::default();
    for (a, ds) in m {
        for d in ds {
            out.entry(*d).or_default().push(*a);
        }
    }
    out.values_mut().for_each(|v| v.sort_unstable());
    out
}

impl<'p> Tables<'p> {
    pub fn new(p: &'p Program) -> Self {
        let bot = p.bot();
        let m = p.atoms + 1;
        let mut t = Tables {
            p,
            bot,
            atoms: m,
            implied: vec![Vec::new(); m],
            implied_by: vec![Vec::new(); m],
            horn: Vec::with_capacity(p.nary.len()),
            horn_of: vec![Vec::new(); m],
            need: Vec::with_capacity(p.exist.len()),
            need_of: vec![Vec::new(); m],
            edge: Vec::new(),
            at_most_of: vec![Vec::new(); m],
            down_atoms: Bits::new(m),
            skippable: Bits::new(m),
            path: p.path.iter().copied().chain([false]).collect(),
            decides: vec![false; m],
            counted: vec![false; m],
            edge_counts: Vec::new(),
            observed: p.class.iter().copied().chain([true]).collect(),
        };
        for (a, b) in &p.unary {
            t.implied[*a as usize].push(*b);
            t.implied_by[*b as usize].push(*a);
        }
        for (body, head) in &p.nary {
            for a in body {
                t.horn_of[*a as usize].push(t.horn.len() as u32);
            }
            t.horn.push(Horn { body: body.clone(), head: *head });
        }
        let mut ids: BTreeMap<(u32, bool), u32> = BTreeMap::new();
        for (i, e) in p.exist.iter().enumerate() {
            let edge = *ids.entry((e.role, e.inv)).or_insert_with(|| {
                t.edge.push(edge(p, e.role, e.inv, m));
                t.edge.len() as u32 - 1
            });
            t.need_of[e.q as usize].push(i as u32);
            if e.rec != NONE {
                t.path[e.q as usize] = true;
                t.skippable.insert(e.q);
            }
            t.need.push(Need {
                q: e.q,
                fills: e.fills.clone(),
                rec: e.rec,
                edge,
                weight: e.weight,
                certain: e.certain,
            });
        }
        for e in &t.edge {
            for (w, x) in t.down_atoms.0.iter_mut().zip(&e.down_mask.0) {
                *w |= x;
            }
        }
        let bot_ix = bot as usize;
        (t.decides[bot_ix], t.counted[bot_ix]) = (true, true);
        for d in &p.disj {
            for a in d.body.iter().chain(&d.sat) {
                t.decides[*a as usize] = true;
            }
            if d.body.is_empty() {
                for a in &d.add {
                    t.decides[*a as usize] = true;
                    for i in &t.horn_of[*a as usize] {
                        for b in &t.horn[*i as usize].body {
                            t.decides[*b as usize] = true;
                        }
                    }
                }
            }
        }
        for g in &p.pairs {
            t.decides[g.sat as usize] = true;
            t.counted[g.d as usize] = true;
        }
        for (i, l) in p.at_most.iter().enumerate() {
            if l.trig != NONE {
                t.decides[l.trig as usize] = true;
                t.at_most_of[l.trig as usize].push(i as u32);
            }
            if l.d != NONE {
                t.counted[l.d as usize] = true;
            }
        }
        for d in &p.disj {
            d.body.iter().for_each(|a| t.observed[*a as usize] = true);
        }
        for a in 0..m {
            t.observed[a] |= t.counted[a] || t.down_atoms.has(a as u32);
        }
        t.edge_counts = t
            .edge
            .iter()
            .map(|e| {
                p.pairs.iter().any(|g| e.to_child(g.role, g.inv)) || p.at_most.iter().any(|l| e.to_child(l.role, l.inv))
            })
            .collect();
        t
    }
    /// Does an edge of type `a` have every role that one of type `b` has?
    pub fn covers(&self, a: u32, b: u32) -> bool {
        let (x, y) = (&self.edge[a as usize], &self.edge[b as usize]);
        a == b || y.fw.iter().zip(&x.fw).chain(y.bw.iter().zip(&x.bw)).all(|(y, x)| !y || *x)
    }
    pub fn edge_of(&self, need: u32) -> &Edge {
        &self.edge[self.need[need as usize].edge as usize]
    }
}

fn edge(p: &Program, role: u32, inv: bool, atoms: usize) -> Edge {
    let (mut fw, mut bw) = (vec![false; p.roles], vec![false; p.roles]);
    if inv { bw[role as usize] = true } else { fw[role as usize] = true }
    loop {
        let mut changed = false;
        let mut set = |v: &mut Vec<bool>, from: bool, r: u32| {
            if from && !v[r as usize] {
                v[r as usize] = true;
                changed = true;
            }
        };
        for (a, b) in &p.sub {
            let (f, g) = (fw[*a as usize], bw[*a as usize]);
            set(&mut fw, f, *b);
            set(&mut bw, g, *b);
        }
        for (a, b) in &p.sub_inv {
            let (f, g) = (fw[*a as usize], bw[*a as usize]);
            set(&mut bw, f, *b);
            set(&mut fw, g, *b);
        }
        if !changed {
            break;
        }
    }
    let on = |v: &[bool], r: u32| v[r as usize];
    let clash = p.disjoint.iter().any(|(a, b)| (on(&fw, *a) && on(&fw, *b)) || (on(&bw, *a) && on(&bw, *b)))
        || p.antisym.iter().any(|(a, b)| (on(&fw, *a) && on(&bw, *b)) || (on(&bw, *a) && on(&fw, *b)));
    let (mut to_pred, mut to_succ) = (Vec::new(), Vec::new());
    for (v, at_source, at_target) in [(&p.domain, true, false), (&p.range, false, true)] {
        for (r, d) in v {
            if (at_source && on(&fw, *r)) || (at_target && on(&bw, *r)) {
                to_pred.push(*d);
            }
            if (at_source && on(&bw, *r)) || (at_target && on(&fw, *r)) {
                to_succ.push(*d);
            }
        }
    }
    let (mut down, mut up) = (Map::default(), Map::default());
    for s in &p.steps {
        if on(&fw, s.role) {
            (if s.down { &mut down } else { &mut up }).entry(s.x).or_default().push(s.d);
        }
        if on(&bw, s.role) {
            (if s.down { &mut up } else { &mut down }).entry(s.x).or_default().push(s.d);
        }
    }
    let (mut down_mask, mut up_mask) = (Bits::new(atoms), Bits::new(atoms));
    for (m, mask) in [(&mut down, &mut down_mask), (&mut up, &mut up_mask)] {
        for (a, v) in m.iter_mut() {
            v.sort_unstable();
            v.dedup();
            mask.insert(*a);
        }
    }
    Edge { down_from: invert(&down), up_from: invert(&up), fw, bw, clash, to_pred, to_succ, down, up, down_mask, up_mask }
}
