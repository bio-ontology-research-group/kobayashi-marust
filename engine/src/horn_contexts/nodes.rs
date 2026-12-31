//! Exact contexts: (existential or class, what the predecessor sent beyond the
//! base label). Each stores only its difference to the base label. Facts are
//! derived in this file only, by the clauses (docs section 2 and 3).

use super::base::Base;
use super::clauses::NONE;
use super::snapshot::{In, Out, Saved, Snap, CHANGED};
use super::store::{Arena, AtomSet, Bits};
use super::tables::Tables;
use super::{Limits, Refusal};
use crate::fxhash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::rc::Rc;
use thin_vec::ThinVec;

#[derive(Default)]
pub struct Node {
    pub base: u32,
    pub key: u32,
    pub delta: AtomSet,
    pub todo: ThinVec<u32>,
    /// Existentials still to be given a successor.
    pub wait: ThinVec<u32>,
    /// Existentials with a successor, and that successor.
    pub ks: ThinVec<u32>,
    pub tg: ThinVec<u32>,
    pub outs: ThinVec<u32>,
    out_set: AtomSet,
    out_tag: ThinVec<u32>,
    pub preds: ThinVec<(u32, u32)>,
    delivered: u32,
    pub refs: u32,
    queued: bool,
    busy: bool,
    pub dead: bool,
    pub init: bool,
}
type Key = Rc<[u32]>;
impl Snap for Node {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Node { base, key, delta, todo, wait, ks, tg, outs, out_set, out_tag, preds, delivered, refs, queued, busy, dead, init } =
            self;
        (*base, *key, *delivered, *refs).put(w);
        (*queued, *busy, *dead, *init).put(w);
        delta.put(w);
        out_set.put(w);
        for list in [todo, wait, ks, tg, outs, out_tag] {
            list.put(w);
        }
        preds.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        let (base, key, delivered, refs) = Snap::get(r)?;
        let (queued, busy, dead, init) = Snap::get(r)?;
        let (delta, out_set) = (Snap::get(r)?, Snap::get(r)?);
        let (todo, wait, ks, tg, outs, out_tag) =
            (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        let preds = Snap::get(r)?;
        Some(Node { base, key, delta, todo, wait, ks, tg, outs, out_set, out_tag, preds, delivered, refs, queued, busy, dead, init })
    }
}

/// A growing vector of flags.
#[derive(Default, Clone)]
pub struct Flags(Vec<bool>);
impl Flags {
    pub fn get(&self, i: u32) -> bool {
        self.0.get(i as usize).copied().unwrap_or(false)
    }
    pub fn set(&mut self, i: u32, v: bool) {
        if i as usize >= self.0.len() {
            if !v {
                return;
            }
            self.0.resize(i as usize + i as usize / 2 + 1024, false);
        }
        self.0[i as usize] = v;
    }
    pub fn clear(&mut self) {
        self.0.fill(false);
    }
}
impl Snap for Flags {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Flags(flags) = self;
        flags.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        Some(Flags(Snap::get(r)?))
    }
}

/// Bookkeeping of a model run: what changed, and which choice a fact came from
/// (`tag`, 1 + index into `Engine::made`; used to choose better next time).
#[derive(Default)]
pub struct Trace {
    pub on: bool,
    pub tag: u32,
    tag_of: FxHashMap<(u32, u32), u32>,
    pub blamed: FxHashSet<u32>,
    /// Contexts changed since the last round, in a way that can open a decision.
    pub touched: Vec<u32>,
    is_touched: Flags,
    /// Contexts changed since the Horn state: at the element itself, or in what a neighbour counts.
    pub changed: Flags,
    pub counted: Flags,
    /// Nothing to decide, and unchanged since that was found.
    pub quiet: Flags,
}
impl Trace {
    pub fn touch(&mut self, n: u32) {
        self.quiet.set(n, false);
        self.changed.set(n, true);
        if !self.is_touched.get(n) {
            self.is_touched.set(n, true);
            self.touched.push(n);
        }
    }
    pub fn next_round(&mut self) {
        self.touched.clear();
        self.is_touched.clear();
    }
    pub fn of(&self, n: u32, a: u32) -> u32 {
        if self.on { self.tag_of.get(&(n, a)).copied().unwrap_or(0) } else { 0 }
    }
}
impl Snap for Trace {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Trace { on, tag, tag_of, blamed, touched, is_touched, changed, counted, quiet } = self;
        (*on, *tag).put(w);
        tag_of.put(w);
        blamed.put(w);
        touched.put(w);
        for flags in [is_touched, changed, counted, quiet] {
            flags.put(w);
        }
    }
    fn get(r: &mut In) -> Option<Self> {
        let (on, tag) = Snap::get(r)?;
        let (tag_of, blamed, touched) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        let (is_touched, changed, counted, quiet) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        Some(Trace { on, tag, tag_of, blamed, touched, is_touched, changed, counted, quiet })
    }
}

const MAX_DEPTH: usize = 2500;
/// Warm starts look at this many recent contexts of the same existential.
const RECENT: usize = 8;

pub struct Engine<'t, 'p> {
    pub t: &'t Tables<'p>,
    pub base: Base<'t, 'p>,
    pub z: Arena<Node>,
    pub keys: Vec<Key>,
    key_id: FxHashMap<Key, u32>,
    node_of: FxHashMap<(u32, u32), u32>,
    /// First keys of the successors of a base context, by its `succ`.
    base_keys: FxHashMap<u32, Rc<[u32]>>,
    pub queue: VecDeque<u32>,
    recent: FxHashMap<u32, Vec<u32>>,
    depth: usize,
    pub trace: Trace,
    /// (context, existential) and (base context, existential) that must get a successor.
    pub no_skip: FxHashSet<(u32, u32)>,
    pub no_skip_base: FxHashSet<(u32, u32)>,
    /// Contexts with a changed edge since the last witness check.
    pub dirty: Flags,
    /// How many elements each successor stands for where some are shared.
    pub shares: FxHashMap<u32, Vec<u32>>,
    pub limits: Limits,
    ticks: u32,
    pub stop: Option<Refusal>,
    pub choice: super::choose::Choices,
    pub witness: super::witness::Witnesses,
    /// The independent check of every model (`super::export`); without it (unit
    /// tests of the engine only) the engine's own test of a model run decides.
    pub check: Option<&'t super::export::Check<'t>>,
}

fn sorted(mut v: Vec<u32>) -> Vec<u32> {
    v.sort_unstable();
    v.dedup();
    v
}
pub fn union(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut v = Vec::with_capacity(a.len() + b.len());
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    sorted(v)
}
fn subset(a: &[u32], b: &[u32]) -> bool {
    let mut i = 0;
    a.iter().all(|x| {
        while i < b.len() && b[i] < *x {
            i += 1;
        }
        i < b.len() && b[i] == *x
    })
}

/// Tags of the atoms of a key under construction.
type KeyTags = FxHashMap<u32, u32>;

impl<'t, 'p> Engine<'t, 'p> {
    pub fn new(t: &'t Tables<'p>, base: Base<'t, 'p>, limits: Limits) -> Self {
        let mut e = Engine {
            t,
            base,
            z: Arena::new(),
            keys: Vec::new(),
            key_id: FxHashMap::default(),
            node_of: FxHashMap::default(),
            base_keys: FxHashMap::default(),
            queue: VecDeque::new(),
            recent: FxHashMap::default(),
            depth: 0,
            trace: Trace::default(),
            no_skip: FxHashSet::default(),
            no_skip_base: FxHashSet::default(),
            dirty: Flags::default(),
            shares: FxHashMap::default(),
            limits,
            ticks: 0,
            stop: None,
            choice: Default::default(),
            witness: Default::default(),
            check: None,
        };
        e.key(Vec::new());
        e
    }

    /// Writes the whole state to `file` (`snapshot`). What is not written is
    /// what a model run cannot change: the tables, the limits and the check.
    pub fn save(&self, file: &std::path::Path) -> Result<Saved, Refusal> {
        let Engine {
            t: _,
            base,
            z,
            keys,
            key_id,
            node_of,
            base_keys,
            queue,
            recent,
            depth,
            trace,
            no_skip,
            no_skip_base,
            dirty,
            shares,
            limits: _,
            ticks,
            stop,
            choice,
            witness,
            check: _,
        } = self;
        // `key_id` is the inverse of `keys` (`key`), and is made again from it.
        if key_id.len() != keys.len() || keys.iter().enumerate().any(|(i, k)| key_id.get(k) != Some(&(i as u32))) {
            return Err("the state of the engine cannot be written (its keys)".into());
        }
        let failed = |e: std::io::Error| format!("the state of the engine cannot be written to {}: {e}", file.display());
        let mut w = Out::create(file).map_err(failed)?;
        base.put(&mut w);
        z.put(&mut w);
        keys.put(&mut w);
        node_of.put(&mut w);
        base_keys.put(&mut w);
        queue.put(&mut w);
        recent.put(&mut w);
        (*depth, *ticks).put(&mut w);
        trace.put(&mut w);
        no_skip.put(&mut w);
        no_skip_base.put(&mut w);
        dirty.put(&mut w);
        shares.put(&mut w);
        stop.put(&mut w);
        choice.put(&mut w);
        witness.put(&mut w);
        w.finish().map_err(failed)
    }

    /// Replaces the state by the one [`Engine::save`] wrote. After an `Err`
    /// the engine is not to be used: the file was not what was written (every
    /// block of it is compared with its check sum before it is used), or it
    /// could not be read.
    pub fn restore(&mut self, saved: &Saved) -> Result<(), Refusal> {
        let (t, limits, check) = (self.t, self.limits.clone(), self.check);
        // The old state goes first: both do not fit into memory.
        *self = Engine::new(t, Base::new(t), limits.clone());
        let failed = || "the state of the engine cannot be read back".to_string();
        let mut r = In::open(saved).map_err(|e| format!("{}: {e}", failed()))?;
        let mut read = || -> Option<Engine<'t, 'p>> {
            let r = &mut r;
            let base = Base::get(t, r)?;
            let z = Snap::get(r)?;
            let keys: Vec<Key> = Snap::get(r)?;
            let mut key_id = FxHashMap::default();
            key_id.reserve(keys.len());
            for (i, k) in keys.iter().enumerate() {
                key_id.insert(k.clone(), i as u32).is_none().then_some(())?;
            }
            let (node_of, base_keys, queue, recent) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
            let (depth, ticks) = Snap::get(r)?;
            let (trace, no_skip, no_skip_base, dirty, shares) =
                (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
            let (stop, choice, witness) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
            Some(Engine {
                t,
                base,
                z,
                keys,
                key_id,
                node_of,
                base_keys,
                queue,
                recent,
                depth,
                trace,
                no_skip,
                no_skip_base,
                dirty,
                shares,
                limits: limits.clone(),
                ticks,
                stop,
                choice,
                witness,
                check,
            })
        };
        let engine = read();
        let Some(engine) = engine.filter(|_| r.finish().is_some()) else {
            return Err(if r.changed() { format!("{}: {CHANGED}", failed()) } else { failed() });
        };
        *self = engine;
        Ok(())
    }
    #[inline]
    pub fn label(&self, n: u32) -> &Bits {
        &self.base.ctx[self.z[n].base as usize].label
    }
    /// The existential context `n` belongs to, or `NONE` for a class.
    #[inline]
    pub fn need(&self, n: u32) -> u32 {
        self.base.ctx[self.z[n].base as usize].need
    }
    #[inline]
    pub fn has(&self, n: u32, a: u32) -> bool {
        self.label(n).has(a) || self.z[n].delta.has(a)
    }
    pub fn key_of(&self, n: u32) -> Key {
        self.keys[self.z[n].key as usize].clone()
    }
    pub fn key(&mut self, v: Vec<u32>) -> u32 {
        if let Some(i) = self.key_id.get(&v[..]) {
            return *i;
        }
        let k: Key = v.into();
        let i = self.keys.len() as u32;
        self.keys.push(k.clone());
        self.key_id.insert(k, i);
        i
    }
    pub fn sched(&mut self, n: u32) {
        let z = &mut self.z[n];
        if !z.queued {
            z.queued = true;
            self.queue.push_back(n);
        }
    }
    pub fn check_limits(&mut self) -> bool {
        if self.stop.is_none() {
            self.stop = self.limits.exceeded();
        }
        self.stop.is_some()
    }
    /// Runs everything that is scheduled.
    pub fn drain(&mut self) {
        while self.stop.is_none() {
            let Some(n) = self.queue.pop_front() else { return };
            self.z[n].queued = false;
            if self.z[n].refs > 0 {
                self.run(n);
            }
        }
    }

    pub fn add(&mut self, n: u32, a: u32) -> bool {
        let label = &self.base.ctx[self.z[n].base as usize].label;
        let z = &mut self.z[n];
        if z.dead || label.has(a) || !z.delta.insert(a) {
            return false;
        }
        z.todo.push(a);
        if self.trace.on {
            let tr = &mut self.trace;
            if self.t.decides[a as usize] {
                tr.touch(n);
            }
            if self.t.counted[a as usize] {
                tr.counted.set(n, true);
                for (p, _) in &z.preds {
                    tr.quiet.set(*p, false);
                }
            }
            if tr.tag != 0 {
                tr.tag_of.insert((n, a), tr.tag);
            }
        }
        true
    }

    /// Sends a proved fact about every predecessor to them on the next `run`.
    pub fn send_up(&mut self, n: u32, a: u32) -> bool {
        let new = !self.base.ctx[self.z[n].base as usize].image.has(a) && self.z[n].out_set.insert(a);
        if new {
            self.z[n].outs.push(a);
        }
        new
    }

    fn fresh(&mut self, base: u32, key: u32, tags: Option<&KeyTags>) -> u32 {
        let id = self.z.push(Node { base, key, ..Node::default() });
        if self.trace.on {
            self.trace.touch(id);
        }
        for a in self.key_of(id).iter() {
            self.trace.tag = tags.and_then(|t| t.get(a).copied()).unwrap_or(0);
            self.add(id, *a);
        }
        self.trace.tag = 0;
        id
    }
    /// The context of a class with nothing sent to it.
    pub fn root(&mut self, base: u32) -> u32 {
        let id = self.fresh(base, 0, None);
        self.z[id].refs = 1;
        if self.base.ctx[base as usize].label.has(self.t.bot) {
            self.z[id].dead = true;
        }
        id
    }
    pub fn node(&mut self, need: u32, key: u32, tags: Option<&KeyTags>) -> u32 {
        if let Some(i) = self.node_of.get(&(need, key)) {
            return *i;
        }
        let id = self.fresh(self.base.of[need as usize], key, tags);
        self.node_of.insert((need, key), id);
        id
    }
    /// The context `n` with `a` added to its key.
    pub fn with(&mut self, n: u32, a: u32) -> u32 {
        let key = self.key(union(&self.key_of(n), &[a]));
        let (need, base) = (self.need(n), self.z[n].base);
        if need != NONE {
            return self.node(need, key, None);
        }
        // Classes are told apart by their base context.
        if let Some(i) = self.choice.class_alternative.get(&(base, key)) {
            return *i;
        }
        let id = self.fresh(base, key, None);
        self.choice.class_alternative.insert((base, key), id);
        id
    }

    /// Makes `key` the key of the successor for edge `i` of `n`.
    pub fn retarget(&mut self, n: u32, i: usize, key: u32, tags: Option<&KeyTags>) {
        let k = self.z[n].ks[i];
        let old = self.z[n].tg[i];
        let before = self.z.len() as u32;
        let to = self.node(k, key, tags);
        if to == old {
            return;
        }
        if to == before && !self.trace.on {
            self.warm_start(to, old, k);
        }
        if old != NONE {
            self.z[old].refs -= 1;
        }
        self.z[n].tg[i] = to;
        self.dirty.set(n, true);
        self.dirty.set(to, true);
        if self.trace.on && self.t.edge_counts[self.t.need[k as usize].edge as usize] {
            self.trace.touch(n);
        }
        let z = &mut self.z[to];
        z.refs += 1;
        z.preds.push((n, i as u32));
        if !z.busy && (!z.init || !z.todo.is_empty()) {
            if self.depth < MAX_DEPTH {
                self.run(to);
            } else {
                self.sched(to);
            }
        }
        for j in 0..self.z[to].outs.len() {
            let a = self.z[to].outs[j];
            self.trace.tag = self.z[to].out_tag.get(j).copied().unwrap_or(0);
            self.add(n, a);
        }
        self.trace.tag = 0;
    }
    /// A context with a smaller key derives a subset: start from the largest such one at hand.
    fn warm_start(&mut self, to: u32, old: u32, need: u32) {
        let key = self.key_of(to);
        let recent = self.recent.entry(need).or_default();
        let (mut best, mut size) = (NONE, key.len());
        for o in std::iter::once(&old).filter(|o| **o != NONE).chain(recent.iter()) {
            let z = &self.z[*o];
            if *o != to && !z.dead && z.init && z.delta.len() > size && subset(&self.keys[z.key as usize], &key) {
                (best, size) = (*o, z.delta.len());
            }
        }
        if recent.len() < RECENT {
            recent.push(to);
        } else {
            recent[to as usize % RECENT] = to;
        }
        if best != NONE {
            let from: Vec<u32> = self.z[best].delta.iter().filter(|a| *a != self.t.bot).collect();
            for a in from {
                self.add(to, a);
            }
        }
    }

    /// Consequences of one new atom at the element itself.
    fn consequences(&mut self, n: u32, a: u32) {
        let t = self.t;
        self.trace.tag = self.trace.of(n, a);
        for b in &t.implied[a as usize] {
            self.add(n, *b);
        }
        for i in &t.horn_of[a as usize] {
            let h = &t.horn[*i as usize];
            if !h.body.iter().all(|b| self.has(n, *b)) {
                continue;
            }
            if self.trace.on {
                if self.trace.tag == 0 {
                    self.trace.tag = h.body.iter().map(|b| self.trace.of(n, *b)).find(|t| *t != 0).unwrap_or(0);
                }
                if h.head == t.bot && !self.z[n].delta.has(t.bot) {
                    self.trace.blamed.insert(self.trace.tag);
                }
            }
            self.add(n, h.head);
            self.trace.tag = self.trace.of(n, a);
        }
    }
    /// What `atoms` push over an edge type.
    fn pushes(&self, n: u32, atoms: &[u32], edge: u32, tags: &mut KeyTags) -> Vec<u32> {
        let e = &self.t.edge[edge as usize];
        let mut out = Vec::new();
        for a in atoms.iter().filter(|a| e.down_mask.has(**a)) {
            let d = &e.down[a];
            let tag = self.trace.of(n, *a);
            if tag != 0 {
                tags.extend(d.iter().map(|y| (*y, tag)));
            }
            out.extend_from_slice(d);
        }
        sorted(out)
    }
    /// Sends new pushes over the edges `range`; false if `n` became contradictory.
    fn push_edges(&mut self, n: u32, edges: usize, atoms: &[u32], first: Option<&[u32]>) {
        let mut tags = KeyTags::default();
        let mut per: FxHashMap<u32, Rc<[u32]>> = FxHashMap::default();
        for i in 0..edges {
            if self.z[n].dead {
                return;
            }
            let k = self.z[n].ks[i];
            let edge = self.t.need[k as usize].edge;
            let sent = match per.get(&edge) {
                Some(s) => s.clone(),
                None => {
                    let s: Rc<[u32]> = self.pushes(n, atoms, edge, &mut tags).into();
                    per.insert(edge, s.clone());
                    s
                }
            };
            let from = match first {
                Some(f) => f[i],
                None => self.z[self.z[n].tg[i]].key,
            };
            let label = &self.base.ctx[self.base.of[k as usize] as usize].label;
            let have = &self.keys[from as usize];
            let add: Vec<u32> =
                sent.iter().copied().filter(|d| !label.has(*d) && have.binary_search(d).is_err()).collect();
            let key = if add.is_empty() {
                if first.is_none() {
                    continue;
                }
                from
            } else {
                let v = union(have, &add);
                self.key(v)
            };
            self.retarget(n, i, key, Some(&tags));
        }
    }

    fn local(&mut self, n: u32) {
        let t = self.t;
        while (!self.z[n].todo.is_empty() || !self.z[n].wait.is_empty()) && !self.z[n].dead {
            let mut batch = Vec::new();
            while let Some(a) = self.z[n].todo.pop() {
                let base = &self.base.ctx[self.z[n].base as usize];
                if base.need != NONE {
                    let e = t.edge_of(base.need);
                    let sends: &[u32] = if a == t.bot {
                        std::slice::from_ref(&t.bot)
                    } else if e.up_mask.has(a) {
                        &e.up[&a]
                    } else {
                        &[]
                    };
                    let tag = self.trace.of(n, a);
                    let z = &mut self.z[n];
                    for d in sends {
                        if (a == t.bot || !base.image.has(*d)) && z.out_set.insert(*d) {
                            z.outs.push(*d);
                            if self.trace.on {
                                z.out_tag.resize(z.outs.len(), 0);
                                *z.out_tag.last_mut().unwrap() = tag;
                            }
                        }
                    }
                }
                if a == t.bot {
                    self.z[n].dead = true;
                    self.z[n].todo.clear();
                    return;
                }
                self.consequences(n, a);
                if !t.need_of[a as usize].is_empty() || t.down_atoms.has(a) {
                    batch.push(a);
                }
            }
            self.push_edges(n, self.z[n].ks.len(), &batch, None);
            if self.z[n].dead {
                return;
            }
            self.trace.tag = 0;
            for a in &batch {
                self.z[n].wait.extend(t.need_of[*a as usize].iter().copied());
            }
            while self.z[n].todo.is_empty() {
                let Some(k) = self.z[n].wait.pop() else { break };
                self.satisfy(n, k);
                if self.z[n].dead {
                    return;
                }
            }
        }
    }
    /// Gives `n` a successor for the existential `k` unless it may be skipped.
    fn satisfy(&mut self, n: u32, k: u32) {
        let t = self.t;
        let need = &t.need[k as usize];
        if need.rec != NONE
            && self.has(n, need.rec)
            && !self.no_skip_base.contains(&(self.z[n].base, k))
            && !self.no_skip.contains(&(n, k))
        {
            return;
        }
        let e = t.edge_of(k);
        if e.clash {
            self.add(n, t.bot);
            return;
        }
        let tag = self.trace.of(n, need.q);
        self.trace.tag = tag;
        for d in &e.to_pred {
            self.add(n, *d);
        }
        let w = self.base.successor(k) as usize;
        let image: Vec<u32> = self.base.ctx[w].image.iter().collect();
        for d in image {
            self.add(n, d);
        }
        self.trace.tag = 0;
        let label = &self.base.ctx[w].label;
        let mut key = Vec::new();
        let mut tags = KeyTags::default();
        let from_base = self.label(n).common(&e.down_mask);
        for b in from_base {
            key.extend(e.down[&b].iter().copied().filter(|d| !label.has(*d)));
        }
        for b in self.z[n].delta.iter().filter(|b| *b != t.bot && e.down_mask.has(*b)) {
            key.extend(e.down[&b].iter().copied().filter(|d| !label.has(*d)));
        }
        if self.trace.on {
            tags.extend(key.iter().map(|d| (*d, tag)));
            for b in self.z[n].delta.iter().filter(|b| *b != t.bot && e.down_mask.has(*b)) {
                let tag = self.trace.of(n, b);
                if tag != 0 {
                    tags.extend(e.down[&b].iter().map(|d| (*d, tag)));
                }
            }
        }
        let key = self.key(sorted(key));
        let z = &mut self.z[n];
        z.ks.push(k);
        z.tg.push(NONE);
        let i = z.ks.len() - 1;
        self.retarget(n, i, key, Some(&tags));
    }

    fn keys_of_base(&mut self, b: u32) -> Rc<[u32]> {
        if let Some(k) = self.base_keys.get(&b) {
            return k.clone();
        }
        let t = self.t;
        let c = &self.base.ctx[b as usize];
        let atoms: Vec<u32> = c.label.common(&t.down_atoms).collect();
        let mut per: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut keys = Vec::with_capacity(c.succ.len());
        for k in &c.succ {
            let edge = t.need[*k as usize].edge;
            let sent = per.entry(edge).or_insert_with(|| {
                let e = &t.edge[edge as usize];
                sorted(atoms.iter().filter(|a| e.down_mask.has(**a)).flat_map(|a| e.down[a].iter().copied()).collect())
            });
            let label = &self.base.ctx[self.base.of[*k as usize] as usize].label;
            keys.push(sent.iter().copied().filter(|d| !label.has(*d)).collect::<Vec<u32>>());
        }
        let ids: Rc<[u32]> = keys.into_iter().map(|k| self.key(k)).collect();
        self.base_keys.insert(b, ids.clone());
        ids
    }

    pub fn run(&mut self, n: u32) {
        self.ticks += 1;
        if self.stop.is_some() || (self.ticks & 0xFFF == 0 && self.check_limits()) {
            return;
        }
        self.depth += 1;
        self.z[n].busy = true;
        if !self.z[n].init {
            self.start(n);
        }
        self.local(n);
        self.depth -= 1;
        let z = &mut self.z[n];
        z.busy = false;
        let (from, to) = (z.delivered as usize, z.outs.len());
        z.delivered = to as u32;
        if from == to {
            return;
        }
        for i in 0..self.z[n].preds.len() {
            let (p, e) = self.z[n].preds[i];
            if self.z[p].tg[e as usize] != n {
                continue;
            }
            let mut new = false;
            for j in from..to {
                self.trace.tag = self.z[n].out_tag.get(j).copied().unwrap_or(0);
                new |= self.add(p, self.z[n].outs[j]);
            }
            self.trace.tag = 0;
            if new {
                self.sched(p);
            }
        }
    }
    /// First visit: close the key at the element, then make the edges with their first keys complete.
    fn start(&mut self, n: u32) {
        let t = self.t;
        let b = self.z[n].base;
        let first = self.keys_of_base(b);
        let succ = &self.base.ctx[b as usize].succ;
        let z = &mut self.z[n];
        z.init = true;
        z.ks = succ.iter().copied().collect();
        z.tg = succ.iter().map(|_| NONE).collect();
        let mut all: ThinVec<u32> = ThinVec::new();
        while let Some(a) = self.z[n].todo.pop() {
            if a != t.bot {
                all.push(a);
                self.consequences(n, a);
            }
        }
        // `local` handles all of these again: images, existentials.
        if self.z[n].delta.has(t.bot) {
            self.z[n].todo = all;
            self.z[n].todo.push(t.bot);
            return;
        }
        let atoms: Vec<u32> = all.iter().copied().collect();
        self.z[n].todo = all;
        self.push_edges(n, first.len(), &atoms, Some(&first));
    }
}
