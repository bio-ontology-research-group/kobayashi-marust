//! Base labels: for each class and each existential the least label an element
//! made for it has when its predecessor sends nothing (docs section 2).

use super::clauses::NONE;
use super::snapshot::{In, Out, Snap};
use super::store::Bits;
use super::tables::Tables;
use std::collections::VecDeque;

#[derive(Default)]
pub struct Ctx {
    /// The existential it was made for, or `NONE` for a class.
    pub need: u32,
    pub root: u32,
    queued: bool,
    pub label: Bits,
    todo: Vec<u32>,
    /// Existentials with an edge.
    pub succ: Vec<u32>,
    preds: Vec<u32>,
    /// What it sends to every predecessor.
    pub image: Bits,
    new_image: Vec<u32>,
    size: usize,
}

pub struct Base<'t, 'p> {
    t: &'t Tables<'p>,
    pub ctx: Vec<Ctx>,
    /// Context of an existential, or `NONE`.
    pub of: Vec<u32>,
    queue: VecDeque<u32>,
    depth: usize,
}
impl Snap for Ctx {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Ctx { need, root, queued, label, todo, succ, preds, image, new_image, size } = self;
        (*need, *root, *queued, *size).put(w);
        label.put(w);
        image.put(w);
        for list in [todo, succ, preds, new_image] {
            list.put(w);
        }
    }
    fn get(r: &mut In) -> Option<Self> {
        let (need, root, queued, size) = Snap::get(r)?;
        let (label, image) = (Snap::get(r)?, Snap::get(r)?);
        let (todo, succ, preds, new_image) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        Some(Ctx { need, root, queued, label, todo, succ, preds, image, new_image, size })
    }
}
impl<'t, 'p> Base<'t, 'p> {
    /// Everything but the tables (`snapshot`).
    pub fn put(&self, w: &mut Out) {
        let Base { t: _, ctx, of, queue, depth } = self;
        ctx.put(w);
        of.put(w);
        queue.put(w);
        depth.put(w);
    }
    pub fn get(t: &'t Tables<'p>, r: &mut In) -> Option<Self> {
        let (ctx, of, queue, depth) = (Snap::get(r)?, Snap::get(r)?, Snap::get(r)?, Snap::get(r)?);
        Some(Base { t, ctx, of, queue, depth })
    }
}
const MAX_DEPTH: usize = 3000;

impl<'t, 'p> Base<'t, 'p> {
    pub fn new(t: &'t Tables<'p>) -> Self {
        Base { t, ctx: Vec::new(), of: vec![NONE; t.need.len()], queue: VecDeque::new(), depth: 0 }
    }
    fn sched(&mut self, c: u32) {
        let x = &mut self.ctx[c as usize];
        if !x.queued {
            x.queued = true;
            self.queue.push_back(c);
        }
    }
    #[inline]
    fn add(&mut self, c: u32, a: u32) -> bool {
        let x = &mut self.ctx[c as usize];
        let new = x.label.insert(a);
        if new {
            x.todo.push(a);
        }
        new
    }
    fn make(&mut self, need: u32, root: u32) -> u32 {
        let t = self.t;
        let id = self.ctx.len() as u32;
        self.ctx.push(Ctx { need, root, label: Bits::new(t.atoms), ..Ctx::default() });
        if need == NONE {
            self.add(id, root);
        } else {
            self.ctx[id as usize].image = Bits::new(t.atoms);
            for a in t.need[need as usize].fills.iter().chain(&t.edge_of(need).to_succ) {
                self.add(id, *a);
            }
            self.of[need as usize] = id;
        }
        for a in &t.p.facts {
            self.add(id, *a);
        }
        id
    }
    pub fn class(&mut self, root: u32) -> u32 {
        let id = self.make(NONE, root);
        self.run(id);
        id
    }
    /// Context of an existential, made and saturated on demand.
    pub fn successor(&mut self, need: u32) -> u32 {
        if self.of[need as usize] == NONE {
            let id = self.make(need, 0);
            self.run(id);
            while self.step() {}
        }
        self.of[need as usize]
    }
    /// Saturates one queued context; `false` if none is left.
    pub fn step(&mut self) -> bool {
        let Some(c) = self.queue.pop_front() else { return false };
        self.ctx[c as usize].queued = false;
        self.run(c);
        true
    }
    fn run(&mut self, c: u32) {
        self.local(c);
        let new = std::mem::take(&mut self.ctx[c as usize].new_image);
        if new.is_empty() {
            return;
        }
        for i in 0..self.ctx[c as usize].preds.len() {
            let u = self.ctx[c as usize].preds[i];
            let mut changed = false;
            for d in &new {
                changed |= self.add(u, *d);
            }
            if changed {
                self.sched(u);
            }
        }
    }
    fn local(&mut self, c: u32) {
        let t = self.t;
        let mut wait: Vec<u32> = Vec::new();
        loop {
            while let Some(a) = self.ctx[c as usize].todo.pop() {
                let x = &mut self.ctx[c as usize];
                if x.need != NONE {
                    let e = t.edge_of(x.need);
                    let sends: &[u32] = if a == t.bot {
                        std::slice::from_ref(&t.bot)
                    } else if e.up_mask.has(a) {
                        &e.up[&a]
                    } else {
                        &[]
                    };
                    for d in sends {
                        if x.image.insert(*d) {
                            x.new_image.push(*d);
                        }
                    }
                }
                if a == t.bot {
                    continue;
                }
                for b in &t.implied[a as usize] {
                    self.add(c, *b);
                }
                for i in &t.horn_of[a as usize] {
                    let h = &t.horn[*i as usize];
                    if h.body.iter().all(|b| self.ctx[c as usize].label.has(*b)) {
                        self.add(c, h.head);
                    }
                }
                wait.extend(&t.need_of[a as usize]);
            }
            let mut clash = false;
            let label = &self.ctx[c as usize].label;
            wait.retain(|k| {
                let n = &t.need[*k as usize];
                if n.rec != NONE && label.has(n.rec) {
                    return false;
                }
                let bad = t.edge_of(*k).clash;
                clash |= bad;
                !bad
            });
            if clash {
                self.add(c, t.bot);
            }
            if !self.ctx[c as usize].todo.is_empty() {
                continue;
            }
            if wait.is_empty() {
                break;
            }
            for k in &wait {
                if self.of[*k as usize] == NONE {
                    let w = self.make(*k, 0);
                    if self.depth < MAX_DEPTH {
                        self.depth += 1;
                        self.run(w);
                        self.depth -= 1;
                    } else {
                        self.sched(w);
                    }
                }
            }
            if !self.ctx[c as usize].todo.is_empty() {
                continue;
            }
            // The successor with the largest label first: it is the likeliest to make others unnecessary.
            let i = (0..wait.len()).max_by_key(|i| self.ctx[self.of[wait[*i] as usize] as usize].size).unwrap();
            let k = wait.remove(i);
            let w = self.of[k as usize];
            for d in &t.edge_of(k).to_pred {
                self.add(c, *d);
            }
            self.ctx[w as usize].preds.push(c);
            self.ctx[c as usize].succ.push(k);
            let image: Vec<u32> = self.ctx[w as usize].image.iter().collect();
            for d in image {
                self.add(c, d);
            }
        }
        let x = &mut self.ctx[c as usize];
        x.size = x.label.count();
    }
}
