//! Writes what a model run ended with as a finite structure and has it checked
//! against the source (`crate::orchestrate::finite_check`).
//!
//! Nothing in this file is trusted. Whatever structure is written, a class is
//! reported as satisfiable, with the named classes of its element as an upper
//! bound of its superclasses, only if the check finds that the structure is a
//! model of every axiom of the source. A mistake here, or anywhere in the
//! model run, can therefore only lose an answer.
//!
//! The structure: one element for every context that the classes to report can
//! reach, and several where a predecessor needs several different successors of
//! one context (its edges to that context get slots of their own, as many as
//! each stands for). An element has the named classes of its context, an edge
//! of the role of the existential to each successor, and a loop for each
//! `Self` clause whose atom it has.
//!
//! Layers. Written like this, a context that is its own successor gets an edge
//! to itself, and two contexts that are each other's successors a cycle of two
//! edges, which the model the run stands for (a tree) does not have; a source
//! with `Self` on the left, or an irreflexive or asymmetric property, is then
//! not satisfied. When the check of the plain structure fails, the structure is
//! written in three layers: an element is (context, slot, layer), the classes
//! to report are in layer 0, and the successors of an element of layer k are in
//! layer k+1 modulo 3. Its cycles of successor edges have length three or more.
//!
//! Own copies. An element of the structure has every element with an edge to
//! its context as a neighbour, where in the tree it has one predecessor; an
//! at-most restriction or a functional property that counts predecessors can
//! then fail. As a third attempt, the successor over an edge that, read
//! backwards, is below a counted role is an element of its own for that
//! predecessor, if a counting clause of the engine applies at the successor
//! (to a depth of [`OWN`] such edges in a row, and not into a context the
//! element is already an own copy below; a cycle of them has no finite tree).
//!
//! Individuals. The source handed to the worker has no assertions: each
//! individual was made a class (`crate::orchestrate::horn_contexts`). The check
//! is against the source WITH its assertions for one structure: the one below
//! the classes of the individuals at the roots of the asserted trees, in which
//! a root individual is the element of its class and another one the successor
//! made for the asserted edge. Every other structure is checked without the
//! assertions, and an answer is given only if the structure with the
//! individuals was accepted in some run (`search::classify`): the disjoint
//! union of a model of all axioms and a model of the axioms without assertions
//! is a model of all axioms, because without nominals, the universal role and
//! rules no axiom relates the two parts (the worker's caller refuses sources
//! with any of them).

use super::clauses::{Program, NONE};
use super::nodes::Engine;
use super::timing;
use crate::fxhash::{FxHashMap, FxHashSet};
use crate::orchestrate::finite_check::{self, Prepared, Structure};
use crate::orchestrate::model_check::Source;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::time::Instant;

/// An individual of the source: its full IRI, the atom of its class, and for
/// one below another in its tree of assertions the index of that one and the
/// role made for the edge.
pub struct Individual {
    pub name: String,
    pub class: u32,
    pub parent: Option<(usize, u32)>,
}

/// What the worker was told about the individuals, in the order of their numbers:
/// (full IRI, number of its class, (number of the one above, number of the property)).
pub type IndividualSpec = Vec<(String, usize, Option<(usize, usize)>)>;

/// The source and how the names of the program read in it.
pub struct Check<'a> {
    pub source: &'a Source,
    pub prepared: Prepared<'a>,
    classes: Vec<String>,
    /// Per atom: its index in `classes`, or `NONE`.
    class_of: Vec<u32>,
    roles: Vec<String>,
    /// Per role of the program: the base edges to write (index into `roles`, turned).
    edges_of: Vec<Vec<(u32, bool)>>,
    /// Per role of the program, as written and inverted: with one of its base
    /// edges the source counts the predecessor at the successor.
    counted: Vec<[bool; 2]>,
    pub individuals: Vec<Individual>,
    /// Also run the plain check on small structures and compare (`KM_HC_CHECK=both`).
    both: bool,
}

/// How many edges with a counted role in a row lead to elements of their own.
const OWN: u8 = 32;
/// From so many elements on a structure is not written again in layers.
const LARGE: usize = 200_000;
/// Own copies a structure may always have; beyond that, 30 for each other element.
const MOST_COPIES: usize = 1_000_000;

/// How a structure is written: see the head of this file.
#[derive(Clone, Copy)]
struct Shape {
    layers: u32,
    own: bool,
}

/// Names of the classes and properties that stand for individuals.
pub const FRESH: &str = "urn:km:horn-contexts:individual:";

impl<'a> Check<'a> {
    pub fn new(
        source: &'a Source,
        p: &Program,
        iri: &BTreeMap<String, String>,
        individuals: &[(String, usize, Option<(usize, usize)>)],
    ) -> Result<Check<'a>, String> {
        let prepared = finite_check::prepare(source)?;
        let full = |name: &str| iri.get(name).cloned().unwrap_or_else(|| name.to_string());
        let (mut classes, mut class_of) = (Vec::new(), vec![NONE; p.atoms]);
        for a in 0..p.atoms {
            if p.class[a] {
                class_of[a] = classes.len() as u32;
                classes.push(full(&p.names[a]));
            }
        }
        // A role the source does not name (made for an asserted edge, or by the
        // clausifier) is written as the roles directly above it.
        let mut roles: Vec<String> = Vec::new();
        let mut role_ix: FxHashMap<String, u32> = FxHashMap::default();
        let mut edges_of = Vec::with_capacity(p.role_names.len());
        for r in 0..p.role_names.len() as u32 {
            let mut out: Vec<(u32, bool)> = Vec::new();
            let mut seen: FxHashSet<(u32, bool)> = FxHashSet::default();
            let mut stack = vec![(r, false)];
            while let Some((x, turned)) = stack.pop() {
                if !seen.insert((x, turned)) {
                    continue;
                }
                let name = p.role_names[x as usize].as_str();
                let known = match name.strip_prefix("__inv__") {
                    Some(base) if !base.starts_with("__") => Some((full(base), !turned)),
                    Some(_) => None,
                    None if name.starts_with("__") => None,
                    None => Some((full(name), turned)),
                };
                if let Some((name, turned)) = known.filter(|k| prepared.names_role(&k.0)) {
                    let next = roles.len() as u32;
                    let ix = *role_ix.entry(name.clone()).or_insert_with(|| {
                        roles.push(name);
                        next
                    });
                    out.push((ix, turned));
                    continue;
                }
                stack.extend(p.sub.iter().filter(|s| s.0 == x).map(|s| (s.1, turned)));
                stack.extend(p.sub_inv.iter().filter(|s| s.0 == x).map(|s| (s.1, !turned)));
            }
            out.sort_unstable();
            out.dedup();
            edges_of.push(out);
        }
        let atom_named = |name: String| (0..p.atoms).find(|a| p.class[*a] && classes[class_of[*a] as usize] == name);
        let role_named = |name: String| p.role_names.iter().position(|r| full(r) == name);
        let mut list = Vec::new();
        for (name, class, parent) in individuals {
            let name = name.clone();
            let class = atom_named(format!("{FRESH}{class}")).ok_or("no class for an individual")? as u32;
            let parent = match parent {
                None => None,
                Some((above, property)) => {
                    let role = role_named(format!("{FRESH}property:{property}")).ok_or("no role for an asserted edge")?;
                    Some((*above, role as u32))
                }
            };
            list.push(Individual { name, class, parent });
        }
        let both = std::env::var("KM_HC_CHECK").is_ok_and(|v| v == "both");
        let counted: Vec<[bool; 2]> = edges_of
            .iter()
            .map(|es| [false, true].map(|inv| es.iter().any(|(r, turned)| prepared.counted(&roles[*r as usize], *turned != inv))))
            .collect();
        Ok(Check { source, prepared, classes, class_of, roles, edges_of, counted, individuals: list, both })
    }
}

/// A written structure and what is needed to use the result of its check.
pub struct Exported {
    pub structure: Structure,
    /// Per root, in the order given: the atoms of the named classes of its element.
    pub root_names: Vec<Vec<u32>>,
    /// The successors of each element.
    child_off: Vec<u32>,
    children: Vec<u32>,
    /// Per element: its context and how many own copies in a row end at it.
    origin: Vec<(u32, u8)>,
    pub with_individuals: bool,
}

impl Engine<'_, '_> {
    /// Per edge of `n`: (first slot of its successors among the elements of the target, how many).
    fn slots(&self, n: u32) -> Vec<(u32, u32)> {
        let z = &self.z[n];
        let mut used: Vec<(u32, u32)> = Vec::new();
        let mut out = Vec::with_capacity(z.ks.len());
        for i in 0..z.ks.len() {
            let (c, w) = (z.tg[i], self.share(n, i));
            let at = match used.iter_mut().find(|u| u.0 == c) {
                Some(u) => {
                    u.1 += w;
                    u.1 - w
                }
                None => {
                    used.push((c, w));
                    0
                }
            };
            out.push((at, w));
        }
        out
    }

    /// The structure below `roots` (contexts of classes). With `root_of` (class
    /// atom to its context) the individuals are placed as well, if all can be.
    pub fn export(
        &self,
        c: &Check,
        roots: &[u32],
        shape: Shape,
        root_of: Option<&FxHashMap<u32, u32>>,
    ) -> Option<Exported> {
        let layers = shape.layers;
        let p = self.t.p;
        let mut s = Structure { classes: c.classes.clone(), roles: c.roles.clone(), ..Structure::default() };
        s.members = vec![Vec::new(); s.classes.len()];
        // (context, slot, layer, the predecessor it is the own copy of or NONE) to element.
        let mut element: FxHashMap<(u32, u32, u32, u32), u32> = FxHashMap::default();
        // Per element: context, layer, and how many own copies in a row end here.
        let mut order: Vec<(u32, u32, u8)> = Vec::new();
        // How many of them are own copies, and for each the element it is the own copy of (or NONE).
        let mut copies = 0usize;
        let mut owners: Vec<u32> = Vec::new();
        for n in roots {
            element.insert((*n, 0, 0, NONE), order.len() as u32);
            order.push((*n, 0, 0));
            owners.push(NONE);
        }
        let mut root_names = vec![Vec::new(); roots.len()];
        let (mut child_off, mut children) = (Vec::new(), Vec::new());
        // The named classes of a base label, found once.
        let mut base_classes: FxHashMap<u32, Rc<Vec<u32>>> = FxHashMap::default();
        let mut x = 0;
        while x < order.len() {
            let (n, layer, depth) = order[x];
            let below = (layer + 1) % layers;
            let z = &self.z[n];
            let me = x as u32;
            child_off.push(children.len() as u32);
            let slots = self.slots(n);
            for i in 0..z.ks.len() {
                let target = z.tg[i];
                if target == NONE || self.z[target].dead {
                    return None;
                }
                let e = &p.exist[z.ks[i] as usize];
                // An element of its own for this predecessor: where the source counts the
                // predecessor at the successor, and a counting clause applies there.
                // Not where the context of the successor is already one of those this
                // element is an own copy below: a cycle of such edges has no finite tree.
                let own = shape.own && depth < OWN && c.counted[e.role as usize][e.inv as usize] && {
                    let edge = self.t.edge_of(z.ks[i]);
                    let counts = |role: u32, inv: bool, d: u32| edge.to_parent(role, inv) && (d == NONE || self.has(n, d));
                    p.at_most.iter().any(|l| counts(l.role, l.inv, l.d) && (l.trig == NONE || self.has(target, l.trig)))
                        || p.pairs.iter().any(|g| counts(g.role, g.inv, g.d))
                } && {
                    let (mut above, mut cycle) = (me, false);
                    while above != NONE && !cycle {
                        cycle = order[above as usize].0 == target;
                        above = owners[above as usize];
                    }
                    !cycle
                };
                let (owner, depth) = if own { (me, depth + 1) } else { (NONE, 0) };
                for slot in slots[i].0..slots[i].0 + slots[i].1 {
                    let next = order.len() as u32;
                    // Own copies of own copies can multiply at every step: no structure then.
                    if next == u32::MAX - 1 || copies > MOST_COPIES + 30 * (order.len() - copies) {
                        return None;
                    }
                    let y = *element.entry((target, slot, below, owner)).or_insert_with(|| {
                        order.push((target, below, depth));
                        owners.push(owner);
                        copies += own as usize;
                        next
                    });
                    children.push(y);
                    for (role, turned) in &c.edges_of[e.role as usize] {
                        s.edges.push(if *turned != e.inv { (*role, y, me) } else { (*role, me, y) });
                    }
                }
            }
            for (q, role) in &p.loops {
                if self.has(n, *q) {
                    s.edges.extend(c.edges_of[*role as usize].iter().map(|(r, _)| (*r, me, me)));
                }
            }
            let base = base_classes.entry(z.base).or_insert_with(|| {
                Rc::new(self.label(n).iter().filter(|a| *a != self.t.bot && c.class_of[*a as usize] != NONE).collect())
            });
            let own = z.delta.iter().filter(|a| *a != self.t.bot && c.class_of[*a as usize] != NONE);
            for a in base.iter().copied().chain(own) {
                s.members[c.class_of[a as usize] as usize].push(me);
                if x < roots.len() {
                    root_names[x].push(a);
                }
            }
            x += 1;
        }
        child_off.push(children.len() as u32);
        s.n = order.len() as u32;
        root_names.iter_mut().for_each(|v| {
            v.sort_unstable();
            v.dedup();
        });
        let with_individuals = root_of
            .is_some_and(|root_of| self.place_individuals(c, root_of, roots, &order, &child_off, &children, &mut s));
        let origin = order.iter().map(|o| (o.0, o.2)).collect();
        Some(Exported { structure: s, root_names, child_off, children, origin, with_individuals })
    }

    /// Gives every individual its element; `false` (and none placed) if one has none.
    #[allow(clippy::too_many_arguments)]
    fn place_individuals(
        &self,
        c: &Check,
        root_of: &FxHashMap<u32, u32>,
        roots: &[u32],
        order: &[(u32, u32, u8)],
        child_off: &[u32],
        children: &[u32],
        s: &mut Structure,
    ) -> bool {
        // The element of each individual; those above come first or are found by repetition.
        let mut at: Vec<Option<u32>> = vec![None; c.individuals.len()];
        for _ in 0..=c.individuals.len() {
            let mut changed = false;
            for (i, individual) in c.individuals.iter().enumerate() {
                if at[i].is_some() {
                    continue;
                }
                at[i] = match individual.parent {
                    // The roots are the first elements, in their order.
                    None => root_of
                        .get(&individual.class)
                        .and_then(|n| roots.iter().position(|r| r == n))
                        .map(|x| x as u32),
                    Some((above, role)) => at[above].and_then(|x| {
                        let n = order[x as usize].0;
                        let z = &self.z[n];
                        let slots = self.slots(n);
                        let made = |i: &usize| self.t.p.exist[z.ks[*i] as usize].role == role && slots[*i].1 > 0;
                        // The successors of an element are listed edge by edge, slot by slot.
                        let i = (0..z.ks.len()).find(made)?;
                        let before: u32 = slots[..i].iter().map(|s| s.1).sum();
                        Some(children[(child_off[x as usize] + before) as usize])
                    }),
                };
                changed |= at[i].is_some();
            }
            if !changed {
                break;
            }
        }
        let mut placed = Vec::new();
        for (individual, at) in c.individuals.iter().zip(&at) {
            match at {
                Some(x) => placed.push((individual.name.clone(), *x)),
                None => return false,
            }
        }
        s.individuals = placed;
        true
    }

    /// The classes among `candidates` (contexts) that the independent check
    /// accepts, each with the atoms of the named classes of its element; and
    /// whether a structure with all individuals was accepted (looked for if
    /// `individuals`; their classes must be among `all`, the contexts the run's own test passed).
    pub fn verified(
        &self,
        c: &Check,
        all: &[u32],
        candidates: &[u32],
        root_of: &FxHashMap<u32, u32>,
        individuals: bool,
        stage: &mut usize,
    ) -> (Vec<(u32, Vec<u32>)>, bool) {
        // The individuals: a structure of their own, below the classes of those that are roots of
        // the asserted trees, checked with every assertion.
        let mut with = false;
        if individuals && !c.individuals.is_empty() {
            let tops = c.individuals.iter().filter(|i| i.parent.is_none());
            let own: Option<Vec<u32>> = tops.map(|i| root_of.get(&i.class).copied()).collect();
            if let Some(mut own) = own.filter(|own| own.iter().all(|n| all.contains(n))) {
                own.sort_unstable();
                own.dedup();
                let (found, placed) = self.verify_roots(c, &own, Some(root_of), &mut 0);
                with = placed && found.len() == own.len();
            }
        }
        (self.verify_roots(c, candidates, None, stage).0, with)
    }

    /// As [`Self::verified`], for one structure: without the assertions, or (`root_of`) with all
    /// individuals placed. `stage`: the shape to begin with, and on return the one that was accepted.
    fn verify_roots(
        &self,
        c: &Check,
        candidates: &[u32],
        root_of: Option<&FxHashMap<u32, u32>>,
        stage: &mut usize,
    ) -> (Vec<(u32, Vec<u32>)>, bool) {
        let mut roots = candidates.to_vec();
        // Folded; with own copies where predecessors are counted; in layers; both. Then classes are left out.
        let counted = c.counted.iter().any(|x| x[0] || x[1]);
        let mut shapes = vec![Shape { layers: 1, own: false }];
        shapes.extend(counted.then_some(Shape { layers: 1, own: true }));
        shapes.push(Shape { layers: 3, own: false });
        shapes.extend(counted.then_some(Shape { layers: 3, own: true }));
        let mut at = (*stage).min(shapes.len() - 1);
        for _ in 0..12 {
            let shape = shapes[at];
            let layers = format!("{} layers{}", shape.layers, if shape.own { ", own copies" } else { "" });
            if roots.is_empty() {
                break;
            }
            let Some(ex) = self.export(c, &roots, shape, root_of) else { break };
            let Exported { structure, root_names, child_off, children, origin, with_individuals } = ex;
            if root_of.is_some() && !with_individuals {
                break;
            }
            dump(&structure, with_individuals);
            let (n, edges, start) = (structure.n, structure.edges.len(), Instant::now());
            let plain = (c.both && n <= 3000)
                .then(|| finite_check::check_explicit(c.source, &structure, with_individuals));
            let found = match finite_check::check(&c.prepared, structure, with_individuals) {
                Ok(found) => found,
                Err(why) => {
                    timing(|| format!("  no check of the model: {why}"));
                    break;
                }
            };
            if let Some(Ok(model)) = plain {
                if model != found.failed.is_empty() {
                    eprintln!("horn contexts: CHECKS DIFFER (plain check: model {model}; {} elements fail)", found.failed.len());
                    std::process::abort();
                }
            }
            timing(|| {
                let first = found.first.as_ref().map_or(String::new(), |a| format!("; first: {a}"));
                format!(
                    "  check of {} classes: {layers}, {n} elements, {edges} edges, {:.1} s, {} elements fail{first} [{}]",
                    roots.len(),
                    start.elapsed().as_secs_f64(),
                    found.failed.len(),
                    found.work
                )
            });
            // Where the first failures are: for looking into a structure the check refuses.
            (!found.failed.is_empty()).then(|| timing(|| {
                let mut text = String::from("    fails at:");
                for x in found.failed.iter().take(3) {
                    let (n, depth) = origin[*x as usize];
                    let parents = children.iter().filter(|y| *y == x).count();
                    let names: Vec<&str> =
                        self.names(n).iter().take(4).map(|a| self.t.p.names[*a as usize].as_str()).collect();
                    let root = self.t.p.names[self.base.ctx[self.z[n].base as usize].root as usize].as_str();
                    text += &format!(" [element {x}, context of {root}, {parents} predecessors, own depth {depth}, classes {names:?}");
                    // Its own edges, or if it has none those of one predecessor.
                    let mut n = n;
                    if self.z[n].ks.is_empty() {
                        let above = (0..origin.len()).find(|p| {
                            children[child_off[*p] as usize..child_off[*p + 1] as usize].contains(x)
                        });
                        if let Some(p) = above {
                            n = origin[p].0;
                            text += &format!("; a predecessor: element {p}, own depth {}", origin[p].1);
                        }
                    }
                    let z = &self.z[n];
                    for i in 0..z.ks.len().min(12) {
                        let e = &self.t.p.exist[z.ks[i] as usize];
                        let written: Vec<String> = c.edges_of[e.role as usize]
                            .iter()
                            .map(|(r, turned)| format!("{}{}", if *turned != e.inv { "inverse " } else { "" }, c.roles[*r as usize]))
                            .collect();
                        text += &format!(
                            "; edge {}{} x{} counted {} written {written:?} to context {}",
                            if e.inv { "inverse " } else { "" },
                            self.t.p.role_names[e.role as usize],
                            self.share(n, i),
                            c.counted[e.role as usize][e.inv as usize],
                            z.tg[i]
                        );
                    }
                    text += "]";
                }
                text
            }));
            if found.failed.is_empty() {
                *stage = at;
                return (roots.into_iter().zip(root_names).collect(), with_individuals);
            }
            // The next shape; for a large structure not the one in layers (three times the
            // size, and it helps with loops and 2-cycles only): classes are left out at once.
            if at + 1 < shapes.len() && (shapes[at + 1].layers == shape.layers || n as usize <= LARGE) {
                at += 1;
                continue;
            }
            // Leave out every class that reaches an element at which an axiom fails.
            let mut parents: Vec<Vec<u32>> = vec![Vec::new(); n as usize];
            for x in 0..n as usize {
                for y in &children[child_off[x] as usize..child_off[x + 1] as usize] {
                    parents[*y as usize].push(x as u32);
                }
            }
            let mut bad = vec![false; n as usize];
            let mut stack = found.failed;
            stack.iter().for_each(|x| bad[*x as usize] = true);
            while let Some(x) = stack.pop() {
                for y in &parents[x as usize] {
                    if !std::mem::replace(&mut bad[*y as usize], true) {
                        stack.push(*y);
                    }
                }
            }
            let before = roots.len();
            roots = roots.iter().enumerate().filter(|(i, _)| !bad[*i]).map(|(_, n)| *n).collect();
            if roots.len() == before {
                break; // an element that no class reaches: cannot happen
            }
        }
        (Vec::new(), false)
    }
}

/// `KM_HC_DUMP=DIR` (measurements): every structure of at least
/// `KM_HC_DUMP_MIN` elements (default 100,000) is also written to a file in
/// `DIR`, for `km finite-check` ([`super::replay`]).
fn dump(structure: &Structure, assertions: bool) {
    let Some(dir) = std::env::var_os("KM_HC_DUMP") else { return };
    let least = std::env::var("KM_HC_DUMP_MIN").ok().and_then(|v| v.parse().ok()).unwrap_or(100_000);
    if structure.n < least {
        return;
    }
    static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let name = format!("s-{}-{}-{}.json", std::process::id(), NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed), structure.n);
    let Ok(file) = std::fs::File::create(std::path::Path::new(&dir).join(name)) else { return };
    let _ = serde_json::to_writer(std::io::BufWriter::new(file), &(assertions, structure));
}
