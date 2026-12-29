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
//! Individuals. The source handed to the worker has no assertions: each
//! individual was made a class (`crate::orchestrate::horn_contexts`). The check
//! is against the source WITH its assertions when the classes of all
//! individuals are among those to report: the element of a root individual is
//! that of its class, the element of another is the successor made for the
//! asserted edge. Otherwise the check leaves the assertions out, and its result
//! is used only if a structure with the individuals was verified in some run
//! (`Check::individuals_verified`): the disjoint union of a model of all axioms
//! and a model of the axioms without assertions is a model of all axioms,
//! because without nominals and the universal role no axiom relates the two
//! parts (the worker's caller refuses sources with either).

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
    pub individuals: Vec<Individual>,
    /// Also run the plain check on small structures and compare (`KM_HC_CHECK=both`).
    both: bool,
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
        Ok(Check { source, prepared, classes, class_of, roles, edges_of, individuals: list, both })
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
    pub fn export(&self, c: &Check, roots: &[u32], root_of: Option<&FxHashMap<u32, u32>>) -> Option<Exported> {
        let p = self.t.p;
        let mut s = Structure { classes: c.classes.clone(), roles: c.roles.clone(), ..Structure::default() };
        s.members = vec![Vec::new(); s.classes.len()];
        let mut element: FxHashMap<(u32, u32), u32> = FxHashMap::default();
        let mut order: Vec<u32> = Vec::new();
        for n in roots {
            element.insert((*n, 0), order.len() as u32);
            order.push(*n);
        }
        let mut root_names = vec![Vec::new(); roots.len()];
        let (mut child_off, mut children) = (Vec::new(), Vec::new());
        // The named classes of a base label, found once.
        let mut base_classes: FxHashMap<u32, Rc<Vec<u32>>> = FxHashMap::default();
        let mut x = 0;
        while x < order.len() {
            let n = order[x];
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
                for slot in slots[i].0..slots[i].0 + slots[i].1 {
                    let next = order.len() as u32;
                    let y = *element.entry((target, slot)).or_insert_with(|| {
                        order.push(target);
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
        let with_individuals = root_of.is_some_and(|root_of| self.place_individuals(c, root_of, &element, &mut s));
        Some(Exported { structure: s, root_names, child_off, children, with_individuals })
    }

    /// Gives every individual its element; `false` (and none placed) if one has none.
    fn place_individuals(
        &self,
        c: &Check,
        root_of: &FxHashMap<u32, u32>,
        element: &FxHashMap<(u32, u32), u32>,
        s: &mut Structure,
    ) -> bool {
        // (context, slot) of each individual; those above come first or are found by repetition.
        let mut at: Vec<Option<(u32, u32)>> = vec![None; c.individuals.len()];
        for _ in 0..=c.individuals.len() {
            let mut changed = false;
            for (i, individual) in c.individuals.iter().enumerate() {
                if at[i].is_some() {
                    continue;
                }
                at[i] = match individual.parent {
                    None => root_of.get(&individual.class).map(|n| (*n, 0)),
                    Some((above, role)) => at[above].and_then(|(n, _)| {
                        let z = &self.z[n];
                        let slots = self.slots(n);
                        let made = |i: &usize| self.t.p.exist[z.ks[*i] as usize].role == role && slots[*i].1 > 0;
                        (0..z.ks.len()).find(made).map(|i| (z.tg[i], slots[i].0))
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
            match (*at).and_then(|k| element.get(&k)) {
                Some(x) => placed.push((individual.name.clone(), *x)),
                None => return false,
            }
        }
        s.individuals = placed;
        true
    }

    /// The classes among `candidates` (contexts) that the independent check
    /// accepts, each with the atoms of the named classes of its element; and
    /// whether the structure was checked with the individuals.
    pub fn verified(&self, c: &Check, candidates: &[u32], root_of: &FxHashMap<u32, u32>) -> (Vec<(u32, Vec<u32>)>, bool) {
        let mut roots = candidates.to_vec();
        for _ in 0..8 {
            if roots.is_empty() {
                break;
            }
            let in_roots: FxHashSet<u32> = roots.iter().copied().collect();
            let all = !c.individuals.is_empty()
                && c.individuals.iter().all(|i| root_of.get(&i.class).is_some_and(|n| in_roots.contains(n)));
            let Some(ex) = self.export(c, &roots, all.then_some(root_of)) else { break };
            let Exported { structure, root_names, child_off, children, with_individuals } = ex;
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
                    "  check of {} classes: {n} elements, {edges} edges, {:.1} s, {} elements fail{first}",
                    roots.len(),
                    start.elapsed().as_secs_f64(),
                    found.failed.len()
                )
            });
            if found.failed.is_empty() {
                return (roots.into_iter().zip(root_names).collect(), with_individuals);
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
