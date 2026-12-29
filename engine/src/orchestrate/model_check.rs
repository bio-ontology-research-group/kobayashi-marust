//! Check that a written model export (`km-model-v1`, docs/MODEL-EXPORT.md) is
//! a model of the source ontology, before `km classify --export-model`
//! publishes it.
//!
//! The export is read back from the exact JSON lines that would be written
//! (source IRIs, the role edges as given, the individuals of each element) and
//! every axiom of the source is evaluated on that finite interpretation. The
//! source is read by the frontend parser (as for the finite-cover route) in
//! full-IRI mode, so the check sees the source axioms, not the clause stream
//! the reasoner classified.
//!
//! Class expressions are evaluated as sets of elements (a set or the
//! complement of a set, so that negation costs nothing), memoised per
//! expression: an inclusion `C ⊑ D` holds iff `C ⊓ ¬D` is empty.
//!
//! The check declines (`Unchecked`) where it cannot decide: data properties
//! and datatypes, keys, rules, anonymous individuals, axioms the parser drops,
//! and exports with blocked nodes (their model is the unravelling, not the
//! finite structure). A `Model` verdict means every source axiom holds in the
//! written structure.

use std::collections::{HashMap, HashSet};

use crate::frontend::iri::IriRegistry;
use crate::frontend::parse;
use crate::frontend::sexpr::Node;
use crate::frontend::syntax::{Axiom, Concept, Role};

/// The outcome of checking one export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Every source axiom holds in the exported structure.
    Model,
    /// A source axiom fails (the message names it and an element).
    NotModel(String),
    /// The check cannot decide (the reason).
    Unchecked(String),
}

/// A finite interpretation over source IRIs.
#[derive(Debug, Default, Clone)]
pub(crate) struct Interpretation {
    pub n: usize,
    /// Element -> its classes (full IRIs).
    pub labels: Vec<HashSet<String>>,
    /// Role (full IRI) -> its edges.
    pub edges: HashMap<String, Vec<(usize, usize)>>,
    /// Individual (full IRI, or `_:label`) -> element.
    pub individuals: HashMap<String, usize>,
}

/// Read a `km-model-v1` export. `Err` is the reason it cannot be checked
/// (not an export of a model, blocked nodes, data values). With `aux`, the
/// auxiliary base model (`aux_*` lines) is read instead of the primary one;
/// `Ok(None)` when there is none.
pub(crate) fn read_export(text: &str, aux: bool) -> Result<Option<Interpretation>, String> {
    let (k_elem, k_edge, k_same) = if aux {
        ("aux_element", "aux_edge", "aux_same")
    } else {
        ("element", "edge", "same")
    };
    let mut m = Interpretation::default();
    let mut ids: HashMap<String, usize> = HashMap::new();
    let mut pending_edges: Vec<(String, String, String)> = Vec::new();
    for line in text.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let v: serde_json::Value =
            serde_json::from_str(line).map_err(|e| format!("unreadable export line: {e}"))?;
        let kind = v.get("kind").and_then(|k| k.as_str()).unwrap_or("");
        let s = |key: &str| v.get(key).and_then(|x| x.as_str()).unwrap_or("").to_string();
        match kind {
            "model" => {
                let status = s("status");
                if status != "ok" && status != "partial" {
                    return Err(format!("export status {status}"));
                }
                if v.get("blocked").and_then(|b| b.as_u64()).unwrap_or(0) > 0 {
                    return Err("blocked nodes: the model is the unravelling of the export".into());
                }
            }
            "value" if !aux => return Err("data values (the check is object-only)".into()),
            k if k == k_elem => {
                let e = m.labels.len();
                ids.insert(s("id"), e);
                let classes = v
                    .get("classes")
                    .and_then(|c| c.as_array())
                    .map(|a| a.iter().filter_map(|x| x.as_str().map(str::to_string)).collect())
                    .unwrap_or_default();
                m.labels.push(classes);
                if let Some(inds) = v.get("individuals").and_then(|c| c.as_array()) {
                    for i in inds.iter().filter_map(|x| x.as_str()) {
                        m.individuals.insert(i.to_string(), e);
                    }
                }
            }
            k if k == k_edge => pending_edges.push((s("role"), s("from"), s("to"))),
            k if k == k_same => {
                let Some(&e) = ids.get(&s("element")) else {
                    return Err("a same line names an unknown element".into());
                };
                if let Some(inds) = v.get("individuals").and_then(|c| c.as_array()) {
                    for i in inds.iter().filter_map(|x| x.as_str()) {
                        m.individuals.insert(i.to_string(), e);
                    }
                }
            }
            _ => {}
        }
    }
    if aux && m.labels.is_empty() {
        return Ok(None);
    }
    m.n = m.labels.len();
    for (r, f, t) in pending_edges {
        let (Some(&u), Some(&w)) = (ids.get(&f), ids.get(&t)) else {
            return Err("an edge names an unknown element".into());
        };
        m.edges.entry(r).or_default().push((u, w));
    }
    for es in m.edges.values_mut() {
        es.sort_unstable();
        es.dedup();
    }
    Ok(Some(m))
}

/// Constructs the check does not read (the parser maps some of them to
/// internal names or drops them). Checked on the canonical text.
const UNSUPPORTED: &[&str] = &[
    "DataSomeValuesFrom(",
    "DataAllValuesFrom(",
    "DataHasValue(",
    "DataMinCardinality(",
    "DataMaxCardinality(",
    "DataExactCardinality(",
    "DataPropertyAssertion(",
    "NegativeDataPropertyAssertion(",
    "DataPropertyDomain(",
    "DataPropertyRange(",
    "SubDataPropertyOf(",
    "EquivalentDataProperties(",
    "DisjointDataProperties(",
    "FunctionalDataProperty(",
    "DatatypeDefinition(",
    "HasKey(",
    "DLSafeRule(",
    "topDataProperty",
    "bottomDataProperty",
    "topObjectProperty",
    "bottomObjectProperty",
    "_:",
];

/// The parsed source: axioms over internal names and the registry that maps
/// them back to full IRIs.
pub(crate) struct Source {
    pub reg: IriRegistry,
    pub axioms: Vec<Axiom>,
}

/// Parse a functional-syntax source for checking (full IRIs), or the reason
/// it cannot be checked.
pub(crate) fn parse_source(text: &str) -> Result<Source, String> {
    let canonical = crate::frontend::builtin_aliases::canonicalize_full(text)
        .map_err(|e| format!("canonicalize: {e}"))?;
    for head in UNSUPPORTED {
        if canonical.contains(head) {
            return Err(format!("unsupported construct {}", head.trim_end_matches('(')));
        }
    }
    let canonical = super::finite_cover::desugar_domain_range(&canonical).map_err(|d| d.0)?;
    let mut reg = IriRegistry::new();
    let ontology = parse::parse_axioms(&mut reg, &canonical).map_err(|e| format!("parse: {}", e.0))?;
    if !ontology.dropped_source_axioms().is_empty() {
        return Err("the parser drops some source axioms".into());
    }
    let mut axioms: Vec<Axiom> = ontology.axioms_iter().cloned().collect();
    for ax in &axioms {
        if matches!(ax, Axiom::Rule(..) | Axiom::DataRule(..)) {
            return Err("rules".into());
        }
    }
    disjointness_as_written(&mut reg, &canonical, &mut axioms)?;
    Ok(Source { reg, axioms })
}

/// The check's own reading of `DisjointClasses` and `DisjointUnion`: every two
/// operands that are not the same text (names resolved) have to be disjoint.
///
/// The parser decides which operands are one operand; when it decided that
/// after simplifying them (up to 2.1.4), `DisjointClasses(A
/// ObjectIntersectionOf(A owl:Thing))` gave no axiom, here as on every route,
/// and a structure with a member of `A` passed the check. This reading takes
/// the operands as they are written and nothing from the parser's decision.
/// It asks for more than the specification where two operands are the same
/// expression written differently (`ObjectIntersectionOf(A B)` and
/// `ObjectIntersectionOf(B A)`): then a model can be refused, which costs an
/// answer of the method and never a wrong one.
fn disjointness_as_written(reg: &mut IriRegistry, text: &str, axioms: &mut Vec<Axiom>) -> Result<(), String> {
    if !text.contains("DisjointClasses") && !text.contains("DisjointUnion") {
        return Ok(());
    }
    let mut have: std::collections::HashSet<(Concept, Concept)> = std::collections::HashSet::new();
    for ax in axioms.iter() {
        if let Axiom::DisjointClasses(a, b) = ax {
            have.insert((a.clone(), b.clone()));
        }
    }
    let mut more = Vec::new();
    parse::for_each_ontology_child(text, |node| {
        let (skip, args) = match node {
            Node::List("DisjointClasses", args) => (0, args),
            Node::List("DisjointUnion", args) => (1, args),
            _ => return Ok(()),
        };
        let operands: Vec<&Node> = parse::strip_annotations(args).into_iter().skip(skip).collect();
        let texts: Vec<String> = operands.iter().map(|n| parse::serialize_node_resolved(n, reg.prefixes())).collect();
        let mut classes = Vec::with_capacity(operands.len());
        for operand in &operands {
            classes.push(parse::class_expression(reg, operand)?);
        }
        for i in 0..operands.len() {
            for j in i + 1..operands.len() {
                if texts[i] == texts[j] {
                    continue;
                }
                let (a, b) = (&classes[i], &classes[j]);
                if !have.contains(&(a.clone(), b.clone())) && !have.contains(&(b.clone(), a.clone())) {
                    have.insert((a.clone(), b.clone()));
                    more.push(Axiom::DisjointClasses(a.clone(), b.clone()));
                }
            }
        }
        Ok(())
    })
    .map_err(|e| format!("parse: {}", e.0))?;
    axioms.extend(more);
    Ok(())
}

/// The source classes (full IRIs) named in the axioms of a parsed source.
pub(crate) fn source_classes(source: &Source) -> std::collections::BTreeSet<String> {
    fn walk(c: &Concept, out: &mut std::collections::BTreeSet<String>) {
        match c {
            Concept::Name(n) => {
                out.insert(n.clone());
            }
            Concept::Not(x)
            | Concept::Exists(_, x)
            | Concept::Forall(_, x)
            | Concept::AtLeast(_, _, x)
            | Concept::AtMost(_, _, x) => walk(x, out),
            Concept::And(xs) | Concept::Or(xs) => xs.iter().for_each(|x| walk(x, out)),
            Concept::Top | Concept::Bottom | Concept::Nominal(_) | Concept::HasSelf(_) => {}
        }
    }
    let mut names = std::collections::BTreeSet::new();
    for ax in &source.axioms {
        match ax {
            Axiom::SubClassOf(a, b) | Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                walk(a, &mut names);
                walk(b, &mut names);
            }
            Axiom::ConceptAssertion(a, _) => walk(a, &mut names),
            _ => {}
        }
    }
    names
        .into_iter()
        .filter(|n| !n.starts_with("__"))
        .map(|n| source.reg.full_iri(&n))
        .collect()
}

/// A set of elements or the complement of one (`neg`), sorted.
#[derive(Clone, Debug)]
struct Ext {
    neg: bool,
    set: Vec<usize>,
}

impl Ext {
    fn pos(mut set: Vec<usize>) -> Self {
        set.sort_unstable();
        set.dedup();
        Ext { neg: false, set }
    }
    fn not(&self) -> Self {
        Ext { neg: !self.neg, set: self.set.clone() }
    }
    fn contains(&self, u: usize) -> bool {
        self.set.binary_search(&u).is_ok() != self.neg
    }
    fn is_empty(&self, n: usize) -> bool {
        if self.neg { self.set.len() >= n } else { self.set.is_empty() }
    }
    fn first(&self, n: usize) -> Option<usize> {
        if !self.neg {
            return self.set.first().copied();
        }
        (0..n).find(|u| self.set.binary_search(u).is_err())
    }
}

fn inter(a: &[usize], b: &[usize]) -> Vec<usize> {
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                out.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    out
}
fn minus(a: &[usize], b: &[usize]) -> Vec<usize> {
    a.iter().copied().filter(|x| b.binary_search(x).is_err()).collect()
}
fn union(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut v: Vec<usize> = a.iter().chain(b.iter()).copied().collect();
    v.sort_unstable();
    v.dedup();
    v
}

fn and(a: &Ext, b: &Ext) -> Ext {
    match (a.neg, b.neg) {
        (false, false) => Ext { neg: false, set: inter(&a.set, &b.set) },
        (false, true) => Ext { neg: false, set: minus(&a.set, &b.set) },
        (true, false) => Ext { neg: false, set: minus(&b.set, &a.set) },
        (true, true) => Ext { neg: true, set: union(&a.set, &b.set) },
    }
}

/// One role expression's adjacency (successors and predecessors).
struct Adj {
    out: HashMap<usize, Vec<usize>>,
    inc: HashMap<usize, Vec<usize>>,
    pairs: Vec<(usize, usize)>,
    set: HashSet<(usize, usize)>,
}

struct Checker<'a> {
    m: &'a Interpretation,
    reg: &'a IriRegistry,
    by_class: HashMap<&'a str, Vec<usize>>,
    adj: HashMap<String, Adj>,
    memo: HashMap<Concept, Ext>,
}

impl<'a> Checker<'a> {
    fn new(m: &'a Interpretation, reg: &'a IriRegistry) -> Self {
        let mut by_class: HashMap<&str, Vec<usize>> = HashMap::new();
        for (u, l) in m.labels.iter().enumerate() {
            for c in l {
                by_class.entry(c.as_str()).or_default().push(u);
            }
        }
        let mut adj = HashMap::new();
        for (r, es) in &m.edges {
            let mut a = Adj { out: HashMap::new(), inc: HashMap::new(), pairs: es.clone(), set: es.iter().copied().collect() };
            for &(u, v) in es {
                a.out.entry(u).or_default().push(v);
                a.inc.entry(v).or_default().push(u);
            }
            adj.insert(r.clone(), a);
        }
        Checker { m, reg, by_class, adj, memo: HashMap::new() }
    }

    /// The full IRI of an internal role name and whether it is inverted
    /// (`__inv__r` is the converse proxy of `r`).
    fn role_iri(&self, name: &str, inverse: bool) -> Result<(String, bool), String> {
        if let Some(base) = name.strip_prefix("__inv__") {
            return Ok((self.reg.full_iri(base), !inverse));
        }
        if name.starts_with("__") {
            return Err(format!("internal role {name}"));
        }
        Ok((self.reg.full_iri(name), inverse))
    }

    fn role_of(&self, r: &Role) -> Result<Option<(String, bool)>, String> {
        match r {
            Role::Name(n) => self.role_iri(n, false).map(Some),
            Role::Inverse(n) => self.role_iri(n, true).map(Some),
            Role::Universal => Ok(None),
        }
    }

    /// Successors of `u` along `r` (`None` for the universal role).
    fn succ(&self, r: &(String, bool), u: usize) -> &[usize] {
        let Some(a) = self.adj.get(&r.0) else { return &[] };
        let map = if r.1 { &a.inc } else { &a.out };
        map.get(&u).map(Vec::as_slice).unwrap_or(&[])
    }
    fn pred(&self, r: &(String, bool), v: usize) -> &[usize] {
        self.succ(&(r.0.clone(), !r.1), v)
    }
    fn has_edge(&self, r: &(String, bool), u: usize, v: usize) -> bool {
        let Some(a) = self.adj.get(&r.0) else { return false };
        if r.1 { a.set.contains(&(v, u)) } else { a.set.contains(&(u, v)) }
    }
    fn pairs(&self, r: &(String, bool)) -> Vec<(usize, usize)> {
        let Some(a) = self.adj.get(&r.0) else { return Vec::new() };
        if r.1 { a.pairs.iter().map(|&(u, v)| (v, u)).collect() } else { a.pairs.clone() }
    }

    fn element_of(&self, ind: &str) -> Result<usize, String> {
        let full = self.reg.full_iri(ind);
        self.m
            .individuals
            .get(&full)
            .copied()
            .ok_or_else(|| format!("individual {full} has no element"))
    }

    /// `#{v : r(u, v) ∧ v ∈ c} ≥ k` for every `u`, as a set.
    fn at_least(&mut self, k: i64, r: &Role, c: &Concept) -> Result<Ext, String> {
        let n = self.m.n;
        if k <= 0 {
            return Ok(Ext { neg: true, set: Vec::new() });
        }
        let filler = self.ext(c)?;
        let Some(role) = self.role_of(r)? else {
            // universal role: every element sees every element
            let count = if filler.neg { n - filler.set.len() } else { filler.set.len() };
            return Ok(if count as i64 >= k { Ext { neg: true, set: Vec::new() } } else { Ext::pos(Vec::new()) });
        };
        let mut count: HashMap<usize, i64> = HashMap::new();
        if filler.neg {
            for (u, v) in self.pairs(&role) {
                if filler.contains(v) {
                    *count.entry(u).or_default() += 1;
                }
            }
        } else {
            for &v in &filler.set {
                for &u in self.pred(&role, v) {
                    *count.entry(u).or_default() += 1;
                }
            }
        }
        Ok(Ext::pos(count.into_iter().filter(|&(_, c)| c >= k).map(|(u, _)| u).collect()))
    }

    fn ext(&mut self, c: &Concept) -> Result<Ext, String> {
        if let Some(e) = self.memo.get(c) {
            return Ok(e.clone());
        }
        let e = match c {
            Concept::Top => Ext { neg: true, set: Vec::new() },
            Concept::Bottom => Ext::pos(Vec::new()),
            Concept::Name(name) => {
                if name.starts_with("__") {
                    return Err(format!("internal class {name}"));
                }
                let full = self.reg.full_iri(name);
                Ext::pos(self.by_class.get(full.as_str()).cloned().unwrap_or_default())
            }
            Concept::Nominal(a) => Ext::pos(vec![self.element_of(a)?]),
            Concept::Not(x) => self.ext(x)?.not(),
            Concept::And(xs) => {
                let mut acc = Ext { neg: true, set: Vec::new() };
                for x in xs {
                    let e = self.ext(x)?;
                    acc = and(&acc, &e);
                }
                acc
            }
            Concept::Or(xs) => {
                let mut acc = Ext { neg: true, set: Vec::new() };
                for x in xs {
                    let e = self.ext(x)?.not();
                    acc = and(&acc, &e);
                }
                acc.not()
            }
            Concept::Exists(r, x) => self.at_least(1, r, x)?,
            Concept::Forall(r, x) => self.at_least(1, r, &Concept::Not(x.clone()))?.not(),
            Concept::AtLeast(k, r, x) => self.at_least(*k, r, x)?,
            Concept::AtMost(k, r, x) => self.at_least(k + 1, r, x)?.not(),
            Concept::HasSelf(r) => match self.role_of(r)? {
                None => Ext { neg: true, set: Vec::new() },
                Some(role) => Ext::pos(
                    self.pairs(&role).into_iter().filter(|&(u, v)| u == v).map(|(u, _)| u).collect(),
                ),
            },
        };
        self.memo.insert(c.clone(), e.clone());
        Ok(e)
    }

    /// `Ok(None)` when the axiom holds, `Ok(Some(element))` (or a message)
    /// when it fails.
    fn axiom(&mut self, ax: &Axiom) -> Result<Option<String>, String> {
        let n = self.m.n;
        let fail_at = |u: Option<usize>| Some(u.map(|u| format!("e{u}")).unwrap_or_default());
        let incl = |this: &mut Self, c: &Concept, d: &Concept| -> Result<Option<String>, String> {
            let bad = and(&this.ext(c)?, &this.ext(d)?.not());
            Ok(if bad.is_empty(n) { None } else { fail_at(bad.first(n)) })
        };
        let named = |this: &Self, r: &str| this.role_iri(r, false);
        Ok(match ax {
            Axiom::SubClassOf(c, d) => incl(self, c, d)?,
            Axiom::EquivalentClasses(c, d) => match incl(self, c, d)? {
                Some(e) => Some(e),
                None => incl(self, d, c)?,
            },
            Axiom::DisjointClasses(c, d) => {
                let both = and(&self.ext(c)?, &self.ext(d)?);
                if both.is_empty(n) { None } else { fail_at(both.first(n)) }
            }
            Axiom::RoleInclusion(r, s) => {
                let (r, s) = (named(self, r)?, named(self, s)?);
                self.pairs(&r).into_iter().find(|&(u, v)| !self.has_edge(&s, u, v)).map(|(u, _)| format!("e{u}"))
            }
            Axiom::RoleChain(chain, s) => {
                let s = named(self, s)?;
                let chain: Vec<(String, bool)> =
                    chain.iter().map(|r| named(self, r)).collect::<Result<_, _>>()?;
                let mut found = None;
                'outer: for u in 0..n {
                    let mut cur: Vec<usize> = vec![u];
                    for r in &chain {
                        let mut next: Vec<usize> = cur.iter().flat_map(|&x| self.succ(r, x).iter().copied()).collect();
                        next.sort_unstable();
                        next.dedup();
                        cur = next;
                        if cur.is_empty() {
                            continue 'outer;
                        }
                    }
                    if cur.iter().any(|&v| !self.has_edge(&s, u, v)) {
                        found = Some(format!("e{u}"));
                        break;
                    }
                }
                found
            }
            Axiom::TransitiveRole(r) => {
                let r = named(self, r)?;
                let mut found = None;
                for (u, v) in self.pairs(&r) {
                    if self.succ(&r, v).iter().any(|&w| !self.has_edge(&r, u, w)) {
                        found = Some(format!("e{u}"));
                        break;
                    }
                }
                found
            }
            Axiom::SymmetricRole(r) | Axiom::AsymmetricRole(r) => {
                let sym = matches!(ax, Axiom::SymmetricRole(_));
                let r = named(self, r)?;
                self.pairs(&r)
                    .into_iter()
                    .find(|&(u, v)| self.has_edge(&r, v, u) != sym)
                    .map(|(u, _)| format!("e{u}"))
            }
            Axiom::ReflexiveRole(r) => {
                let r = named(self, r)?;
                (0..n).find(|&u| !self.has_edge(&r, u, u)).map(|u| format!("e{u}"))
            }
            Axiom::IrreflexiveRole(r) => {
                let r = named(self, r)?;
                self.pairs(&r).into_iter().find(|&(u, v)| u == v).map(|(u, _)| format!("e{u}"))
            }
            Axiom::InverseRoles(r, s) => {
                let (r, s) = (named(self, r)?, named(self, s)?);
                let s_inv = (s.0.clone(), !s.1);
                let r_inv = (r.0.clone(), !r.1);
                self.pairs(&r)
                    .into_iter()
                    .find(|&(u, v)| !self.has_edge(&s_inv, u, v))
                    .or_else(|| self.pairs(&s).into_iter().find(|&(u, v)| !self.has_edge(&r_inv, u, v)))
                    .map(|(u, _)| format!("e{u}"))
            }
            Axiom::FunctionalRole(r) | Axiom::InverseFunctionalRole(r) => {
                let mut r = named(self, r)?;
                if matches!(ax, Axiom::InverseFunctionalRole(_)) {
                    r.1 = !r.1;
                }
                (0..n).find(|&u| self.succ(&r, u).len() > 1).map(|u| format!("e{u}"))
            }
            Axiom::DisjointRoles(r, s) => {
                let (r, s) = (named(self, r)?, named(self, s)?);
                self.pairs(&r).into_iter().find(|&(u, v)| self.has_edge(&s, u, v)).map(|(u, _)| format!("e{u}"))
            }
            Axiom::ConceptAssertion(c, a) => {
                let u = self.element_of(a)?;
                if self.ext(c)?.contains(u) { None } else { Some(format!("e{u}")) }
            }
            Axiom::RoleAssertion(r, a, b) | Axiom::NegativeRoleAssertion(r, a, b) => {
                let positive = matches!(ax, Axiom::RoleAssertion(..));
                let r = named(self, r)?;
                let (u, v) = (self.element_of(a)?, self.element_of(b)?);
                if self.has_edge(&r, u, v) == positive { None } else { Some(format!("e{u}")) }
            }
            Axiom::SameIndividual(a, b) | Axiom::DifferentIndividuals(a, b) => {
                let same = matches!(ax, Axiom::SameIndividual(..));
                let (u, v) = (self.element_of(a)?, self.element_of(b)?);
                if (u == v) == same { None } else { Some(format!("e{u}")) }
            }
            Axiom::Rule(..) | Axiom::DataRule(..) => return Err("rules".into()),
        })
    }
}

/// An axiom for a message (internal short names, at most 400 bytes).
fn show(ax: &Axiom) -> String {
    let mut s = format!("{ax:?}");
    if s.len() > 400 {
        let mut cut = 400;
        while !s.is_char_boundary(cut) {
            cut -= 1;
        }
        s.truncate(cut);
        s.push('…');
    }
    s
}

/// Check one interpretation against the parsed source.
pub(crate) fn check_interpretation(source: &Source, m: &Interpretation) -> Verdict {
    if m.n == 0 {
        return Verdict::NotModel("the export has no elements (a model has a nonempty domain)".into());
    }
    check_axioms(&source.reg, source.axioms.iter(), m)
}

/// Check one interpretation against some axioms of a parsed source.
pub(crate) fn check_axioms<'a>(
    reg: &IriRegistry,
    axioms: impl Iterator<Item = &'a Axiom>,
    m: &Interpretation,
) -> Verdict {
    if m.n == 0 {
        return Verdict::NotModel("the export has no elements (a model has a nonempty domain)".into());
    }
    let mut ck = Checker::new(m, reg);
    for ax in axioms {
        match ck.axiom(ax) {
            Ok(None) => {}
            Ok(Some(at)) => {
                return Verdict::NotModel(format!("axiom {} fails at {at}", show(ax)))
            }
            Err(reason) => {
                // An individual without an element is a defect of the export,
                // not a limit of the check.
                if reason.starts_with("individual ") {
                    return Verdict::NotModel(reason);
                }
                return Verdict::Unchecked(reason);
            }
        }
    }
    Verdict::Model
}

/// A `witness` (or `aux_witness`) line that the structure does not bear out:
/// its element is not an element of that model, or is not in the class. The
/// line claims that the class has an instance in the model.
fn witness_defect(export: &str) -> Option<String> {
    let mut classes: HashMap<(bool, String), HashSet<String>> = HashMap::new();
    let mut witnesses: Vec<(bool, String, String)> = Vec::new();
    for line in export.lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else { continue };
        let s = |key: &str| v.get(key).and_then(|x| x.as_str()).unwrap_or("").to_string();
        let kind = s("kind");
        let aux = kind.starts_with("aux_");
        match kind.trim_start_matches("aux_") {
            "element" => {
                let cs = v
                    .get("classes")
                    .and_then(|c| c.as_array())
                    .map(|a| a.iter().filter_map(|x| x.as_str().map(str::to_string)).collect())
                    .unwrap_or_default();
                classes.insert((aux, s("id")), cs);
            }
            "witness" => witnesses.push((aux, s("class"), s("element"))),
            _ => {}
        }
    }
    for (aux, class, element) in witnesses {
        match classes.get(&(aux, element.clone())) {
            None => return Some(format!("the witness of {class} names {element}, which is not an element")),
            Some(cs) if !cs.contains(&class) => {
                return Some(format!("the witness {element} of {class} is not in that class"))
            }
            Some(_) => {}
        }
    }
    None
}

/// Check a written export (JSON lines) against a functional-syntax source:
/// the primary model, and the auxiliary base model when present.
pub fn check_export(source_text: &str, export: &str) -> Verdict {
    let primary = match read_export(export, false) {
        Ok(Some(m)) => m,
        Ok(None) => return Verdict::Unchecked("no model in the export".into()),
        Err(reason) => return Verdict::Unchecked(reason),
    };
    let source = match parse_source(source_text) {
        Ok(s) => s,
        Err(reason) => return Verdict::Unchecked(reason),
    };
    match check_interpretation(&source, &primary) {
        Verdict::Model => {}
        other => return other,
    }
    if let Some(defect) = witness_defect(export) {
        return Verdict::NotModel(defect);
    }
    match read_export(export, true) {
        Ok(Some(aux)) => match check_interpretation(&source, &aux) {
            Verdict::Model => Verdict::Model,
            Verdict::NotModel(why) => Verdict::NotModel(format!("auxiliary base model: {why}")),
            other => other,
        },
        _ => Verdict::Model,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn export(lines: &[&str]) -> String {
        let mut s = String::from(
            "{\"kind\":\"model\",\"format\":\"km-model-v1\",\"status\":\"ok\",\"route\":\"t\",\"blocked\":0}\n",
        );
        for l in lines {
            s.push_str(l);
            s.push('\n');
        }
        s
    }

    const ONT: &str = "Ontology(<urn:t>\n\
        InverseFunctionalObjectProperty(<urn:r>)\n\
        SubClassOf(<urn:A> ObjectIntersectionOf(ObjectSomeValuesFrom(<urn:s> <urn:B>) ObjectSomeValuesFrom(<urn:s> <urn:C>)))\n\
        SubClassOf(<urn:A> ObjectHasSelf(<urn:r>))\n\
        DisjointClasses(<urn:B> <urn:C>)\n\
        SubClassOf(<urn:C> ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(<urn:r>) <urn:A>) ObjectSomeValuesFrom(ObjectInverseOf(<urn:r>) <urn:B>)))\n\
        ClassAssertion(<urn:A> <urn:x>)\n)";

    /// The check's own reading of disjointness (reviewer finding F1 of 2.1.5).
    #[test]
    fn disjoint_operands_are_read_as_written() {
        let disjoint = |body: &str| -> Vec<(Concept, Concept)> {
            let source = parse_source(&format!("Ontology(<urn:t>\n{body}\n)")).unwrap();
            let all = source.axioms.iter();
            all.filter_map(|ax| if let Axiom::DisjointClasses(a, b) = ax { Some((a.clone(), b.clone())) } else { None })
                .collect()
        };
        let whole = |pairs: &[(Concept, Concept)]| {
            pairs.iter().any(|(a, b)| a == b || *a == Concept::Top || *b == Concept::Top)
        };
        const THING: &str = "<http://www.w3.org/2002/07/owl#Thing>";
        for body in [
            format!("DisjointClasses(<urn:A> ObjectIntersectionOf(<urn:A> {THING}) <urn:B>)"),
            "DisjointClasses(<urn:A> ObjectIntersectionOf(<urn:A> <urn:A>))".to_string(),
            format!("DisjointUnion(<urn:D> <urn:A> ObjectIntersectionOf(<urn:A> {THING}))"),
            // Stricter than the specification: the same expression in another order.
            "DisjointClasses(<urn:B> ObjectIntersectionOf(<urn:A> <urn:D>) ObjectIntersectionOf(<urn:D> <urn:A>))".to_string(),
        ] {
            assert!(whole(&disjoint(&body)), "{body}: {:?}", disjoint(&body));
        }
        for body in ["DisjointClasses(<urn:B> <urn:A> <urn:A>)", "DisjointUnion(<urn:D> <urn:B> <urn:A> <urn:A>)"] {
            let pairs = disjoint(body);
            assert!(!whole(&pairs) && pairs.len() == 1, "{body}: {pairs:?}");
        }
    }

    #[test]
    fn accepts_the_hand_model_and_rejects_the_old_export() {
        let good = export(&[
            r#"{"kind":"element","id":"e0","classes":["urn:A","urn:B"],"individuals":["urn:x"]}"#,
            r#"{"kind":"element","id":"e1","classes":["urn:C"]}"#,
            r#"{"kind":"edge","role":"urn:r","from":"e0","to":"e0"}"#,
            r#"{"kind":"edge","role":"urn:r","from":"e0","to":"e1"}"#,
            r#"{"kind":"edge","role":"urn:s","from":"e0","to":"e0"}"#,
            r#"{"kind":"edge","role":"urn:s","from":"e0","to":"e1"}"#,
        ]);
        assert_eq!(check_export(ONT, &good), Verdict::Model);
        // the C element has no r-predecessor (KM 1.9.0's export of this input)
        let bad = export(&[
            r#"{"kind":"element","id":"e0","classes":["urn:A"],"individuals":["urn:x"]}"#,
            r#"{"kind":"element","id":"e1","classes":["urn:C"]}"#,
            r#"{"kind":"element","id":"e2","classes":["urn:B"]}"#,
            r#"{"kind":"edge","role":"urn:r","from":"e0","to":"e0"}"#,
            r#"{"kind":"edge","role":"urn:s","from":"e0","to":"e1"}"#,
            r#"{"kind":"edge","role":"urn:s","from":"e0","to":"e2"}"#,
        ]);
        assert!(matches!(check_export(ONT, &bad), Verdict::NotModel(_)));
    }

    #[test]
    fn functional_reflexive_and_assertions() {
        let ont = "Ontology(<urn:t>\nFunctionalObjectProperty(<urn:r>)\nReflexiveObjectProperty(<urn:q>)\n\
                   ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>)\nDifferentIndividuals(<urn:a> <urn:b>)\n)";
        let two = |extra: &str| {
            let mut v = vec![
                r#"{"kind":"element","id":"e0","classes":[],"individuals":["urn:a"]}"#.to_string(),
                r#"{"kind":"element","id":"e1","classes":[],"individuals":["urn:b"]}"#.to_string(),
                r#"{"kind":"edge","role":"urn:r","from":"e0","to":"e1"}"#.to_string(),
                r#"{"kind":"edge","role":"urn:q","from":"e0","to":"e0"}"#.to_string(),
                r#"{"kind":"edge","role":"urn:q","from":"e1","to":"e1"}"#.to_string(),
            ];
            if !extra.is_empty() {
                v.push(extra.to_string());
            }
            let refs: Vec<&str> = v.iter().map(String::as_str).collect();
            export(&refs)
        };
        assert_eq!(check_export(ont, &two("")), Verdict::Model);
        assert!(matches!(
            check_export(ont, &two(r#"{"kind":"edge","role":"urn:r","from":"e0","to":"e0"}"#)),
            Verdict::NotModel(_)
        ));
        let no_loop = export(&[
            r#"{"kind":"element","id":"e0","classes":[],"individuals":["urn:a"]}"#,
            r#"{"kind":"element","id":"e1","classes":[],"individuals":["urn:b"]}"#,
            r#"{"kind":"edge","role":"urn:r","from":"e0","to":"e1"}"#,
            r#"{"kind":"edge","role":"urn:q","from":"e0","to":"e0"}"#,
        ]);
        assert!(matches!(check_export(ont, &no_loop), Verdict::NotModel(_)));
    }

    #[test]
    fn a_witness_outside_its_class_is_a_defect() {
        let ont = "Ontology(<urn:t>\nSubClassOf(<urn:A> <urn:B>)\n)";
        let elements = [
            r#"{"kind":"element","id":"e0","classes":["urn:A","urn:B"]}"#,
            r#"{"kind":"element","id":"e1","classes":["urn:B"]}"#,
        ];
        let with = |w: &str| export(&[elements[0], elements[1], w]);
        assert_eq!(check_export(ont, &with(r#"{"kind":"witness","class":"urn:A","element":"e0","exact":true}"#)), Verdict::Model);
        assert!(matches!(
            check_export(ont, &with(r#"{"kind":"witness","class":"urn:A","element":"e1","exact":true}"#)),
            Verdict::NotModel(_)
        ));
        assert!(matches!(
            check_export(ont, &with(r#"{"kind":"witness","class":"urn:A","element":"e7","exact":true}"#)),
            Verdict::NotModel(_)
        ));
    }

    #[test]
    fn declines_data_and_blocked() {
        let ont = "Ontology(<urn:t>\nDataPropertyAssertion(<urn:p> <urn:a> \"1\")\n)";
        let e = export(&[r#"{"kind":"element","id":"e0","classes":[],"individuals":["urn:a"]}"#]);
        assert!(matches!(check_export(ont, &e), Verdict::Unchecked(_)));
        let blocked = "{\"kind\":\"model\",\"status\":\"ok\",\"blocked\":1}\n";
        assert!(matches!(check_export("Ontology(<urn:t>)", blocked), Verdict::Unchecked(_)));
    }
}
