//! Exact source rewrite: private unknown-datatype Boolean subexpressions.
//!
//! Under `--unknown-datatypes=free`, an ontology may define classes using
//! Boolean combinations of unary data restrictions over unknown (non-OWL-2,
//! non-defined) datatypes and literals of those datatypes (for example
//! `DataAllValuesFrom(:p DataOneOf("0"^^:int))` or a disjunction of
//! `DataExactCardinality(1 :p :double)` + `DataAllValuesFrom(:p DataOneOf(...))`
//! clauses) whose data-property RBox component is otherwise completely private.
//!
//! # Exactness theorem
//!
//! Suppose `Φ_1, …, Φ_m` are maximal pure-data Boolean class expressions in
//! class axioms of `O`, each mentioning at least one unknown non-defined
//! datatype (as an atomic range or literal datatype), using only `rdfs:Literal`,
//! unknown non-defined datatypes, and `DataOneOf` / `DataIntersectionOf` /
//! `DataUnionOf` / `DataComplementOf` over them. Suppose further that:
//!
//! 1. Each `Φ_i` owns a pairwise-disjoint undirected RBox connected component
//!    `P_i` (`SubDataPropertyOf` ignoring `owl:topDataProperty`, and
//!    `EquivalentDataProperties`).
//! 2. Outside `Φ_i`, declarations, and annotations, every `p ∈ P_i` occurs
//!    only in `SubDataPropertyOf(p q)` (`q ∈ P_i ∪ {owl:topDataProperty}`),
//!    `EquivalentDataProperties` within `P_i`, named-class
//!    `DataPropertyDomain(p C)`, and `DataPropertyRange(p R)` where `R` is
//!    `rdfs:Literal`, an atomic unknown non-defined datatype `U`, or (when
//!    `Φ_i` contains no `DataOneOf`/`DataHasValue` literals) a built-in OWL 2
//!    data range whose component-wide intersection `I_comp = ⋂ R` has exact
//!    value-space size at least the number of distinct witness values used by
//!    `S_1`. (In particular, no assertions, `FunctionalDataProperty`,
//!    `DisjointDataProperties`, `HasKey`, `DLSafeRule`, or other class
//!    expressions mention any `p ∈ P_i`.)
//! 3. Every unknown datatype `U` occurring in any accepted `Φ_i` or in any
//!    `DataPropertyRange(p U)` (`p ∈ P_i`) is non-defined and occurs nowhere
//!    else in logical axioms of `O` outside the accepted candidates,
//!    declarations, and annotations (`U_priv`).
//!
//! Let `b_0 = eval(Φ_i, S_∅)` be the truth value of `Φ_i` when every `p ∈ P_i`
//! is empty, and let `Φ_target = if b_0 { ¬Φ_i } else { Φ_i }`.
//! Let `D_req` be a sound under-approximation of the named domain classes
//! forced on `x` whenever `x ∈ Φ_target^J` holds in ANY model `J ⊨ O` (under
//! any interpretation of `U_priv` and literals).
//! Suppose there is a verified finite assignment `S_1 = (V_p)_{p ∈ P_i}` (under
//! `U^J = Δ_D` for all `U ∈ U_priv` and injective literal interpretation) such
//! that:
//! * `V_p ⊆ V_q` for every `SubDataPropertyOf(p q)` / `EquivalentDataProperties`
//!   in `P_i`,
//! * whenever `V_p ≠ ∅`, every inherited domain class of `p` lies in `D_req`,
//! * `eval(Φ_target, S_1) == true`.
//!
//! Replacing each `Φ_i` with `R_i` (`ObjectIntersectionOf(fresh_i, D_req...)`
//! when `!b_0`, or `ObjectUnionOf(fresh_i, ObjectComplementOf(C) for C in D_req)`
//! when `b_0`) and removing the RBox/domain/range axioms of `P_i` (preserving
//! declarations of undeclared domain classes) yields `O'` with the exact same
//! consistency, unsatisfiable classes, and class subsumptions on `O`'s
//! signature:
//!
//! * **O → O'**: Given any `J ⊨ O`, set `fresh_i^I := Φ_i^J`. By soundness of
//!   `D_req`, `R_i^I = Φ_i^J` pointwise for every `x ∈ Δ_J`, so `I ⊨ O'`.
//! * **O' → O**: Given any `I ⊨ O'`, set `U^J := Δ_D` for all `U ∈ U_priv`,
//!   interpret distinct unknown literals injectively in infinite `Δ_D`, and for
//!   each `x ∈ Δ_I` assign `S_1` to `(p^J(x))_{p ∈ P_i}` when `x ∈ R_i^I` (if
//!   `!b_0`) or `x ∉ R_i^I` (if `b_0`), and `S_∅` otherwise. Every RBox,
//!   range (`Δ_D`), and domain (`Dom(p) ⊆ D_req`) axiom holds, and `Φ_i^J =
//!   R_i^I` pointwise for every `x ∈ Δ_I`, so `J ⊨ O`.

use std::collections::{BTreeMap, BTreeSet};

use crate::fxhash::FxHashSet;

use super::closed_enumerations::axiom_end;
use super::free_datatypes::{owl2_datatype, Names};
use super::parse::{glue_literal, glue_literal_resolved, strip_annotations};
use super::sexpr::{Node, Parser};

const NAMESPACE_STEM: &str = "urn:km:internal:private-data-expr";
const TOP_DP: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const BOTTOM_DP: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
const RDFS_LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";
const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

const MAX_WITNESS_CARD: u64 = 64;
const MAX_DNF_BRANCHES: usize = 32;

#[derive(Clone, Debug)]
enum DataRange {
    Top,
    UnknownDt(String),
    OneOf(Vec<(String, String)>),
    And(Vec<DataRange>),
    Or(Vec<DataRange>),
    Not(Box<DataRange>),
}

#[derive(Clone, Debug)]
enum DataExpr {
    And(Vec<DataExpr>),
    Or(Vec<DataExpr>),
    Not(Box<DataExpr>),
    Some(String, DataRange),
    All(String, DataRange),
    Min(u64, String, DataRange),
    Max(u64, String, DataRange),
    Exact(u64, String, DataRange),
}

#[derive(Clone, Debug)]
enum Nnf {
    Top,
    Bottom,
    Some(String, DataRange),
    All(String, DataRange),
    Min(u64, String, DataRange),
    Max(u64, String, DataRange),
    And(Vec<Nnf>),
    Or(Vec<Nnf>),
}

impl DataRange {
    fn collect_unknown_dts(&self, out: &mut BTreeSet<String>) {
        match self {
            DataRange::Top => {}
            DataRange::UnknownDt(dt) => {
                out.insert(dt.clone());
            }
            DataRange::OneOf(lits) => {
                for (_, dt) in lits {
                    out.insert(dt.clone());
                }
            }
            DataRange::And(items) | DataRange::Or(items) => {
                for item in items {
                    item.collect_unknown_dts(out);
                }
            }
            DataRange::Not(inner) => inner.collect_unknown_dts(out),
        }
    }

    fn collect_lits(&self, out: &mut BTreeSet<(String, String)>) {
        match self {
            DataRange::Top | DataRange::UnknownDt(_) => {}
            DataRange::OneOf(lits) => {
                for lit in lits {
                    out.insert(lit.clone());
                }
            }
            DataRange::And(items) | DataRange::Or(items) => {
                for item in items {
                    item.collect_lits(out);
                }
            }
            DataRange::Not(inner) => inner.collect_lits(out),
        }
    }

    /// Evaluate membership of value `v` under `U^J = Δ_D` for all `U ∈ U_priv`
    /// and injective literal map `lit_ids`. Exact for every finite value set
    /// drawn from `0..universe`.
    fn contains(&self, v: usize, lit_ids: &BTreeMap<(String, String), usize>) -> bool {
        match self {
            DataRange::Top | DataRange::UnknownDt(_) => true,
            DataRange::OneOf(lits) => lits.iter().any(|lit| lit_ids.get(lit) == Some(&v)),
            DataRange::And(items) => items.iter().all(|r| r.contains(v, lit_ids)),
            DataRange::Or(items) => items.iter().any(|r| r.contains(v, lit_ids)),
            DataRange::Not(inner) => !inner.contains(v, lit_ids),
        }
    }
}

impl DataExpr {
    fn collect_props_and_dts(&self, props: &mut BTreeSet<String>, dts: &mut BTreeSet<String>) {
        match self {
            DataExpr::And(items) | DataExpr::Or(items) => {
                for item in items {
                    item.collect_props_and_dts(props, dts);
                }
            }
            DataExpr::Not(inner) => inner.collect_props_and_dts(props, dts),
            DataExpr::Some(p, r)
            | DataExpr::All(p, r)
            | DataExpr::Min(_, p, r)
            | DataExpr::Max(_, p, r)
            | DataExpr::Exact(_, p, r) => {
                props.insert(p.clone());
                r.collect_unknown_dts(dts);
            }
        }
    }

    fn collect_lits(&self, out: &mut BTreeSet<(String, String)>) {
        match self {
            DataExpr::And(items) | DataExpr::Or(items) => {
                for item in items {
                    item.collect_lits(out);
                }
            }
            DataExpr::Not(inner) => inner.collect_lits(out),
            DataExpr::Some(_, r)
            | DataExpr::All(_, r)
            | DataExpr::Min(_, _, r)
            | DataExpr::Max(_, _, r)
            | DataExpr::Exact(_, _, r) => r.collect_lits(out),
        }
    }

    fn max_card(&self) -> u64 {
        match self {
            DataExpr::And(items) | DataExpr::Or(items) => {
                items.iter().map(DataExpr::max_card).max().unwrap_or(0)
            }
            DataExpr::Not(inner) => inner.max_card(),
            DataExpr::Some(_, _) | DataExpr::All(_, _) => 1,
            DataExpr::Min(n, _, _) | DataExpr::Max(n, _, _) | DataExpr::Exact(n, _, _) => *n,
        }
    }

    fn eval(
        &self,
        assign: &BTreeMap<String, BTreeSet<usize>>,
        lit_ids: &BTreeMap<(String, String), usize>,
    ) -> bool {
        match self {
            DataExpr::And(items) => items.iter().all(|e| e.eval(assign, lit_ids)),
            DataExpr::Or(items) => items.iter().any(|e| e.eval(assign, lit_ids)),
            DataExpr::Not(inner) => !inner.eval(assign, lit_ids),
            DataExpr::Some(p, r) => assign
                .get(p)
                .is_some_and(|vs| vs.iter().any(|&v| r.contains(v, lit_ids))),
            DataExpr::All(p, r) => assign
                .get(p)
                .is_none_or(|vs| vs.iter().all(|&v| r.contains(v, lit_ids))),
            DataExpr::Min(n, p, r) => {
                let c = assign
                    .get(p)
                    .map_or(0usize, |vs| vs.iter().filter(|&&v| r.contains(v, lit_ids)).count());
                (c as u64) >= *n
            }
            DataExpr::Max(n, p, r) => {
                let c = assign
                    .get(p)
                    .map_or(0usize, |vs| vs.iter().filter(|&&v| r.contains(v, lit_ids)).count());
                (c as u64) <= *n
            }
            DataExpr::Exact(n, p, r) => {
                let c = assign
                    .get(p)
                    .map_or(0usize, |vs| vs.iter().filter(|&&v| r.contains(v, lit_ids)).count());
                (c as u64) == *n
            }
        }
    }
}

/// Model-theoretically exact NNF conversion (holds in EVERY OWL 2 model `J`,
/// regardless of how unknown datatypes or literals are interpreted).
fn to_nnf(expr: &DataExpr, positive: bool) -> Nnf {
    match (expr, positive) {
        (DataExpr::Not(inner), pos) => to_nnf(inner, !pos),
        (DataExpr::And(items), true) | (DataExpr::Or(items), false) => {
            Nnf::And(items.iter().map(|e| to_nnf(e, positive)).collect())
        }
        (DataExpr::Or(items), true) | (DataExpr::And(items), false) => {
            Nnf::Or(items.iter().map(|e| to_nnf(e, positive)).collect())
        }
        (DataExpr::Some(p, r), true) => Nnf::Some(p.clone(), r.clone()),
        (DataExpr::Some(p, r), false) => Nnf::All(p.clone(), DataRange::Not(Box::new(r.clone()))),
        (DataExpr::All(p, r), true) => Nnf::All(p.clone(), r.clone()),
        (DataExpr::All(p, r), false) => Nnf::Some(p.clone(), DataRange::Not(Box::new(r.clone()))),
        (DataExpr::Min(0, _, _), true) => Nnf::Top,
        (DataExpr::Min(0, _, _), false) => Nnf::Bottom,
        (DataExpr::Min(n, p, r), true) => Nnf::Min(*n, p.clone(), r.clone()),
        (DataExpr::Min(n, p, r), false) => Nnf::Max(*n - 1, p.clone(), r.clone()),
        (DataExpr::Max(n, p, r), true) => Nnf::Max(*n, p.clone(), r.clone()),
        (DataExpr::Max(n, p, r), false) => {
            match n.checked_add(1) {
                Some(m) => Nnf::Min(m, p.clone(), r.clone()),
                None => Nnf::Bottom,
            }
        }
        (DataExpr::Exact(0, p, r), true) => Nnf::Max(0, p.clone(), r.clone()),
        (DataExpr::Exact(0, p, r), false) => Nnf::Min(1, p.clone(), r.clone()),
        (DataExpr::Exact(n, p, r), true) => Nnf::And(vec![
            Nnf::Min(*n, p.clone(), r.clone()),
            Nnf::Max(*n, p.clone(), r.clone()),
        ]),
        (DataExpr::Exact(n, p, r), false) => {
            let mut branches = vec![Nnf::Max(*n - 1, p.clone(), r.clone())];
            if let Some(m) = n.checked_add(1) {
                branches.push(Nnf::Min(m, p.clone(), r.clone()));
            }
            Nnf::Or(branches)
        }
    }
}

/// Sound under-approximation of the named domain classes forced on `x`
/// whenever `x ∈ nnf^J` holds in ANY model `J ⊨ O`. Returns `None` iff `nnf`
/// is syntactically `Bottom`.
fn req_domains(
    nnf: &Nnf,
    dom_of_prop: &BTreeMap<String, BTreeSet<String>>,
) -> Option<BTreeSet<String>> {
    match nnf {
        Nnf::Bottom => None,
        Nnf::Top | Nnf::All(_, _) | Nnf::Max(_, _, _) => Some(BTreeSet::new()),
        Nnf::Some(p, _) => Some(dom_of_prop.get(p).cloned().unwrap_or_default()),
        Nnf::Min(n, p, _) => {
            if *n >= 1 {
                Some(dom_of_prop.get(p).cloned().unwrap_or_default())
            } else {
                Some(BTreeSet::new())
            }
        }
        Nnf::And(items) => {
            let mut out = BTreeSet::new();
            for item in items {
                let d = req_domains(item, dom_of_prop)?;
                out.extend(d);
            }
            Some(out)
        }
        Nnf::Or(items) => {
            let mut acc: Option<BTreeSet<String>> = None;
            for item in items {
                let Some(d) = req_domains(item, dom_of_prop) else {
                    continue;
                };
                acc = Some(match acc {
                    None => d,
                    Some(cur) => cur.intersection(&d).cloned().collect(),
                });
            }
            acc
        }
    }
}

/// Expand `nnf` into at most `MAX_DNF_BRANCHES` conjunctions of atomic NNF
/// literals. Returns `None` if `nnf` exceeds the branch limit.
fn to_dnf_branches(nnf: &Nnf) -> Option<Vec<Vec<&Nnf>>> {
    match nnf {
        Nnf::Bottom => Some(Vec::new()),
        Nnf::Top => Some(vec![Vec::new()]),
        Nnf::Some(_, _) | Nnf::All(_, _) | Nnf::Min(_, _, _) | Nnf::Max(_, _, _) => {
            Some(vec![vec![nnf]])
        }
        Nnf::Or(items) => {
            let mut out = Vec::new();
            for item in items {
                let sub = to_dnf_branches(item)?;
                if out.len() + sub.len() > MAX_DNF_BRANCHES {
                    return None;
                }
                out.extend(sub);
            }
            Some(out)
        }
        Nnf::And(items) => {
            let mut acc: Vec<Vec<&Nnf>> = vec![Vec::new()];
            for item in items {
                let sub = to_dnf_branches(item)?;
                if sub.is_empty() {
                    return Some(Vec::new());
                }
                if acc.len().saturating_mul(sub.len()) > MAX_DNF_BRANCHES {
                    return None;
                }
                let mut next = Vec::with_capacity(acc.len() * sub.len());
                for a in &acc {
                    for b in &sub {
                        let mut merged = a.clone();
                        merged.extend_from_slice(b);
                        next.push(merged);
                    }
                }
                acc = next;
            }
            Some(acc)
        }
    }
}

/// Synthesize and independently verify a finite pointwise witness assignment
/// `S_1 = (V_p)_{p ∈ comp}` satisfying `target`, RBox closure, and domain
/// safety (`!V_p.is_empty() ⇒ Dom(p) ⊆ d_req`). Returns `Some(used_values)`
/// giving the exact count of distinct witness values occurring in `⋃ V_p`.
fn verify_witness(
    target: &DataExpr,
    target_nnf: &Nnf,
    comp: &BTreeSet<String>,
    above: &BTreeMap<String, Vec<String>>,
    dom_of_prop: &BTreeMap<String, BTreeSet<String>>,
    d_req: &BTreeSet<String>,
) -> Option<usize> {
    if target.max_card() > MAX_WITNESS_CARD {
        return None;
    }
    let branches = to_dnf_branches(target_nnf)?;
    let mut lits = BTreeSet::new();
    target.collect_lits(&mut lits);
    let lit_ids: BTreeMap<(String, String), usize> = lits
        .into_iter()
        .enumerate()
        .map(|(i, lit)| (lit, i))
        .collect();
    let fresh_count = (target.max_card() as usize).saturating_add(2).min(66);
    let universe = lit_ids.len() + fresh_count;

    // Precompute upward closure within `comp` for every `p ∈ comp`.
    let mut upward: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for p in comp {
        let mut seen: BTreeSet<&str> = BTreeSet::from([p.as_str()]);
        let mut stack: Vec<&str> = vec![p.as_str()];
        while let Some(cur) = stack.pop() {
            for sup in above.get(cur).into_iter().flatten() {
                if comp.contains(sup) && seen.insert(sup.as_str()) {
                    stack.push(sup.as_str());
                }
            }
        }
        upward.insert(p.as_str(), seen.into_iter().collect());
    }

    let domain_safe: BTreeMap<&str, bool> = comp
        .iter()
        .map(|p| {
            let safe = dom_of_prop
                .get(p)
                .is_none_or(|dom| dom.is_subset(d_req));
            (p.as_str(), safe)
        })
        .collect();

    for branch in branches {
        let mut allowed: BTreeMap<&str, Vec<bool>> = comp
            .iter()
            .map(|p| {
                let init = domain_safe[p.as_str()];
                (p.as_str(), vec![init; universe])
            })
            .collect();

        // Apply universal and max-0 upper-bound filters.
        let mut upper_bounds: Vec<(&str, u64, &DataRange)> = Vec::new();
        let mut lower_bounds: Vec<(&str, u64, &DataRange)> = Vec::new();
        for lit in &branch {
            match lit {
                Nnf::All(p, r) => {
                    if let Some(mask) = allowed.get_mut(p.as_str()) {
                        for (v, ok) in mask.iter_mut().enumerate() {
                            if *ok && !r.contains(v, &lit_ids) {
                                *ok = false;
                            }
                        }
                    }
                }
                Nnf::Max(0, p, r) => {
                    if let Some(mask) = allowed.get_mut(p.as_str()) {
                        for (v, ok) in mask.iter_mut().enumerate() {
                            if *ok && r.contains(v, &lit_ids) {
                                *ok = false;
                            }
                        }
                    }
                }
                Nnf::Max(n, p, r) => {
                    upper_bounds.push((p.as_str(), *n, r));
                }
                Nnf::Some(p, r) => {
                    lower_bounds.push((p.as_str(), 1, r));
                }
                Nnf::Min(n, p, r) if *n >= 1 => {
                    lower_bounds.push((p.as_str(), *n, r));
                }
                _ => {}
            }
        }

        // Downward-close `allowed` along RBox inclusions (`V_sub ⊆ V_sup`).
        loop {
            let mut changed = false;
            for p in comp {
                for &sup in &upward[p.as_str()] {
                    if sup == p.as_str() {
                        continue;
                    }
                    let sup_mask = allowed[sup].clone();
                    let sub_mask = allowed.get_mut(p.as_str()).unwrap();
                    for (sub_ok, sup_ok) in sub_mask.iter_mut().zip(sup_mask) {
                        if *sub_ok && !sup_ok {
                            *sub_ok = false;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Satisfy tighter lower bounds first (smaller candidate pool first).
        lower_bounds.sort_by_key(|(p, _, r)| {
            allowed
                .get(p)
                .map_or(0usize, |mask| {
                    mask.iter()
                        .enumerate()
                        .filter(|&(v, &ok)| ok && r.contains(v, &lit_ids))
                        .count()
                })
        });

        let mut assign: BTreeMap<String, BTreeSet<usize>> = comp
            .iter()
            .map(|p| (p.clone(), BTreeSet::new()))
            .collect();
        let mut possible = true;
        for (p, need, r) in lower_bounds {
            let cur_count = assign
                .get(p)
                .map_or(0usize, |vs| vs.iter().filter(|&&v| r.contains(v, &lit_ids)).count());
            if (cur_count as u64) >= need {
                continue;
            }
            let mut remaining = (need as usize) - cur_count;
            let mut candidates: Vec<usize> = (0..universe)
                .filter(|&v| {
                    allowed.get(p).is_some_and(|m| m[v])
                        && r.contains(v, &lit_ids)
                        && !assign[p].contains(&v)
                })
                .collect();
            // Prefer values that trigger fewer active `Max(n, q, R')` upper bounds.
            let ups = &upward[p];
            candidates.sort_by_key(|&v| {
                upper_bounds
                    .iter()
                    .filter(|&&(q, _, ur)| ups.contains(&q) && ur.contains(v, &lit_ids))
                    .count()
            });
            for v in candidates {
                if remaining == 0 {
                    break;
                }
                for &q in ups {
                    assign.get_mut(q).unwrap().insert(v);
                }
                remaining -= 1;
            }
            if remaining > 0 {
                possible = false;
                break;
            }
        }
        if !possible {
            continue;
        }

        // Independent end-to-end verification of all 3 invariants on `assign`:
        // (1) RBox closure, (2) domain safety, (3) original `target` holds.
        let rbox_ok = comp.iter().all(|p| {
            let vp = &assign[p];
            upward[p.as_str()].iter().all(|&q| vp.is_subset(&assign[q]))
        });
        let dom_ok = comp
            .iter()
            .all(|p| assign[p].is_empty() || domain_safe[p.as_str()]);
        if rbox_ok && dom_ok && target.eval(&assign, &lit_ids) {
            let distinct_vals: BTreeSet<usize> = assign.values().flatten().copied().collect();
            return Some(distinct_vals.len().max(1));
        }
    }
    None
}

/// Serialize a pure built-in OWL 2 data range (containing only built-in OWL 2
/// datatypes and literals, no unknown or defined datatypes) into canonical
/// resolved functional syntax for `datatypes::exact_builtin_ranges_intersection_size`.
fn serialize_builtin_owl2_range(node: &Node<'_>, names: &Names) -> Option<String> {
    fn is_builtin_literal(canon_lit: &str) -> bool {
        let Some(close) = canon_lit.rfind('"') else {
            return false;
        };
        let suffix = &canon_lit[close + 1..];
        if suffix.is_empty() || suffix.starts_with('@') {
            return true;
        }
        let Some(dt_tok) = suffix.strip_prefix("^^") else {
            return false;
        };
        // `glue_literal_resolved` wraps non-builtin datatypes in `<...>` and
        // maps every standard OWL 2 built-in datatype to its canonical CURIE.
        !dt_tok.starts_with('<')
            && !matches!(
                dt_tok,
                "rdfs:Literal"
                    | "xsd:date"
                    | "xsd:time"
                    | "xsd:gYear"
                    | "xsd:gMonth"
                    | "xsd:gDay"
                    | "xsd:gYearMonth"
                    | "xsd:gMonthDay"
                    | "xsd:duration"
            )
    }
    match node {
        Node::Atom(tok) => {
            if tok.starts_with('"') || tok.starts_with("^^") || tok.starts_with('@') {
                return None;
            }
            let iri = names.full(tok)?;
            if !owl2_datatype(&iri) {
                return None;
            }
            Some(format!("<{iri}>"))
        }
        Node::List(kind, raw) => {
            let args = strip_annotations(raw);
            match *kind {
                "DatatypeRestriction" if args.len() >= 3 => {
                    let base_tok = args[0].as_atom()?;
                    let base_iri = names.full(base_tok)?;
                    if !owl2_datatype(&base_iri) {
                        return None;
                    }
                    let mut parts = vec![format!("<{base_iri}>")];
                    let mut i = 1usize;
                    while i < args.len() {
                        let facet_tok = args[i].as_atom()?;
                        let facet_iri = names.full(facet_tok)?;
                        let (canon_lit, used) =
                            glue_literal_resolved(&args, i + 1, &names.prefixes)?;
                        if !is_builtin_literal(&canon_lit) {
                            return None;
                        }
                        parts.push(format!("<{facet_iri}>"));
                        parts.push(canon_lit);
                        i += 1 + used;
                    }
                    Some(format!("DatatypeRestriction({})", parts.join(" ")))
                }
                "DataIntersectionOf" | "DataUnionOf" if args.len() >= 2 => {
                    let parts: Option<Vec<String>> = args
                        .iter()
                        .map(|a| serialize_builtin_owl2_range(a, names))
                        .collect();
                    Some(format!("{kind}({})", parts?.join(" ")))
                }
                "DataComplementOf" if args.len() == 1 => {
                    let inner = serialize_builtin_owl2_range(args[0], names)?;
                    Some(format!("DataComplementOf({inner})"))
                }
                "DataOneOf" if !args.is_empty() => {
                    let mut parts = Vec::new();
                    let mut i = 0usize;
                    while i < args.len() {
                        let (canon_lit, used) = glue_literal_resolved(&args, i, &names.prefixes)?;
                        if !is_builtin_literal(&canon_lit) {
                            return None;
                        }
                        parts.push(canon_lit);
                        i += used;
                    }
                    Some(format!("DataOneOf({})", parts.join(" ")))
                }
                _ => None,
            }
        }
    }
}

fn parse_unknown_literal(raw_lit: &str, names: &Names) -> Option<(String, String)> {
    let pos = raw_lit.rfind("\"^^")?;
    let lex = &raw_lit[..=pos];
    let dt_tok = &raw_lit[pos + 3..];
    let dt_iri = names.full(dt_tok)?;
    if owl2_datatype(&dt_iri) {
        return None;
    }
    Some((lex.to_string(), dt_iri))
}

fn parse_data_range(node: &Node<'_>, names: &Names) -> Option<DataRange> {
    match node {
        Node::Atom(tok) => {
            if tok.starts_with('"') || tok.starts_with("^^") || tok.starts_with('@') {
                return None;
            }
            let iri = names.full(tok)?;
            if iri == RDFS_LITERAL {
                Some(DataRange::Top)
            } else if !owl2_datatype(&iri) {
                Some(DataRange::UnknownDt(iri))
            } else {
                None
            }
        }
        Node::List(kind, raw) => {
            let args = strip_annotations(raw);
            match *kind {
                "DataOneOf" => {
                    if args.is_empty() {
                        return None;
                    }
                    let mut lits = Vec::new();
                    let mut i = 0usize;
                    while i < args.len() {
                        let (raw_lit, used) = glue_literal(&args, i)?;
                        lits.push(parse_unknown_literal(&raw_lit, names)?);
                        i += used;
                    }
                    Some(DataRange::OneOf(lits))
                }
                "DataIntersectionOf" => {
                    if args.is_empty() {
                        return None;
                    }
                    let items: Option<Vec<DataRange>> =
                        args.iter().map(|a| parse_data_range(a, names)).collect();
                    Some(DataRange::And(items?))
                }
                "DataUnionOf" => {
                    if args.is_empty() {
                        return None;
                    }
                    let items: Option<Vec<DataRange>> =
                        args.iter().map(|a| parse_data_range(a, names)).collect();
                    Some(DataRange::Or(items?))
                }
                "DataComplementOf" if args.len() == 1 => {
                    Some(DataRange::Not(Box::new(parse_data_range(args[0], names)?)))
                }
                _ => None,
            }
        }
    }
}

fn parse_data_prop(node: &Node<'_>, names: &Names) -> Option<String> {
    let tok = node.as_atom()?;
    if tok.starts_with('"') || tok.starts_with("^^") || tok.starts_with('@') {
        return None;
    }
    let iri = names.full(tok)?;
    if iri == TOP_DP || iri == BOTTOM_DP {
        return None;
    }
    Some(iri)
}

fn parse_pure_data_expr(node: &Node<'_>, names: &Names) -> Option<DataExpr> {
    let Node::List(kind, raw) = node else {
        return None;
    };
    let args = strip_annotations(raw);
    match *kind {
        "ObjectIntersectionOf" => {
            if args.is_empty() {
                return None;
            }
            let items: Option<Vec<DataExpr>> =
                args.iter().map(|a| parse_pure_data_expr(a, names)).collect();
            Some(DataExpr::And(items?))
        }
        "ObjectUnionOf" => {
            if args.is_empty() {
                return None;
            }
            let items: Option<Vec<DataExpr>> =
                args.iter().map(|a| parse_pure_data_expr(a, names)).collect();
            Some(DataExpr::Or(items?))
        }
        "ObjectComplementOf" if args.len() == 1 => {
            Some(DataExpr::Not(Box::new(parse_pure_data_expr(args[0], names)?)))
        }
        "DataSomeValuesFrom" if args.len() == 2 => {
            let p = parse_data_prop(args[0], names)?;
            let r = parse_data_range(args[1], names)?;
            Some(DataExpr::Some(p, r))
        }
        "DataAllValuesFrom" if args.len() == 2 => {
            let p = parse_data_prop(args[0], names)?;
            let r = parse_data_range(args[1], names)?;
            Some(DataExpr::All(p, r))
        }
        "DataHasValue" if args.len() >= 2 => {
            let p = parse_data_prop(args[0], names)?;
            let (raw_lit, used) = glue_literal(&args, 1)?;
            if args.len() != 1 + used {
                return None;
            }
            let lit = parse_unknown_literal(&raw_lit, names)?;
            Some(DataExpr::Some(p, DataRange::OneOf(vec![lit])))
        }
        "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality"
            if args.len() == 2 || args.len() == 3 =>
        {
            let n = args[0].as_atom()?.parse::<u64>().ok()?;
            let p = parse_data_prop(args[1], names)?;
            let r = match args.get(2) {
                Some(rn) => parse_data_range(rn, names)?,
                None => DataRange::Top,
            };
            Some(match *kind {
                "DataMinCardinality" => DataExpr::Min(n, p, r),
                "DataMaxCardinality" => DataExpr::Max(n, p, r),
                _ => DataExpr::Exact(n, p, r),
            })
        }
        _ => None,
    }
}

fn collect_atom_tokens<'a>(node: &Node<'a>, out: &mut FxHashSet<&'a str>) {
    match node {
        Node::Atom(tok) => {
            out.insert(tok);
        }
        Node::List("Annotation", _) => {}
        Node::List(_, args) => {
            for arg in args {
                collect_atom_tokens(arg, out);
            }
        }
    }
}

fn kill_token_iri(tok: &str, names: &Names, killed: &mut FxHashSet<String>) {
    if let Some(iri) = names.full(tok) {
        killed.insert(iri);
    }
    if let Some(dt) = tok.strip_prefix("^^") {
        if let Some(iri) = names.full(dt) {
            killed.insert(iri);
        }
    } else if let Some(pos) = tok.rfind("\"^^") {
        if let Some(iri) = names.full(&tok[pos + 3..]) {
            killed.insert(iri);
        }
    }
}

struct Candidate {
    start: usize,
    end: usize,
    expr: DataExpr,
    props: BTreeSet<String>,
    unknown_dts: BTreeSet<String>,
}

struct ScanCtx<'t> {
    text: &'t str,
    base: usize,
    names: &'t Names,
    candidates: Vec<Candidate>,
    killed_tokens: FxHashSet<&'t str>,
    bail: bool,
}

impl<'t> ScanCtx<'t> {
    fn walk_class_expr(&mut self, node: &Node<'t>) {
        if self.bail {
            return;
        }
        if let Some(expr) = parse_pure_data_expr(node, self.names) {
            let mut props = BTreeSet::new();
            let mut unknown_dts = BTreeSet::new();
            expr.collect_props_and_dts(&mut props, &mut unknown_dts);
            if !props.is_empty() && !unknown_dts.is_empty() {
                if let Node::List(kind, _) = node {
                    let start = kind.as_ptr() as usize - self.base;
                    if let Some(end) = axiom_end(self.text, start) {
                        self.candidates.push(Candidate {
                            start,
                            end,
                            expr,
                            props,
                            unknown_dts,
                        });
                        return;
                    }
                    self.bail = true;
                    return;
                }
            }
            // Pure data expression with no unknown datatype: keep its tokens killed.
            collect_atom_tokens(node, &mut self.killed_tokens);
            return;
        }
        match node {
            Node::Atom(tok) => {
                self.killed_tokens.insert(tok);
            }
            Node::List("Annotation", _) => {}
            Node::List(kind, raw) => {
                let args = strip_annotations(raw);
                match *kind {
                    "ObjectIntersectionOf" | "ObjectUnionOf" => {
                        for arg in args {
                            self.walk_class_expr(arg);
                        }
                    }
                    "ObjectComplementOf" if args.len() == 1 => {
                        self.walk_class_expr(args[0]);
                    }
                    "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" if args.len() == 2 => {
                        collect_atom_tokens(args[0], &mut self.killed_tokens);
                        self.walk_class_expr(args[1]);
                    }
                    "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
                        if args.len() == 2 || args.len() == 3 =>
                    {
                        collect_atom_tokens(args[0], &mut self.killed_tokens);
                        collect_atom_tokens(args[1], &mut self.killed_tokens);
                        if let Some(filler) = args.get(2) {
                            self.walk_class_expr(filler);
                        }
                    }
                    _ => {
                        collect_atom_tokens(node, &mut self.killed_tokens);
                    }
                }
            }
        }
    }
}

fn has_candidate_keyword(text: &str) -> bool {
    let mut pos = 0;
    while let Some(offset) = text[pos..].find("Data") {
        let start = pos + offset;
        let rest = &text[start..];
        if rest.starts_with("DataSomeValuesFrom")
            || rest.starts_with("DataAllValuesFrom")
            || rest.starts_with("DataMinCardinality")
            || rest.starts_with("DataMaxCardinality")
            || rest.starts_with("DataExactCardinality")
            || rest.starts_with("DataHasValue")
        {
            return true;
        }
        pos = start + 4;
    }
    false
}

/// Abstract maximal private unknown-datatype Boolean subexpressions into fresh
/// classes (plus necessary domain guards), returning `(rewritten_source,
/// fresh_class_iris)` or `None` when nothing can be abstracted.
pub fn encode_tracked(text: &str) -> Option<(String, BTreeSet<String>)> {
    if std::env::var_os("KM_NO_IDLE_DATA_PROPERTIES").is_some()
        || std::env::var_os("KM_NO_FREE_DATATYPE_REWRITE").is_some()
        || !super::conformance::unknown_datatypes_free()
    {
        return None;
    }
    if !has_candidate_keyword(text) {
        return None;
    }

    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;

    struct RBoxSub {
        start: usize,
        end: usize,
        sub: String,
        sup: String,
    }
    struct RBoxEquiv {
        start: usize,
        end: usize,
        members: Vec<String>,
    }
    struct DomainAx {
        start: usize,
        end: usize,
        prop: String,
        class_iri: String,
    }
    struct RangeAx {
        start: usize,
        end: usize,
        prop: String,
        unknown_dt: Option<String>,
        builtin_range: Option<String>,
    }

    let mut scan = ScanCtx {
        text,
        base,
        names: &names,
        candidates: Vec::new(),
        killed_tokens: FxHashSet::default(),
        bail: false,
    };
    let mut rbox_subs: Vec<RBoxSub> = Vec::new();
    let mut rbox_equivs: Vec<RBoxEquiv> = Vec::new();
    let mut domain_axioms: Vec<DomainAx> = Vec::new();
    let mut range_axioms: Vec<RangeAx> = Vec::new();
    let mut declared_classes: FxHashSet<String> = FxHashSet::default();

    let end_of_ontology = loop {
        match parser.peek() {
            None => return None,
            Some(")") => {
                let token = parser.peek()?;
                break token.as_ptr() as usize - base;
            }
            Some(
                "AnnotationAssertion"
                | "SubAnnotationPropertyOf"
                | "AnnotationPropertyDomain"
                | "AnnotationPropertyRange"
                | "Annotation",
            ) => {
                parser.skip_node().ok()?;
                continue;
            }
            Some(_) => {
                let Ok(node) = parser.parse() else { return None };
                let Node::List(kind, raw) = &node else { continue };
                let args = strip_annotations(raw);
                let start = kind.as_ptr() as usize - base;
                match *kind {
                    "Import" => return None,
                    "AnnotationAssertion"
                    | "SubAnnotationPropertyOf"
                    | "AnnotationPropertyDomain"
                    | "AnnotationPropertyRange"
                    | "Annotation" => continue,
                    "Declaration" => {
                        if let Some(Node::List("Class", inner)) = args.first() {
                            if let Some(iri) = inner
                                .first()
                                .and_then(Node::as_atom)
                                .and_then(|t| names.full(t))
                            {
                                declared_classes.insert(iri);
                            }
                        }
                        continue;
                    }
                    "SubClassOf" if args.len() == 2 => {
                        scan.walk_class_expr(args[0]);
                        scan.walk_class_expr(args[1]);
                    }
                    "EquivalentClasses" | "DisjointClasses" if args.len() >= 2 => {
                        for arg in args {
                            scan.walk_class_expr(arg);
                        }
                    }
                    "DisjointUnion" if args.len() >= 3 => {
                        collect_atom_tokens(args[0], &mut scan.killed_tokens);
                        for arg in &args[1..] {
                            scan.walk_class_expr(arg);
                        }
                    }
                    "ClassAssertion" if args.len() == 2 => {
                        scan.walk_class_expr(args[0]);
                        collect_atom_tokens(args[1], &mut scan.killed_tokens);
                    }
                    "ObjectPropertyDomain" | "ObjectPropertyRange" if args.len() == 2 => {
                        collect_atom_tokens(args[0], &mut scan.killed_tokens);
                        scan.walk_class_expr(args[1]);
                    }
                    "SubDataPropertyOf" if args.len() == 2 => {
                        let sub = args[0].as_atom().and_then(|t| names.full(t));
                        let sup = args[1].as_atom().and_then(|t| names.full(t));
                        match (sub, sup) {
                            (Some(sub), Some(sup))
                                if sub != TOP_DP && sub != BOTTOM_DP && sup != BOTTOM_DP =>
                            {
                                let end = axiom_end(text, start)?;
                                rbox_subs.push(RBoxSub { start, end, sub, sup });
                            }
                            _ => collect_atom_tokens(&node, &mut scan.killed_tokens),
                        }
                    }
                    "EquivalentDataProperties" if args.len() >= 2 => {
                        let members: Option<Vec<String>> = args
                            .iter()
                            .map(|a| {
                                a.as_atom()
                                    .and_then(|t| names.full(t))
                                    .filter(|iri| iri != TOP_DP && iri != BOTTOM_DP)
                            })
                            .collect();
                        if let Some(members) = members {
                            let end = axiom_end(text, start)?;
                            rbox_equivs.push(RBoxEquiv { start, end, members });
                        } else {
                            collect_atom_tokens(&node, &mut scan.killed_tokens);
                        }
                    }
                    "DataPropertyDomain" if args.len() == 2 => {
                        let prop = args[0]
                            .as_atom()
                            .and_then(|t| names.full(t))
                            .filter(|iri| iri != TOP_DP && iri != BOTTOM_DP);
                        let cls = args[1].as_atom().and_then(|t| {
                            if t.starts_with('"') || t.starts_with("^^") || t.starts_with('@') {
                                return None;
                            }
                            names.full(t)
                        });
                        if let (Some(prop), Some(class_iri)) = (prop, cls) {
                            let end = axiom_end(text, start)?;
                            // Prevent punning between domain classes and private data props/dts.
                            if let Some(tok) = args[1].as_atom() {
                                scan.killed_tokens.insert(tok);
                            }
                            domain_axioms.push(DomainAx {
                                start,
                                end,
                                prop,
                                class_iri,
                            });
                        } else {
                            collect_atom_tokens(&node, &mut scan.killed_tokens);
                        }
                    }
                    "DataPropertyRange" if args.len() == 2 => {
                        let prop = args[0]
                            .as_atom()
                            .and_then(|t| names.full(t))
                            .filter(|iri| iri != TOP_DP && iri != BOTTOM_DP);
                        let dt = args[1].as_atom().and_then(|t| {
                            if t.starts_with('"') || t.starts_with("^^") || t.starts_with('@') {
                                return None;
                            }
                            names.full(t)
                        });
                        match (prop, dt) {
                            (Some(prop), Some(dt_iri)) if dt_iri == RDFS_LITERAL => {
                                let end = axiom_end(text, start)?;
                                range_axioms.push(RangeAx {
                                    start,
                                    end,
                                    prop,
                                    unknown_dt: None,
                                    builtin_range: None,
                                });
                            }
                            (Some(prop), Some(dt_iri)) if !owl2_datatype(&dt_iri) => {
                                let end = axiom_end(text, start)?;
                                range_axioms.push(RangeAx {
                                    start,
                                    end,
                                    prop,
                                    unknown_dt: Some(dt_iri),
                                    builtin_range: None,
                                });
                            }
                            (Some(prop), _) => {
                                if let Some(resolved) =
                                    serialize_builtin_owl2_range(args[1], &names)
                                {
                                    let end = axiom_end(text, start)?;
                                    range_axioms.push(RangeAx {
                                        start,
                                        end,
                                        prop,
                                        unknown_dt: None,
                                        builtin_range: Some(resolved),
                                    });
                                } else {
                                    collect_atom_tokens(&node, &mut scan.killed_tokens);
                                }
                            }
                            _ => collect_atom_tokens(&node, &mut scan.killed_tokens),
                        }
                    }
                    _ => {
                        // Every other logical axiom (including FunctionalDataProperty,
                        // DisjointDataProperties, DatatypeDefinition, assertions,
                        // HasKey, DLSafeRule, unknown axioms) kills all its tokens.
                        collect_atom_tokens(&node, &mut scan.killed_tokens);
                    }
                }
                if scan.bail {
                    return None;
                }
            }
        }
    };

    if scan.candidates.is_empty() {
        return None;
    }

    let mut killed: FxHashSet<String> = FxHashSet::default();
    killed.insert(TOP_DP.to_string());
    killed.insert(BOTTOM_DP.to_string());
    for tok in scan.killed_tokens {
        kill_token_iri(tok, &names, &mut killed);
    }

    // Build undirected RBox adjacency (ignoring tautological `sup == TOP_DP`)
    // and directed upward adjacency `above`.
    let mut undirected: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut above: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for s in &rbox_subs {
        if s.sup != TOP_DP {
            undirected.entry(s.sub.clone()).or_default().push(s.sup.clone());
            undirected.entry(s.sup.clone()).or_default().push(s.sub.clone());
            above.entry(s.sub.clone()).or_default().push(s.sup.clone());
        }
    }
    for e in &rbox_equivs {
        for pair in e.members.windows(2) {
            undirected
                .entry(pair[0].clone())
                .or_default()
                .push(pair[1].clone());
            undirected
                .entry(pair[1].clone())
                .or_default()
                .push(pair[0].clone());
            above
                .entry(pair[0].clone())
                .or_default()
                .push(pair[1].clone());
            above
                .entry(pair[1].clone())
                .or_default()
                .push(pair[0].clone());
        }
    }

    // Index unknown datatypes and built-in OWL 2 ranges mentioned in `DataPropertyRange`.
    let mut range_dts_by_prop: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut builtin_ranges_by_prop: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for r in &range_axioms {
        if let Some(dt) = &r.unknown_dt {
            range_dts_by_prop
                .entry(r.prop.as_str())
                .or_default()
                .push(dt.as_str());
        }
        if let Some(br) = &r.builtin_range {
            builtin_ranges_by_prop
                .entry(r.prop.as_str())
                .or_default()
                .push(br.as_str());
        }
    }

    // For each candidate, compute its undirected RBox connected component `P_i`
    // and full unknown-datatype set (including range datatypes on `P_i`).
    let n_cand = scan.candidates.len();
    let mut comps: Vec<BTreeSet<String>> = Vec::with_capacity(n_cand);
    let mut all_dts: Vec<BTreeSet<String>> = Vec::with_capacity(n_cand);
    for c in &scan.candidates {
        let mut comp: BTreeSet<String> = c.props.clone();
        let mut stack: Vec<String> = c.props.iter().cloned().collect();
        while let Some(cur) = stack.pop() {
            for nbr in undirected.get(&cur).into_iter().flatten() {
                if comp.insert(nbr.clone()) {
                    stack.push(nbr.clone());
                }
            }
        }
        let mut dts = c.unknown_dts.clone();
        for p in &comp {
            for &dt in range_dts_by_prop.get(p.as_str()).into_iter().flatten() {
                dts.insert(dt.to_string());
            }
        }
        comps.push(comp);
        all_dts.push(dts);
    }

    // Components must be pairwise disjoint across candidates, and no property
    // may also appear as a datatype in any component.
    let mut alive: Vec<bool> = vec![true; n_cand];
    let mut prop_owner: BTreeMap<&str, usize> = BTreeMap::new();
    let mut all_comp_props: FxHashSet<&str> = FxHashSet::default();
    let mut all_cand_dts: FxHashSet<&str> = FxHashSet::default();
    for i in 0..n_cand {
        for p in &comps[i] {
            all_comp_props.insert(p.as_str());
            if let Some(&prev) = prop_owner.get(p.as_str()) {
                alive[prev] = false;
                alive[i] = false;
            } else {
                prop_owner.insert(p.as_str(), i);
            }
        }
        for dt in &all_dts[i] {
            all_cand_dts.insert(dt.as_str());
        }
    }
    for i in 0..n_cand {
        if comps[i]
            .iter()
            .any(|p| all_cand_dts.contains(p.as_str()))
            || all_dts[i]
                .iter()
                .any(|dt| all_comp_props.contains(dt.as_str()))
        {
            alive[i] = false;
        }
    }

    // Any property in `DataPropertyRange` / `DataPropertyDomain` / RBox NOT
    // belonging to any candidate keeps its range unknown datatypes live.
    for r in &range_axioms {
        if let Some(dt) = &r.unknown_dt {
            if !all_comp_props.contains(r.prop.as_str()) {
                killed.insert(dt.clone());
            }
        }
    }

    let propagate_kills = |alive: &mut [bool], killed: &mut FxHashSet<String>| loop {
        let before_killed = killed.len();
        let mut changed = false;
        for i in 0..n_cand {
            if alive[i]
                && (comps[i].iter().any(|p| killed.contains(p))
                    || all_dts[i].iter().any(|dt| killed.contains(dt)))
            {
                alive[i] = false;
                changed = true;
            }
            if !alive[i] {
                for p in &comps[i] {
                    killed.insert(p.clone());
                }
                for dt in &all_dts[i] {
                    killed.insert(dt.clone());
                }
            }
        }
        if !changed && killed.len() == before_killed {
            break;
        }
    };

    propagate_kills(&mut alive, &mut killed);
    if !alive.iter().any(|&a| a) {
        return None;
    }

    // Direct named domains by property (ignoring `owl:Thing`).
    let mut direct_domains: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for d in &domain_axioms {
        if d.class_iri != OWL_THING {
            direct_domains
                .entry(d.prop.as_str())
                .or_default()
                .insert(d.class_iri.clone());
        }
    }

    // Verify each surviving candidate pointwise; if any fails witness
    // verification, kill it and re-propagate (in case it shared an unknown
    // datatype with another candidate).
    struct VerifiedPlan {
        b0: bool,
        d_req: BTreeSet<String>,
    }
    let mut plans: Vec<Option<VerifiedPlan>> = (0..n_cand).map(|_| None).collect();
    let empty_assign: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let empty_lits: BTreeMap<(String, String), usize> = BTreeMap::new();

    for i in 0..n_cand {
        if !alive[i] {
            continue;
        }
        let mut dom_of_prop: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for p in &comps[i] {
            let mut doms = BTreeSet::new();
            let mut seen: BTreeSet<&str> = BTreeSet::from([p.as_str()]);
            let mut stack: Vec<&str> = vec![p.as_str()];
            while let Some(cur) = stack.pop() {
                if let Some(ds) = direct_domains.get(cur) {
                    doms.extend(ds.iter().cloned());
                }
                for sup in above.get(cur).into_iter().flatten() {
                    if comps[i].contains(sup) && seen.insert(sup.as_str()) {
                        stack.push(sup.as_str());
                    }
                }
            }
            dom_of_prop.insert(p.clone(), doms);
        }

        let b0 = scan.candidates[i].expr.eval(&empty_assign, &empty_lits);
        let target = if b0 {
            DataExpr::Not(Box::new(scan.candidates[i].expr.clone()))
        } else {
            scan.candidates[i].expr.clone()
        };
        let target_nnf = to_nnf(&target, true);
        let Some(d_req) = req_domains(&target_nnf, &dom_of_prop) else {
            alive[i] = false;
            continue;
        };
        let Some(witness_used) =
            verify_witness(&target, &target_nnf, &comps[i], &above, &dom_of_prop, &d_req)
        else {
            alive[i] = false;
            continue;
        };
        let mut comp_builtin_ranges: Vec<String> = Vec::new();
        for p in &comps[i] {
            for &br in builtin_ranges_by_prop.get(p.as_str()).into_iter().flatten() {
                comp_builtin_ranges.push(br.to_string());
            }
        }
        if !comp_builtin_ranges.is_empty() {
            let mut lits = BTreeSet::new();
            scan.candidates[i].expr.collect_lits(&mut lits);
            if !lits.is_empty() {
                alive[i] = false;
                continue;
            }
            let Some(cap) =
                super::datatypes::exact_builtin_ranges_intersection_size(&comp_builtin_ranges)
            else {
                alive[i] = false;
                continue;
            };
            if cap < (witness_used as u128) {
                alive[i] = false;
                continue;
            }
        }
        plans[i] = Some(VerifiedPlan { b0, d_req });
    }

    propagate_kills(&mut alive, &mut killed);
    if !alive.iter().any(|&a| a) {
        return None;
    }

    let ns = super::fresh_iri::fresh_namespace(text, NAMESPACE_STEM, "#");
    let mut fresh_iris: BTreeSet<String> = BTreeSet::new();
    let mut fresh_decls: Vec<String> = Vec::new();
    let mut removed_props: FxHashSet<&str> = FxHashSet::default();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();

    for i in 0..n_cand {
        if !alive[i] {
            continue;
        }
        let plan = plans[i].as_ref()?;
        let idx = fresh_iris.len();
        let full_iri = format!("{ns}e_{idx}");
        let fresh_tok = format!("<{full_iri}>");
        fresh_iris.insert(full_iri);
        fresh_decls.push(fresh_tok.clone());

        let replacement = if !plan.b0 {
            if plan.d_req.is_empty() {
                fresh_tok
            } else {
                let mut parts = Vec::with_capacity(1 + plan.d_req.len());
                parts.push(fresh_tok);
                for c in &plan.d_req {
                    parts.push(format!("<{c}>"));
                }
                format!("ObjectIntersectionOf({})", parts.join(" "))
            }
        } else if plan.d_req.is_empty() {
            fresh_tok
        } else {
            let mut parts = Vec::with_capacity(1 + plan.d_req.len());
            parts.push(fresh_tok);
            for c in &plan.d_req {
                parts.push(format!("ObjectComplementOf(<{c}>)"));
            }
            format!("ObjectUnionOf({})", parts.join(" "))
        };
        edits.push((scan.candidates[i].start, scan.candidates[i].end, replacement));
        for p in &comps[i] {
            removed_props.insert(p.as_str());
        }
    }

    if edits.is_empty() {
        return None;
    }

    // Remove RBox, domain, and range axioms of every abstracted component,
    // preserving declarations of any undeclared named domain classes.
    let mut extra_class_decls: BTreeSet<String> = BTreeSet::new();
    for s in &rbox_subs {
        if removed_props.contains(s.sub.as_str()) {
            edits.push((s.start, s.end, String::new()));
        }
    }
    for e in &rbox_equivs {
        if e.members.iter().any(|m| removed_props.contains(m.as_str())) {
            edits.push((e.start, e.end, String::new()));
        }
    }
    for d in &domain_axioms {
        if removed_props.contains(d.prop.as_str()) {
            edits.push((d.start, d.end, String::new()));
            if d.class_iri != OWL_THING
                && d.class_iri != OWL_NOTHING
                && !declared_classes.contains(&d.class_iri)
            {
                extra_class_decls.insert(d.class_iri.clone());
            }
        }
    }
    for r in &range_axioms {
        if removed_props.contains(r.prop.as_str()) {
            edits.push((r.start, r.end, String::new()));
        }
    }

    edits.sort_by_key(|(start, end, _)| (*start, *end));
    for pair in edits.windows(2) {
        if pair[0].1 > pair[1].0 {
            return None;
        }
    }
    if edits.last().is_some_and(|(_, end, _)| *end > end_of_ontology) {
        return None;
    }

    let mut out = String::with_capacity(text.len() + fresh_decls.len() * 64);
    let mut copied = 0usize;
    for (start, end, replacement) in &edits {
        out.push_str(&text[copied..*start]);
        out.push_str(replacement);
        copied = *end;
    }
    out.push_str(&text[copied..end_of_ontology]);
    out.push('\n');
    for cls in &fresh_decls {
        out.push_str(&format!("Declaration(Class({cls}))\n"));
    }
    for cls in &extra_class_decls {
        out.push_str(&format!("Declaration(Class(<{cls}>))\n"));
    }
    out.push_str(&text[end_of_ontology..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING private unknown-datatype expressions: {} expression(s) rewritten ({} edit(s))",
            fresh_decls.len(),
            edits.len()
        );
    }
    Some((out, fresh_iris))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(body: &str) -> Option<(String, BTreeSet<String>)> {
        let _env = crate::test_env::write();
        let _free = crate::test_env::EnvVar::set("KM_UNKNOWN_DATATYPES", "free");
        encode_tracked(&format!(
            "Prefix(:=<urn:t#>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) \
             Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>) \
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})"
        ))
    }

    #[test]
    fn hdmponto_shape_abstracts_all_three_private_unknown_datatype_expressions() {
        let (out, fresh) = run(
            "Declaration(Class(:DataColumn)) Declaration(Class(:ScalarColumn)) \
             Declaration(Class(:MissingValueFreeColumn)) Declaration(Class(:RangeNormalizedColumn)) \
             Declaration(Class(:ZScoreNormalizedColumn)) \
             DataPropertyDomain(:amountOfMissingValues :DataColumn) \
             DataPropertyRange(:amountOfMissingValues :nonNeg) \
             EquivalentClasses(:MissingValueFreeColumn ObjectIntersectionOf(:DataColumn \
               DataAllValuesFrom(:amountOfMissingValues DataOneOf(\"0\"^^:int)))) \
             SubDataPropertyOf(:max :possible) SubDataPropertyOf(:min :possible) \
             SubDataPropertyOf(:freq :possible) \
             DataPropertyDomain(:possible :DataColumn) \
             EquivalentClasses(:RangeNormalizedColumn ObjectIntersectionOf(:ScalarColumn \
               ObjectUnionOf(\
                 ObjectIntersectionOf(\
                   DataAllValuesFrom(:max DataOneOf(\"1.0\"^^:dbl)) \
                   DataAllValuesFrom(:min DataOneOf(\"0.0\"^^:dbl)) \
                   DataExactCardinality(1 :max :dbl) \
                   DataExactCardinality(1 :min :dbl)) \
                 ObjectIntersectionOf(\
                   DataAllValuesFrom(:max DataOneOf(\"1\"^^:int)) \
                   DataAllValuesFrom(:min DataOneOf(\"0\"^^:int)) \
                   DataExactCardinality(1 :max :int) \
                   DataExactCardinality(1 :min :int))))) \
             DataPropertyDomain(:mean :DataColumn) \
             EquivalentClasses(:ZScoreNormalizedColumn ObjectIntersectionOf(:ScalarColumn \
               ObjectUnionOf(\
                 ObjectIntersectionOf(\
                   DataAllValuesFrom(:mean DataOneOf(\"0.0\"^^:dbl)) \
                   DataAllValuesFrom(:sd DataOneOf(\"1.0\"^^:dbl)) \
                   DataExactCardinality(1 :mean :dbl) \
                   DataExactCardinality(1 :sd :dbl)) \
                 ObjectIntersectionOf(\
                   DataAllValuesFrom(:mean DataOneOf(\"0\"^^:int)) \
                   DataAllValuesFrom(:sd DataOneOf(\"1\"^^:int)) \
                   DataExactCardinality(1 :mean :int) \
                   DataExactCardinality(1 :sd :int)))))",
        )
        .expect("HDMPONTO shape must abstract cleanly");
        assert_eq!(fresh.len(), 3);
        assert!(!out.contains("^^:int"), "{out}");
        assert!(!out.contains(":int)"), "{out}");
        assert!(!out.contains(":dbl"), "{out}");
        assert!(!out.contains(":nonNeg"), "{out}");
        assert!(!out.contains("DataAllValuesFrom"), "{out}");
        assert!(!out.contains("DataExactCardinality"), "{out}");
        assert!(!out.contains("DataPropertyDomain"), "{out}");
        assert!(!out.contains("DataPropertyRange"), "{out}");
        assert!(!out.contains("SubDataPropertyOf"), "{out}");
        // b0=true case uses ObjectUnionOf(fresh ObjectComplementOf(<urn:t#DataColumn>))
        assert!(out.contains("ObjectUnionOf(<urn:km:internal:private-data-expr#e_0> ObjectComplementOf(<urn:t#DataColumn>))"), "{out}");
        // b0=false cases use ObjectIntersectionOf(fresh <urn:t#DataColumn>)
        assert!(out.contains("ObjectIntersectionOf(<urn:km:internal:private-data-expr#e_1> <urn:t#DataColumn>)"), "{out}");
        assert!(out.contains("ObjectIntersectionOf(<urn:km:internal:private-data-expr#e_2> <urn:t#DataColumn>)"), "{out}");
    }

    #[test]
    fn soundness_traps_fail_closed() {
        for bad in [
            // Pure OWL 2 built-in datatype: never touched.
            "EquivalentClasses(:A DataAllValuesFrom(:p DataOneOf(\"0\"^^xsd:integer)))",
            // Unsatisfiable expression (Min 2 & Max 1): witness fails!
            "EquivalentClasses(:A ObjectIntersectionOf(DataMinCardinality(2 :p :u) DataMaxCardinality(1 :p :u)))",
            // Conflicting RBox inclusion (p <= q, Some(p) & Max(0, q)): witness fails!
            "SubDataPropertyOf(:p :q) EquivalentClasses(:A ObjectIntersectionOf(DataSomeValuesFrom(:p :u) DataMaxCardinality(0 :q :u)))",
            // Disjunction across properties with distinct domains (Dom(p) != Dom(q)):
            // D_req = empty, neither p nor q is domain-safe -> fails closed!
            "DataPropertyDomain(:p :DomP) DataPropertyDomain(:q :DomQ) \
             EquivalentClasses(:A ObjectUnionOf(DataSomeValuesFrom(:p :u) DataSomeValuesFrom(:q :u)))",
            // Property shared between two separate axioms -> components overlap!
            "SubClassOf(:A DataSomeValuesFrom(:p :u)) SubClassOf(:B DataMaxCardinality(0 :p :u))",
            // Unknown datatype shared with a non-removed property!
            "DataPropertyAssertion(:q :a \"1\"^^:u) EquivalentClasses(:A DataSomeValuesFrom(:p :u))",
            // Unknown datatype defined by DatatypeDefinition!
            "DatatypeDefinition(:u DataOneOf(\"1\"^^xsd:integer)) EquivalentClasses(:A DataMinCardinality(2 :p :u))",
            // FunctionalDataProperty on private property!
            "FunctionalDataProperty(:p) EquivalentClasses(:A DataMinCardinality(2 :p :u))",
            // DisjointDataProperties on private property!
            "DisjointDataProperties(:p :q) EquivalentClasses(:A DataSomeValuesFrom(:p :u))",
            // Property used in DLSafeRule!
            "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(:B Variable(:x)))) \
             EquivalentClasses(:A DataAllValuesFrom(:p DataOneOf(\"0\"^^:u)))",
            // Built-in OWL 2 DataPropertyRange too small for required witness (boolean size 2 < 3)!
            "DataPropertyRange(:p xsd:boolean) EquivalentClasses(:A DataMinCardinality(3 :p :u))",
            // Empty built-in OWL 2 DataPropertyRange (size 0 < 1)!
            "DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:minLength \"5\"^^xsd:integer xsd:maxLength \"3\"^^xsd:integer)) \
             SubClassOf(:A DataExactCardinality(1 :p :u))",
            // Singleton built-in OWL 2 DataPropertyRange (length 0 -> size 1) with Max(1) (target Min(2) needs 2 > 1)!
            "DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:length \"0\"^^xsd:integer)) \
             EquivalentClasses(:A DataMaxCardinality(1 :p :u))",
            // Built-in OWL 2 DataPropertyRange alongside DataOneOf unknown literal!
            "DataPropertyRange(:p xsd:string) EquivalentClasses(:A DataAllValuesFrom(:p DataOneOf(\"0\"^^:u)))",
            // HasKey using private property!
            "HasKey(:A () (:p)) EquivalentClasses(:B DataSomeValuesFrom(:p :u))",
            // Complex DataPropertyDomain!
            "DataPropertyDomain(:p ObjectSomeValuesFrom(:r :C)) EquivalentClasses(:A DataSomeValuesFrom(:p :u))",
            // Two candidates sharing :u where one is unsatisfiable -> fixed-point kills BOTH!
            "EquivalentClasses(:Unsat ObjectIntersectionOf(DataMinCardinality(2 :p :u) DataMaxCardinality(1 :p :u))) \
             EquivalentClasses(:Good DataSomeValuesFrom(:q :u))",
        ] {
            assert!(run(bad).is_none(), "must fail closed on `{bad}`");
        }
    }

    #[test]
    fn preserves_undeclared_domain_class_declarations() {
        let (out, fresh) = run(
            "SubDataPropertyOf(:sub :sup) \
             DataPropertyDomain(:sub :UnusedUndeclaredDom) \
             DataPropertyDomain(:sup :UsedUndeclaredDom) \
             EquivalentClasses(:A DataSomeValuesFrom(:sup :u))",
        )
        .expect("should abstract :sup while preserving undeclared :sub domain declaration");
        assert_eq!(fresh.len(), 1);
        assert!(out.contains("Declaration(Class(<urn:t#UnusedUndeclaredDom>))"), "{out}");
        assert!(out.contains("Declaration(Class(<urn:t#UsedUndeclaredDom>))"), "{out}");
    }

    #[test]
    fn abstracts_exact_one_unknown_dt_with_nonempty_owl2_string_facet_range() {
        let (out, fresh) = run(
            "Declaration(Class(:C1)) Declaration(Class(:C2)) \
             DataPropertyDomain(:p1 :C1) \
             DataPropertyRange(:p1 DatatypeRestriction(xsd:string xsd:minLength \"1\"^^xsd:integer xsd:maxLength \"300\"^^xsd:integer)) \
             SubClassOf(:C1 DataExactCardinality(1 :p1 :Error642)) \
             DataPropertyDomain(:p2 :C2) \
             DataPropertyRange(:p2 DatatypeRestriction(xsd:string xsd:pattern \"\\\\d{8}\")) \
             SubClassOf(:C2 DataExactCardinality(1 :p2 :Error23))",
        )
        .expect("non-empty OWL 2 string-facet ranges with private Exact(1) must abstract");
        assert_eq!(fresh.len(), 2);
        assert!(!out.contains("Error642"), "{out}");
        assert!(!out.contains("Error23"), "{out}");
        assert!(!out.contains("DataPropertyRange"), "{out}");
        assert!(!out.contains("DataExactCardinality"), "{out}");
    }
}
