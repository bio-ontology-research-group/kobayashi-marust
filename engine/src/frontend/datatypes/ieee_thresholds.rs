//! Monotone threshold encoding for IEEE-754 (`xsd:float`, `xsd:double`) facet
//! intervals.
//!
//! # Mathematical justification (soundness and completeness)
//!
//! Every non-empty IEEE facet interval over width `P ∈ {Float32, Float64}` is a
//! discrete rank segment `[lo, hi]` with `nan = false` (`FloatRange::restrict`
//! excludes `NaN` and treats `-0.0` and `+0.0` as equal bounds, so `lo != sign`
//! and `hi + 1 != sign`).
//!
//! Let `r_0 < r_1 < … < r_m` be the sorted unique cut ranks of all IEEE facet
//! intervals of width `P` in the ontology, with `r_0 = full.lo` (`rank(-INF)`),
//! plus every `lo` and every `hi + 1` (for `hi < full.hi`). Define the atomic
//! upper-threshold concepts
//!
//! ```text
//! T_i := DatatypeRestriction(xsd:float|double, xsd:minInclusive unrank(r_i))
//!      = [r_i, +INF]   (excluding NaN).
//! ```
//!
//! Because `r_i != sign`, each `T_i` denotes `[r_i, +INF]` exactly in the OWL 2
//! datatype map. Every facet interval `[r_a, r_b)` (where `r_b = hi + 1`) is
//! identically equal in the entire OWL 2 data domain `Δ_D` to:
//!
//!   * `T_a`               when `hi == full.hi` (upper-unbounded),
//!   * `T_a ⊓ ¬T_b`        when `hi < full.hi`  (bounded / lower-unbounded).
//!
//! Note that `T_a ⊓ ¬T_b` holds ONLY inside `[r_a, r_b)` even across all other
//! datatypes in `Δ_D` (including `NaN`, strings, integers, etc.), because
//! `T_a ⊆ xsd:float|double \ {NaN}`. Its complement in `Δ_D` is `¬T_a ⊔ T_b`.
//!
//! Replacing the cell-partition encoding (`O(m)` disjoint cells, `O(m²)` pairwise
//! clauses, and `O(m)`-wide cell-cover disjunctions `R → c_1 ∨ … ∨ c_k`) by:
//!   1. inline rewriting of each IEEE interval `[r_a, r_b)` to `T_a ⊓ ¬T_b`,
//!   2. the linear Hasse chain `T_{i+1} ⊑ T_i` (`m` unary Horn clauses),
//!   3. `T_0 ⊑ FULL`, `NAN ⊑ FULL`, `T_0 ⊓ NAN ⊑ ⊥`, `FULL ⊑ T_0 ⊔ NAN` when
//!      `FULL = xsd:float|double` occurs,
//!   4. `O(1)` cross-partition disjointness via `TOP_P = FULL` (or `T_0`) and
//!      `O(1)` binary-search placement `val(v) ⊑ T_p`, `val(v) ⊓ T_{p+1} ⊑ ⊥`
//!      for same-width literals,
//!   5. exact finite gap covers `T_p → T_{p+1} ∨ val(v_1) ∨ … ∨ val(v_s)`
//!      (or `T_m → val(v_1) ∨ … ∨ val(v_s)`) ONLY for gaps `[r_p, r_{p+1})`
//!      whose free capacity `s - literals_in_gap < required`,
//!
//! yields `O(m)` clauses and zero wide disjunctions.
//!
//! **Completeness**: In any clash-free completion graph closed under (2)-(5),
//! a non-literal data node carrying some `T_k` carries `{T_0, …, T_p}` for a
//! unique `p = max {k : T_k ∈ L}` and no `T_j` (`j > p`). If gap `p` has
//! `free < required`, its exact gap cover (5) forces either `T_{p+1}`
//! (contradicting maximality of `p`) or a concrete literal value `val(v_q)`
//! (handled by value singletons and value relations). Otherwise gap `p` has at
//! least `required` distinct fresh non-literal concrete values `v ∈ [r_p, r_{p+1})`,
//! each of which satisfies `T_i` iff `i ≤ p`, falsifies `NaN` and every other
//! datatype partition, and differs from every vocabulary literal — hence agrees
//! with the node's label on every positive and negative threshold occurrence and
//! every Boolean combination of them.

use std::collections::{BTreeMap, BTreeSet};

use super::vocabulary::{ieee_lexical, ieee_value, DataVocabulary};
use super::{
    bridge_exact_ieee_cell_cover, bridge_ieee_interval, classify_name, collect_range_values,
    datatype_concept_key, dedup_values, parse_literal, synthesized_name_valid,
    DRange, DtEntry, FloatRange, Node, Parser, Partition, Val,
};
use crate::frontend::syntax::{
    data_all, data_at_least, data_at_most, data_some, mk_and, mk_or, Axiom, Concept, Ontology,
    Role, RuleAtom,
};

/// Canonical internal concept name of the upper threshold `[rank, +INF]`
/// (excluding `NaN`) for width `part`. Returns `None` if `rank == sign`
/// (`+0.0`, which no OWL facet can separate from `-0.0`) or if round-trip
/// verification fails.
pub(crate) fn canonical_threshold_name(part: Partition, rank: u64) -> Option<String> {
    let full = FloatRange::full(part);
    if rank < full.lo || rank > full.hi || rank == FloatRange::sign(part) {
        return None;
    }
    let bits = FloatRange::unrank(rank, part);
    let datatype = if part == Partition::Float32 {
        "xsd:float"
    } else {
        "xsd:double"
    };
    let name = format!(
        "__dt__c__DatatypeRestriction({datatype} xsd:minInclusive {})",
        ieee_lexical(part, bits)
    );
    if !synthesized_name_valid(&name) {
        return None;
    }
    match classify_name(&name) {
        Some(DtEntry::Range(_, DRange::Float(r)))
            if r.part == part && r.lo == rank && r.hi == full.hi && !r.nan =>
        {
            Some(name)
        }
        _ => None,
    }
}

/// Canonical internal value concept name for `NaN` of width `part`.
pub(crate) fn canonical_nan_name(part: Partition) -> Option<String> {
    let nan_bits = if part == Partition::Float32 {
        f32::NAN.to_bits() as u64
    } else {
        f64::NAN.to_bits()
    };
    let name = format!("__dt__val__{}", ieee_lexical(part, nan_bits));
    if !synthesized_name_valid(&name) {
        return None;
    }
    let matches = match classify_name(&name) {
        Some(DtEntry::Value(_, Val::Float32(bits))) => {
            part == Partition::Float32 && f32::from_bits(bits).is_nan()
        }
        Some(DtEntry::Value(_, Val::Float64(bits))) => {
            part == Partition::Float64 && f64::from_bits(bits).is_nan()
        }
        _ => false,
    };
    matches.then_some(name)
}

/// Canonical internal value concept name for a concrete non-NaN rank `rank` of
/// width `part`.
fn canonical_rank_value_name(part: Partition, rank: u64) -> Option<String> {
    let bits = FloatRange::unrank(rank, part);
    let rep = ieee_value(part, bits);
    let name = format!("__dt__val__{}", ieee_lexical(part, bits));
    if !synthesized_name_valid(&name) {
        return None;
    }
    match classify_name(&name) {
        Some(DtEntry::Value(_, v)) if v == rep => Some(name),
        _ => None,
    }
}

/// Recursive representation of a `__dt__` data range with respect to one IEEE
/// width `part`.
#[derive(Clone, Debug)]
enum IeeeExpr {
    Range(FloatRange),
    Full(String),
    Not(Box<IeeeExpr>),
    And(Vec<IeeeExpr>),
    Or(Vec<IeeeExpr>),
    /// Value concept or range that does not contain any facet interval of `part`.
    Other(String),
}

impl IeeeExpr {
    fn has_facet_range(&self) -> bool {
        match self {
            IeeeExpr::Range(_) => true,
            IeeeExpr::Full(_) | IeeeExpr::Other(_) => false,
            IeeeExpr::Not(inner) => inner.has_facet_range(),
            IeeeExpr::And(items) | IeeeExpr::Or(items) => {
                items.iter().any(IeeeExpr::has_facet_range)
            }
        }
    }

    fn has_other(&self) -> bool {
        match self {
            IeeeExpr::Other(_) => true,
            IeeeExpr::Range(_) | IeeeExpr::Full(_) => false,
            IeeeExpr::Not(inner) => inner.has_other(),
            IeeeExpr::And(items) | IeeeExpr::Or(items) => items.iter().any(IeeeExpr::has_other),
        }
    }

    fn collect_ranges(&self, out: &mut Vec<FloatRange>) {
        match self {
            IeeeExpr::Range(r) => out.push(r.clone()),
            IeeeExpr::Full(_) | IeeeExpr::Other(_) => {}
            IeeeExpr::Not(inner) => inner.collect_ranges(out),
            IeeeExpr::And(items) | IeeeExpr::Or(items) => {
                for item in items {
                    item.collect_ranges(out);
                }
            }
        }
    }

    fn mentions_full(&self) -> bool {
        match self {
            IeeeExpr::Full(_) => true,
            IeeeExpr::Range(_) | IeeeExpr::Other(_) => false,
            IeeeExpr::Not(inner) => inner.mentions_full(),
            IeeeExpr::And(items) | IeeeExpr::Or(items) => {
                items.iter().any(IeeeExpr::mentions_full)
            }
        }
    }
}

fn operand_name(node: &Node<'_>) -> String {
    match node {
        Node::Atom(atom) => format!("__dt__{}", datatype_concept_key(atom)),
        list => format!("__dt__c__{}", crate::frontend::parse::serialize_node(list)),
    }
}

/// Parse a `__dt__` name into an `IeeeExpr` for `part`. Returns `Err(())` when
/// a Boolean combination mixes a facet interval of `part` with an operand from
/// outside `part` (in which case we decline threshold rewriting for `part` and
/// fall back to the existing cell encoding).
fn parse_ieee_expr(name: &str, part: Partition) -> Result<IeeeExpr, ()> {
    if name.starts_with("__dt__val__") {
        return Ok(IeeeExpr::Other(name.to_string()));
    }
    match classify_name(name) {
        Some(DtEntry::Range(_, DRange::Float(r))) if r.part == part => Ok(IeeeExpr::Range(r)),
        Some(DtEntry::Range(_, DRange::Named(dt))) if dt.part == part => {
            Ok(IeeeExpr::Full(name.to_string()))
        }
        Some(DtEntry::Range(_, DRange::Complement(_))) => {
            let Some(text) = name.strip_prefix("__dt__c__") else {
                return Ok(IeeeExpr::Other(name.to_string()));
            };
            let Ok(Node::List("DataComplementOf", args)) = Parser::new(text).parse() else {
                return Ok(IeeeExpr::Other(name.to_string()));
            };
            if args.len() != 1 {
                return Ok(IeeeExpr::Other(name.to_string()));
            }
            let inner = parse_ieee_expr(&operand_name(&args[0]), part)?;
            if !inner.has_facet_range() {
                Ok(IeeeExpr::Other(name.to_string()))
            } else if inner.has_other() {
                Err(())
            } else {
                Ok(IeeeExpr::Not(Box::new(inner)))
            }
        }
        Some(DtEntry::Range(_, DRange::Union(_))) => {
            let Some(text) = name.strip_prefix("__dt__c__") else {
                return Ok(IeeeExpr::Other(name.to_string()));
            };
            let Ok(Node::List("DataUnionOf", args)) = Parser::new(text).parse() else {
                return Ok(IeeeExpr::Other(name.to_string()));
            };
            let mut parsed = Vec::with_capacity(args.len());
            for arg in &args {
                parsed.push(parse_ieee_expr(&operand_name(arg), part)?);
            }
            let any_range = parsed.iter().any(IeeeExpr::has_facet_range);
            if !any_range {
                Ok(IeeeExpr::Other(name.to_string()))
            } else if parsed.iter().any(IeeeExpr::has_other) {
                Err(())
            } else {
                Ok(IeeeExpr::Or(parsed))
            }
        }
        Some(DtEntry::Range(_, DRange::Intersection(_))) => {
            let Some(text) = name.strip_prefix("__dt__c__") else {
                return Ok(IeeeExpr::Other(name.to_string()));
            };
            let Ok(Node::List("DataIntersectionOf", args)) = Parser::new(text).parse() else {
                return Ok(IeeeExpr::Other(name.to_string()));
            };
            let mut parsed = Vec::with_capacity(args.len());
            for arg in &args {
                parsed.push(parse_ieee_expr(&operand_name(arg), part)?);
            }
            let any_range = parsed.iter().any(IeeeExpr::has_facet_range);
            if !any_range {
                Ok(IeeeExpr::Other(name.to_string()))
            } else if parsed.iter().any(IeeeExpr::has_other) {
                Err(())
            } else {
                Ok(IeeeExpr::And(parsed))
            }
        }
        _ => Ok(IeeeExpr::Other(name.to_string())),
    }
}

/// Functional roles closed downward under `SubPropertyOf`: if `sub ⊑* sup` and
/// `sup` is functional, then `sub` is functional in every model.
fn functional_roles_closed(ontology: &Ontology) -> BTreeSet<String> {
    let mut func: BTreeSet<String> = BTreeSet::new();
    let mut sub_edges: Vec<(&str, &str)> = Vec::new();
    for ax in ontology.rbox() {
        match ax {
            Axiom::FunctionalRole(r) => {
                func.insert(r.clone());
            }
            Axiom::RoleInclusion(sub, sup) => {
                sub_edges.push((sub.as_str(), sup.as_str()));
            }
            _ => {}
        }
    }
    loop {
        let before = func.len();
        for &(sub, sup) in &sub_edges {
            if func.contains(sup) {
                func.insert(sub.to_string());
            }
        }
        if func.len() == before {
            break;
        }
    }
    func
}

/// Exact intersection of two `FloatRange`s of the same width.
fn intersect_float(a: &FloatRange, b: &FloatRange) -> FloatRange {
    debug_assert_eq!(a.part, b.part);
    FloatRange {
        part: a.part,
        lo: a.lo.max(b.lo),
        hi: a.hi.min(b.hi),
        nan: a.nan && b.nan,
    }
}

/// If `concept` is a direct atomic `__dt__` name denoting a `FloatRange` (or
/// `FULL`) of width `part`, return that `FloatRange`.
fn direct_float_range(concept: &Concept, part: Partition) -> Option<FloatRange> {
    let Concept::Name(name) = concept else {
        return None;
    };
    if !name.starts_with("__dt__") || name.starts_with("__dt__val__") {
        return None;
    }
    match classify_name(name) {
        Some(DtEntry::Range(_, DRange::Float(r))) if r.part == part => Some(r),
        Some(DtEntry::Range(_, DRange::Named(dt))) if dt.part == part => {
            Some(FloatRange::full(part))
        }
        _ => None,
    }
}

/// Maximum number of unique IEEE facet intervals for which CB-only / CB-fallback
/// execution prefers the base cell-partition encoding over monotone upper
/// thresholds (`T_a ⊓ ¬T_b`). For small interval counts, threshold negation
/// turns Horn cardinality/universal axioms into multi-literal disjunctions in
/// CB saturation, whereas base cell encoding stays compact (`<< MAX_CELLS`)
/// and negation-free.
pub(crate) const CB_BASE_MAX_INTERVALS: usize = 32;

std::thread_local! {
    static SUPPRESS_IEEE_THRESHOLDS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` with IEEE monotone threshold rewriting disabled on the current
/// thread only (without mutating process environment variables).
pub(crate) fn with_ieee_thresholds_disabled<R>(f: impl FnOnce() -> R) -> R {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            SUPPRESS_IEEE_THRESHOLDS.with(|flag| flag.set(self.0));
        }
    }
    let prev = SUPPRESS_IEEE_THRESHOLDS.with(|flag| flag.replace(true));
    let _reset = Reset(prev);
    f()
}

/// Plan for rewriting one IEEE width `part` into monotone upper thresholds.
struct WidthPlan {
    part: Partition,
    full: FloatRange,
    cuts: Vec<u64>,
    names: Vec<String>,
    nan_name: String,
    functional_roles: BTreeSet<String>,
    unique_intervals: usize,
}

#[inline]
fn is_data_name(concept: &Concept) -> bool {
    matches!(concept, Concept::Name(name) if name.starts_with("__dt__"))
}

impl WidthPlan {
    fn encode_range(&self, r: &FloatRange) -> Concept {
        if r.empty() {
            return Concept::Bottom;
        }
        if r.lo > r.hi {
            // Only NaN.
            return Concept::Name(self.nan_name.clone());
        }
        if r.nan && r.lo == self.full.lo && r.hi == self.full.hi {
            let full_name = if self.part == Partition::Float32 {
                "__dt__float"
            } else {
                "__dt__double"
            };
            return Concept::Name(full_name.to_string());
        }
        let a = self
            .cuts
            .binary_search(&r.lo)
            .expect("interval lo cut must be registered");
        let t_a = Concept::Name(self.names[a].clone());
        let base = if r.hi == self.full.hi {
            t_a
        } else {
            let b = self
                .cuts
                .binary_search(&(r.hi + 1))
                .expect("interval hi+1 cut must be registered");
            let t_b = Concept::Name(self.names[b].clone());
            mk_and([t_a, Concept::Not(Box::new(t_b))])
        };
        if r.nan {
            mk_or([base, Concept::Name(self.nan_name.clone())])
        } else {
            base
        }
    }

    fn encode_expr(&self, expr: &IeeeExpr) -> Concept {
        match expr {
            IeeeExpr::Range(r) => self.encode_range(r),
            IeeeExpr::Full(name) | IeeeExpr::Other(name) => Concept::Name(name.clone()),
            IeeeExpr::Not(inner) => match self.encode_expr(inner) {
                Concept::Top => Concept::Bottom,
                Concept::Bottom => Concept::Top,
                Concept::Not(double) => *double,
                Concept::And(items) => {
                    mk_or(items.into_iter().map(|item| match item {
                        Concept::Not(x) => *x,
                        other => Concept::Not(Box::new(other)),
                    }))
                }
                Concept::Or(items) => {
                    mk_and(items.into_iter().map(|item| match item {
                        Concept::Not(x) => *x,
                        other => Concept::Not(Box::new(other)),
                    }))
                }
                other => Concept::Not(Box::new(other)),
            },
            IeeeExpr::And(items) => mk_and(items.iter().map(|e| self.encode_expr(e))),
            IeeeExpr::Or(items) => mk_or(items.iter().map(|e| self.encode_expr(e))),
        }
    }

    fn rewrite_concept(&self, concept: &Concept) -> Concept {
        match concept {
            Concept::Name(name) if name.starts_with("__dt__") => {
                match parse_ieee_expr(name, self.part) {
                    Ok(expr) if expr.has_facet_range() => self.encode_expr(&expr),
                    _ => concept.clone(),
                }
            }
            Concept::Name(_)
            | Concept::Top
            | Concept::Bottom
            | Concept::Nominal(_)
            | Concept::HasSelf(_) => concept.clone(),
            Concept::Not(inner) => {
                let inner = self.rewrite_concept(inner);
                match inner {
                    Concept::Top => Concept::Bottom,
                    Concept::Bottom => Concept::Top,
                    Concept::Not(double) => *double,
                    other => Concept::Not(Box::new(other)),
                }
            }
            Concept::And(items) => {
                // On a globally functional data role `p`, `∃p.R1 ⊓ ∃p.R2` is
                // identically `∃p.(R1 ∩ R2)` in every polarity. Fold same-width
                // IEEE existential conjuncts before threshold encoding so
                // dual-bound patterns (`∃p.[>=a] ⊓ ∃p.[<b]`) collapse into one
                // `∃p.(T_a ⊓ ¬T_b)` instead of negating to a disjunction of
                // two universals.
                let mut grouped: BTreeMap<String, Vec<FloatRange>> = BTreeMap::new();
                let mut other_items: Vec<Concept> = Vec::with_capacity(items.len());
                for item in items {
                    if let Concept::Exists(Role::Name(role), filler) = item {
                        if self.functional_roles.contains(role) {
                            if let Some(r) = direct_float_range(filler, self.part) {
                                grouped.entry(role.clone()).or_default().push(r);
                                continue;
                            }
                        }
                    }
                    other_items.push(self.rewrite_concept(item));
                }
                for (role, ranges) in grouped {
                    let mut iter = ranges.into_iter();
                    let mut acc = iter.next().unwrap();
                    for r in iter {
                        acc = intersect_float(&acc, &r);
                    }
                    let encoded = self.encode_range(&acc);
                    other_items.push(data_some(Role::Name(role), encoded));
                }
                mk_and(other_items)
            }
            Concept::Or(items) => mk_or(items.iter().map(|c| self.rewrite_concept(c))),
            Concept::Exists(role, filler) => {
                let rewritten = self.rewrite_concept(filler);
                if rewritten != **filler && is_data_name(filler) {
                    data_some(role.clone(), rewritten)
                } else {
                    Concept::Exists(role.clone(), Box::new(rewritten))
                }
            }
            Concept::Forall(role, filler) => {
                let rewritten = self.rewrite_concept(filler);
                if rewritten != **filler && is_data_name(filler) {
                    data_all(role.clone(), rewritten)
                } else {
                    Concept::Forall(role.clone(), Box::new(rewritten))
                }
            }
            Concept::AtLeast(n, role, filler) => {
                let rewritten = self.rewrite_concept(filler);
                if rewritten != **filler && is_data_name(filler) {
                    data_at_least(*n, role.clone(), rewritten)
                } else {
                    Concept::AtLeast(*n, role.clone(), Box::new(rewritten))
                }
            }
            Concept::AtMost(n, role, filler) => {
                let rewritten = self.rewrite_concept(filler);
                if rewritten != **filler && is_data_name(filler) {
                    data_at_most(*n, role.clone(), rewritten)
                } else {
                    Concept::AtMost(*n, role.clone(), Box::new(rewritten))
                }
            }
        }
    }
}

/// Inspect a `Concept` to collect all `FloatRange`s of width `part` (after
/// folding functional-role `Exists` conjunctions) and check whether any mixed
/// Boolean wraps a facet interval of `part`.
fn collect_concept_ranges(
    concept: &Concept,
    part: Partition,
    functional_roles: &BTreeSet<String>,
    ranges: &mut Vec<FloatRange>,
    has_full: &mut bool,
) -> Result<(), ()> {
    match concept {
        Concept::Name(name) if name.starts_with("__dt__") => {
            let expr = parse_ieee_expr(name, part)?;
            if expr.mentions_full() {
                *has_full = true;
            }
            expr.collect_ranges(ranges);
            Ok(())
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => {
            collect_concept_ranges(inner, part, functional_roles, ranges, has_full)
        }
        Concept::And(items) => {
            let mut grouped: BTreeMap<&str, Vec<FloatRange>> = BTreeMap::new();
            for item in items {
                if let Concept::Exists(Role::Name(role), filler) = item {
                    if functional_roles.contains(role) {
                        if let Some(r) = direct_float_range(filler, part) {
                            if r.nan && r.lo == FloatRange::full(part).lo && r.hi == FloatRange::full(part).hi {
                                *has_full = true;
                            }
                            grouped.entry(role.as_str()).or_default().push(r);
                            continue;
                        }
                    }
                }
                collect_concept_ranges(item, part, functional_roles, ranges, has_full)?;
            }
            for (_, list) in grouped {
                let mut iter = list.into_iter();
                let mut acc = iter.next().unwrap();
                for r in iter {
                    acc = intersect_float(&acc, &r);
                }
                if !acc.empty() && !(acc.nan && acc.lo == FloatRange::full(part).lo && acc.hi == FloatRange::full(part).hi) {
                    ranges.push(acc);
                }
            }
            Ok(())
        }
        Concept::Or(items) => {
            for item in items {
                collect_concept_ranges(item, part, functional_roles, ranges, has_full)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn rule_mentions_width(atoms: &[RuleAtom], part: Partition) -> bool {
    fn concept_has(c: &Concept, part: Partition) -> bool {
        match c {
            Concept::Name(name) if name.starts_with("__dt__") => {
                match parse_ieee_expr(name, part) {
                    Ok(expr) => expr.has_facet_range() || expr.mentions_full(),
                    Err(()) => true,
                }
            }
            Concept::Not(i)
            | Concept::Exists(_, i)
            | Concept::Forall(_, i)
            | Concept::AtLeast(_, _, i)
            | Concept::AtMost(_, _, i) => concept_has(i, part),
            Concept::And(items) | Concept::Or(items) => {
                items.iter().any(|i| concept_has(i, part))
            }
            _ => false,
        }
    }
    atoms.iter().any(|a| match a {
        RuleAtom::Class(c, _) => concept_has(c, part),
        RuleAtom::DataRange(text, _) => {
            let key = format!("__dt__c__{text}");
            !matches!(parse_ieee_expr(&key, part), Ok(IeeeExpr::Other(_)))
        }
        _ => false,
    })
}

fn build_width_plan(
    ontology: &Ontology,
    part: Partition,
    functional_roles: &BTreeSet<String>,
) -> Option<WidthPlan> {
    // Keep SWRL rules untouched.
    for ax in ontology.rules() {
        if let Axiom::Rule(body, head) = ax {
            if rule_mentions_width(body, part) || rule_mentions_width(head, part) {
                return None;
            }
        }
    }
    let full = FloatRange::full(part);
    let mut raw_ranges: Vec<FloatRange> = Vec::new();
    let mut has_full = false;
    for ax in ontology.axioms_iter() {
        let res = match ax {
            Axiom::SubClassOf(a, b)
            | Axiom::EquivalentClasses(a, b)
            | Axiom::DisjointClasses(a, b) => {
                collect_concept_ranges(a, part, functional_roles, &mut raw_ranges, &mut has_full)
                    .and_then(|()| {
                        collect_concept_ranges(
                            b,
                            part,
                            functional_roles,
                            &mut raw_ranges,
                            &mut has_full,
                        )
                    })
            }
            Axiom::ConceptAssertion(c, _) => {
                collect_concept_ranges(c, part, functional_roles, &mut raw_ranges, &mut has_full)
            }
            _ => Ok(()),
        };
        if res.is_err() {
            return None;
        }
    }
    // Deduplicate non-empty facet intervals (lo, hi, nan).
    let mut unique: BTreeSet<(u64, u64, bool)> = BTreeSet::new();
    for r in &raw_ranges {
        if !r.empty() {
            unique.insert((r.lo, r.hi, r.nan));
        }
    }
    if unique.is_empty() {
        return None;
    }
    let has_upper_bound = unique.iter().any(|&(_, hi, _)| hi < full.hi);
    // Trigger when there are multiple IEEE facet intervals (at least one
    // upper-bounded, or >= 3 thresholds), or a bounded interval alongside FULL.
    // Leaves trivial 1-interval / 2-halfline inputs untouched.
    let should_rewrite = (unique.len() >= 2 && (has_upper_bound || unique.len() >= 3))
        || (has_upper_bound && has_full);
    if !should_rewrite {
        return None;
    }
    let mut cuts: Vec<u64> = vec![full.lo];
    for &(lo, hi, _) in &unique {
        if lo <= hi {
            cuts.push(lo);
            if hi < full.hi {
                cuts.push(hi + 1);
            }
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    // Require at least 2 threshold levels so `detect_chain` activates cleanly.
    if cuts.len() < 2 {
        return None;
    }
    let mut names = Vec::with_capacity(cuts.len());
    for &rank in &cuts {
        names.push(canonical_threshold_name(part, rank)?);
    }
    let nan_name = canonical_nan_name(part)?;
    Some(WidthPlan {
        part,
        full,
        cuts,
        names,
        nan_name,
        functional_roles: functional_roles.clone(),
        unique_intervals: unique.len(),
    })
}

/// Rewrite IEEE float/double facet intervals in `ontology` into monotone upper
/// thresholds `T_a ⊓ ¬T_b` whenever the width has multiple / bounded intervals
/// (and at least `min_intervals` unique facet intervals) that would otherwise
/// expand into disjoint rank cells. Returns the total number of rewritten
/// unique IEEE facet intervals across all rewritten widths (`0` if skipped).
pub(crate) fn rewrite_ontology_with_min_intervals(
    ontology: &mut Ontology,
    min_intervals: usize,
) -> usize {
    if SUPPRESS_IEEE_THRESHOLDS.with(|flag| flag.get())
        || std::env::var_os("KM_NO_IEEE_THRESHOLDS").is_some()
        || ontology.datatype_rules().next().is_some()
    {
        return 0;
    }
    let functional_roles = functional_roles_closed(ontology);
    let mut plans = Vec::new();
    for part in [Partition::Float32, Partition::Float64] {
        if let Some(plan) = build_width_plan(ontology, part, &functional_roles) {
            if plan.unique_intervals >= min_intervals {
                plans.push(plan);
            }
        }
    }
    if plans.is_empty() {
        return 0;
    }
    let total_intervals: usize = plans.iter().map(|plan| plan.unique_intervals).sum();
    for plan in plans {
        ontology.map_axioms(|ax, out| match ax {
            Axiom::SubClassOf(Concept::Top, Concept::Forall(Role::Name(role), filler))
                if is_data_name(filler) =>
            {
                let rewritten = plan.rewrite_concept(filler);
                if let Concept::And(conjuncts) = rewritten {
                    // Split `⊤ ⊑ ∀p.(T_a ⊓ ¬T_b)` into `⊤ ⊑ ∀p.T_a` and
                    // `⊤ ⊑ ∀p.¬T_b` so `tin.role_ranges` keeps atomic `(p, T_a)`.
                    for conjunct in conjuncts {
                        let c = data_all(Role::Name(role.clone()), conjunct);
                        if c != Concept::Top {
                            out.push(Axiom::SubClassOf(Concept::Top, c));
                        }
                    }
                } else {
                    let c = data_all(Role::Name(role.clone()), rewritten);
                    if c != Concept::Top {
                        out.push(Axiom::SubClassOf(Concept::Top, c));
                    }
                }
            }
            Axiom::SubClassOf(a, b) => {
                out.push(Axiom::SubClassOf(
                    plan.rewrite_concept(a),
                    plan.rewrite_concept(b),
                ));
            }
            Axiom::EquivalentClasses(a, b) => {
                out.push(Axiom::EquivalentClasses(
                    plan.rewrite_concept(a),
                    plan.rewrite_concept(b),
                ));
            }
            Axiom::DisjointClasses(a, b) => {
                out.push(Axiom::DisjointClasses(
                    plan.rewrite_concept(a),
                    plan.rewrite_concept(b),
                ));
            }
            Axiom::ConceptAssertion(c, ind) => {
                out.push(Axiom::ConceptAssertion(plan.rewrite_concept(c), ind.clone()));
            }
            other => out.push(other.clone()),
        });
    }
    total_intervals
}

/// Rewrite IEEE float/double facet intervals in `ontology` into monotone upper
/// thresholds `T_a ⊓ ¬T_b` whenever the width has multiple / bounded intervals
/// that would otherwise expand into disjoint rank cells.
pub(crate) fn rewrite_ontology(ontology: &mut Ontology) -> usize {
    rewrite_ontology_with_min_intervals(ontology, 0)
}

/// Detected monotone upper-threshold chain for one IEEE width `part` in a
/// `__dt__` vocabulary.
#[derive(Clone, Debug)]
pub(super) struct IeeeThresholdChain {
    pub(super) part: Partition,
    pub(super) full: FloatRange,
    /// Sorted by strictly increasing `lo` rank: `(lo_rank, canonical_name, aliases)`.
    pub(super) levels: Vec<(u64, String, Vec<String>)>,
    /// Present `xsd:float` / `xsd:double` full range names (usually 0 or 1).
    pub(super) full_names: Vec<String>,
    /// Topmost concept of the chain (`full_names[0]` if present, else `levels[0].1`).
    pub(super) top_name: String,
    /// Canonical `NaN` value concept name for `part`.
    pub(super) nan_name: String,
    /// Every concept name belonging to this chain (thresholds + aliases + full names).
    pub(super) member_names: BTreeSet<String>,
}

impl IeeeThresholdChain {
    pub(super) fn contains_name(&self, name: &str) -> bool {
        self.member_names.contains(name)
    }

    pub(super) fn top_drange(&self) -> DRange {
        if !self.full_names.is_empty() {
            let full_key = if self.part == Partition::Float32 {
                "__dt__float"
            } else {
                "__dt__double"
            };
            match classify_name(full_key) {
                Some(DtEntry::Range(_, r)) => r,
                _ => DRange::Float(self.full.clone()),
            }
        } else {
            DRange::Float(FloatRange {
                part: self.part,
                lo: self.levels[0].0,
                hi: self.full.hi,
                nan: false,
            })
        }
    }
}

/// Detect whether all non-value IEEE ranges of width `part` in `names` form a
/// monotone upper-threshold chain (`hi == full.hi && !nan` with at least 2
/// distinct `lo` levels, plus optional `FULL`), with no Boolean range wrapping
/// a facet interval of `part`.
pub(super) fn detect_chain(part: Partition, names: &BTreeSet<String>) -> Option<IeeeThresholdChain> {
    let full = FloatRange::full(part);
    let mut by_lo: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    let mut full_names: Vec<String> = Vec::new();
    for name in names {
        if name.starts_with("__dt__val__") {
            continue;
        }
        match classify_name(name) {
            Some(DtEntry::Range(_, DRange::Float(r))) if r.part == part => {
                if r.nan || r.hi != full.hi || r.lo > full.hi {
                    return None;
                }
                by_lo.entry(r.lo).or_default().push(name.clone());
            }
            Some(DtEntry::Range(_, DRange::Named(dt))) if dt.part == part => {
                full_names.push(name.clone());
            }
            Some(DtEntry::Range(
                _,
                DRange::Complement(_) | DRange::Union(_) | DRange::Intersection(_),
            )) => {
                // If a complex Boolean range still mentions a facet interval
                // of `part`, keep the standard cell path.
                match parse_ieee_expr(name, part) {
                    Ok(expr) if expr.has_facet_range() => return None,
                    Err(()) => return None,
                    _ => {}
                }
            }
            _ => {}
        }
    }
    if by_lo.len() < 2 {
        return None;
    }
    let nan_name = canonical_nan_name(part)?;
    let mut levels: Vec<(u64, String, Vec<String>)> = Vec::with_capacity(by_lo.len());
    let mut member_names: BTreeSet<String> = BTreeSet::new();
    for (lo, mut group) in by_lo {
        group.sort();
        let canonical = group.remove(0);
        member_names.insert(canonical.clone());
        for alias in &group {
            member_names.insert(alias.clone());
        }
        levels.push((lo, canonical, group));
    }
    full_names.sort();
    for f in &full_names {
        member_names.insert(f.clone());
    }
    let top_name = full_names
        .first()
        .cloned()
        .unwrap_or_else(|| levels[0].1.clone());
    Some(IeeeThresholdChain {
        part,
        full,
        levels,
        full_names,
        top_name,
        nan_name,
        member_names,
    })
}

/// For each chained IEEE partition in `vocabulary`, compute exact finite covers
/// for any gap `[r_p, r_{p+1})` whose free non-literal capacity is below the
/// required distinct-value bound (`size - literals_in_gap < reach`), and report
/// any exhaustible gap whose size exceeds `max_cover` (fail closed).
pub(crate) fn chain_gap_covers(
    vocabulary: &DataVocabulary,
    data_count_bound: u64,
    has_disjoint_data: bool,
    has_probe_value: bool,
    max_cover: usize,
) -> (Vec<(String, Vec<String>)>, Vec<String>) {
    if vocabulary.ieee_chained_partitions.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let reach: u128 = if has_disjoint_data {
        u128::from(data_count_bound).saturating_add(2 + u128::from(has_probe_value))
    } else {
        u128::from(data_count_bound.max(1)).saturating_add(u128::from(has_probe_value))
    };
    let entries: Vec<DtEntry> = vocabulary
        .names
        .iter()
        .filter_map(|n| classify_name(n))
        .collect();
    let mut raw_values: Vec<&Val> = Vec::new();
    for e in &entries {
        match e {
            DtEntry::Value(_, v) => raw_values.push(v),
            DtEntry::Range(_, r) => collect_range_values(r, &mut raw_values),
        }
    }
    let unique_values = dedup_values(raw_values);

    let mut covers: Vec<(String, Vec<String>)> = Vec::new();
    let mut beyond: Vec<String> = Vec::new();
    for &part in &vocabulary.ieee_chained_partitions {
        let Some(chain) = detect_chain(part, &vocabulary.names) else {
            continue;
        };
        let mut lit_ranks: Vec<u64> = Vec::new();
        for v in &unique_values {
            if let Some((bits, false)) = chain.full.value_bits(v) {
                lit_ranks.push(FloatRange::rank(bits, part));
            }
        }
        lit_ranks.sort_unstable();
        lit_ranks.dedup();
        let m = chain.levels.len();
        for p in 0..m {
            let gap_lo = chain.levels[p].0;
            let gap_hi = if p + 1 < m {
                chain.levels[p + 1].0 - 1
            } else {
                chain.full.hi
            };
            let size = (gap_hi - gap_lo) as u128 + 1;
            let lo_idx = lit_ranks.partition_point(|&r| r < gap_lo);
            let hi_idx = lit_ranks.partition_point(|&r| r <= gap_hi);
            let inside = (hi_idx - lo_idx) as u128;
            let free = size.saturating_sub(inside);
            if free < reach {
                if size <= max_cover as u128 {
                    let mut heads: Vec<String> = Vec::with_capacity(size as usize + 1);
                    if p + 1 < m {
                        heads.push(chain.levels[p + 1].1.clone());
                    }
                    let mut ok = true;
                    for rank in gap_lo..=gap_hi {
                        match canonical_rank_value_name(part, rank) {
                            Some(vname) => heads.push(vname),
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        covers.push((chain.levels[p].1.clone(), heads));
                    } else {
                        beyond.push(chain.levels[p].1.clone());
                    }
                } else {
                    beyond.push(chain.levels[p].1.clone());
                }
            }
        }
    }
    (covers, beyond)
}

/// Exact `O(m)` bridge certificate for a monotone upper-threshold IEEE chain.
///
/// Returns:
/// * `None` when `ranges` do not form a monotone threshold chain (caller falls
///   through to the existing `bridge_ieee_cells_by_atoms` / enumeration paths).
/// * `Some(true)` when every non-literal label closed under the present chain
///   inclusions and covers is guaranteed to have at least `required` fresh
///   non-literal realizing values (or is forced onto a concrete value node by
///   an exact cover clause).
/// * `Some(false)` when `ranges` form a chain but some gap (or `FULL`) lacks
///   both enough free realizing values and an exact cover clause.
pub(crate) fn bridge_ieee_chain_realizable(
    ranges: &[&str],
    inclusion: &dyn Fn(usize, usize) -> bool,
    literals: &[&str],
    required: u128,
    raw_covers: &[(usize, Vec<&str>)],
) -> Option<bool> {
    if ranges.is_empty() {
        return Some(true);
    }
    let intervals: Vec<FloatRange> = ranges
        .iter()
        .map(|name| bridge_ieee_interval(name))
        .collect::<Option<_>>()?;
    let part = intervals[0].part;
    if intervals.iter().any(|r| r.part != part) {
        return None;
    }
    let full = FloatRange::full(part);
    let mut full_indices: Vec<usize> = Vec::new();
    let mut by_lo: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for (idx, r) in intervals.iter().enumerate() {
        if r.nan && r.lo == full.lo && r.hi == full.hi {
            full_indices.push(idx);
        } else if !r.nan && r.hi == full.hi && r.lo <= full.hi {
            by_lo.entry(r.lo).or_default().push(idx);
        } else {
            return None;
        }
    }
    if by_lo.is_empty() {
        return None;
    }
    let levels: Vec<(u64, Vec<usize>)> = by_lo.into_iter().collect();
    // Verify alias mutual inclusions within each level and the Hasse chain
    // between consecutive levels.
    for (_, group) in &levels {
        let rep = group[0];
        for &other in &group[1..] {
            if !inclusion(rep, other) || !inclusion(other, rep) {
                return Some(false);
            }
        }
    }
    for i in 0..levels.len().saturating_sub(1) {
        if !inclusion(levels[i + 1].1[0], levels[i].1[0]) {
            return Some(false);
        }
    }
    // If FULL (`xsd:float` / `xsd:double`) is present, require `T_0 = [-INF, +INF]`
    // with `T_0 ⊑ FULL` and an exact cover `FULL → T_0 ∨ NaN` (so no non-value
    // node can carry FULL without carrying T_0).
    if !full_indices.is_empty() {
        if levels[0].0 != full.lo {
            return Some(false);
        }
        let t0 = levels[0].1[0];
        for &fi in &full_indices {
            if !inclusion(t0, fi) {
                return Some(false);
            }
            let covered = raw_covers.iter().any(|(body, heads)| {
                *body == fi
                    && bridge_exact_ieee_cell_cover(ranges[fi], heads)
                    && heads.iter().all(|h| {
                        h.starts_with("__dt__val__")
                            || levels[0].1.iter().any(|&ti| ranges[ti] == *h)
                    })
            });
            if !covered {
                return Some(false);
            }
        }
    }
    // Collect concrete literal ranks of this width.
    let mut lit_ranks: Vec<u64> = Vec::new();
    for literal in literals {
        let Some(token) = literal.strip_prefix("__dt__val__") else {
            continue;
        };
        let Some((value, _)) = parse_literal(token) else {
            continue;
        };
        if let Some((bits, false)) = full.value_bits(&value) {
            lit_ranks.push(FloatRange::rank(bits, part));
        }
    }
    lit_ranks.sort_unstable();
    lit_ranks.dedup();
    // Check every gap `[r_p, r_{p+1})`: either >= `required` free non-literal
    // values exist in the gap, or a present exact gap cover clause forces every
    // node in `T_p \ T_{p+1}` onto a concrete value node.
    let m = levels.len();
    for p in 0..m {
        let gap_lo = levels[p].0;
        let gap_hi = if p + 1 < m {
            levels[p + 1].0 - 1
        } else {
            full.hi
        };
        let size = (gap_hi - gap_lo) as u128 + 1;
        let lo_idx = lit_ranks.partition_point(|&r| r < gap_lo);
        let hi_idx = lit_ranks.partition_point(|&r| r <= gap_hi);
        let occupied = (hi_idx - lo_idx) as u128;
        let free = size.saturating_sub(occupied);
        if free >= required {
            continue;
        }
        let next_group: &[usize] = if p + 1 < m { &levels[p + 1].1 } else { &[] };
        let gap_covered = levels[p].1.iter().any(|&tp| {
            raw_covers.iter().any(|(body, heads)| {
                *body == tp
                    && bridge_exact_ieee_cell_cover(ranges[tp], heads)
                    && heads.iter().all(|h| {
                        h.starts_with("__dt__val__")
                            || next_group.iter().any(|&tn| ranges[tn] == *h)
                    })
            })
        });
        if !gap_covered {
            if std::env::var_os("KM_BRIDGE_PROGRESS").is_some() {
                eprintln!(
                    "BRIDGE-IEEE-CHAIN: gap p={p} range={} free={free} required={required}",
                    ranges[levels[p].1[0]]
                );
            }
            return Some(false);
        }
    }
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::datatypes::vocabulary;

    #[test]
    fn canonical_threshold_rejects_plus_zero_rank_and_roundtrips_other_cuts() {
        let _test_env = crate::test_env::read();
        for part in [Partition::Float32, Partition::Float64] {
            let full = FloatRange::full(part);
            let sign = FloatRange::sign(part);
            assert!(canonical_threshold_name(part, sign).is_none());
            for rank in [full.lo, sign - 1, sign + 1, full.hi] {
                let name = canonical_threshold_name(part, rank)
                    .unwrap_or_else(|| panic!("expected valid threshold for {part:?} rank {rank}"));
                let Some(DtEntry::Range(_, DRange::Float(r))) = classify_name(&name) else {
                    panic!("expected FloatRange for {name}");
                };
                assert_eq!(r.part, part);
                assert_eq!(r.lo, rank);
                assert_eq!(r.hi, full.hi);
                assert!(!r.nan);
            }
            assert!(canonical_nan_name(part).is_some());
        }
    }

    #[test]
    fn detect_chain_and_gap_covers_handle_point_and_zero_gaps() {
        let _test_env = crate::test_env::read();
        let full = FloatRange::full(Partition::Float32);
        let sign = FloatRange::sign(Partition::Float32);
        let r2 = FloatRange::rank(2.0f32.to_bits() as u64, Partition::Float32);
        let t0 = canonical_threshold_name(Partition::Float32, full.lo).unwrap();
        let tz = canonical_threshold_name(Partition::Float32, sign - 1).unwrap();
        let tp = canonical_threshold_name(Partition::Float32, sign + 1).unwrap();
        let t2 = canonical_threshold_name(Partition::Float32, r2).unwrap();
        let t2n = canonical_threshold_name(Partition::Float32, r2 + 1).unwrap();
        let names: BTreeSet<String> = [
            "__dt__float".to_string(),
            t0.clone(),
            tz.clone(),
            tp.clone(),
            t2.clone(),
            t2n.clone(),
            "__dt__val__\"2.0\"^^xsd:float".to_string(),
        ]
        .into_iter()
        .collect();
        let vocab = vocabulary::expand(&names, None);
        assert!(vocab.ieee_chained_partitions.contains(&Partition::Float32));
        assert!(vocab.names.contains(&canonical_nan_name(Partition::Float32).unwrap()));
        // With data_count_bound = 0 (reach = 1): gap [2.0, next(2.0)) has size 1, inside 1 -> free 0 < 1 -> covered!
        // Gap [-0.0, +0.0] has size 2, inside 0 -> free 2 >= 1 -> no cover needed.
        let (covers, beyond) = chain_gap_covers(&vocab, 0, false, false, 4096);
        assert!(beyond.is_empty());
        assert_eq!(covers.len(), 1);
        assert_eq!(covers[0].0, t2);
        assert!(covers[0].1.contains(&t2n));
        assert!(covers[0].1.iter().any(|h| h.starts_with("__dt__val__")));

        // With data_count_bound = 3 (reach = 3): [-0.0, +0.0] (size 2 < 3) ALSO gets its exact 2-value cover.
        let (covers3, beyond3) = chain_gap_covers(&vocab, 3, false, false, 4096);
        assert!(beyond3.is_empty());
        assert!(covers3.iter().any(|(b, heads)| b == &tz && heads.len() == 3 && heads.contains(&tp)));
    }

    #[test]
    fn bridge_ieee_chain_realizable_accepts_covered_and_rejects_uncovered_gaps() {
        let _test_env = crate::test_env::read();
        let full = FloatRange::full(Partition::Float32);
        let r2 = FloatRange::rank(2.0f32.to_bits() as u64, Partition::Float32);
        let t0 = canonical_threshold_name(Partition::Float32, full.lo).unwrap();
        let t2 = canonical_threshold_name(Partition::Float32, r2).unwrap();
        let t2n = canonical_threshold_name(Partition::Float32, r2 + 1).unwrap();
        let nan = canonical_nan_name(Partition::Float32).unwrap();
        let v2 = canonical_rank_value_name(Partition::Float32, r2).unwrap();
        let ranges = ["__dt__float", t0.as_str(), t2.as_str(), t2n.as_str()];
        // Transitive inclusion: 3 -> 2 -> 1 -> 0
        let inc = |i: usize, j: usize| i > j;
        let full_cover = (0usize, vec![t0.as_str(), nan.as_str()]);
        // Without gap cover for [2.0, next(2.0)) and required = 2 -> must reject!
        assert_eq!(
            bridge_ieee_chain_realizable(&ranges, &inc, &[], 2, &[full_cover.clone()]),
            Some(false)
        );
        // With exact gap cover T_2 -> T_{2+1} v val(2.0) -> must accept!
        let gap_cover = (2usize, vec![t2n.as_str(), v2.as_str()]);
        assert_eq!(
            bridge_ieee_chain_realizable(&ranges, &inc, &[], 2, &[full_cover.clone(), gap_cover.clone()]),
            Some(true)
        );
        // Without FULL -> T_0 v NaN cover -> must reject!
        assert_eq!(
            bridge_ieee_chain_realizable(&ranges, &inc, &[], 1, &[gap_cover]),
            Some(false)
        );
    }

    #[test]
    fn rewrite_concept_preserves_object_quantifiers_when_nested_float_folds_to_top() {
        let _test_env = crate::test_env::read();
        // Two bounded xsd:float intervals trigger WidthPlan on Float32.
        // The nested `Not(Exists(p, empty_float_range))` simplifies to `Top`
        // inside object quantifiers over `:r`. Without the `is_data_name(filler)`
        // guard, `data_some(:r, Top)` would turn `Exists(:r, ...)` into
        // `AtLeast(1, :r, Top)`, violating the OWL 2 DL AST invariant when `:r`
        // is a non-simple (transitive/chain) object property.
        let mut ont = Ontology::new();
        ont.add(Axiom::TransitiveRole("r".into()));
        let r1 = Concept::Name(
            "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"2.0\"^^xsd:float)"
                .into(),
        );
        let r2 = Concept::Name(
            "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"3.0\"^^xsd:float xsd:maxInclusive \"4.0\"^^xsd:float)"
                .into(),
        );
        // Empty float range `(> 2.0, < 1.0)` rewrites to `Bottom`, so
        // `data_some(:p, Bottom)` -> `Bottom`, and `Not(Bottom)` -> `Top`.
        let empty_r = Concept::Name(
            "__dt__c__DatatypeRestriction(xsd:float xsd:minExclusive \"2.0\"^^xsd:float xsd:maxExclusive \"1.0\"^^xsd:float)"
                .into(),
        );
        let folds_to_top = Concept::Not(Box::new(Concept::Exists(
            Role::Name("p".into()),
            Box::new(empty_r.clone()),
        )));
        ont.add(Axiom::SubClassOf(
            Concept::Name("S1".into()),
            Concept::Exists(Role::Name("p".into()), Box::new(r1)),
        ));
        ont.add(Axiom::SubClassOf(
            Concept::Name("S2".into()),
            Concept::Exists(Role::Name("p".into()), Box::new(r2)),
        ));
        ont.add(Axiom::SubClassOf(
            Concept::Name("ObjExists".into()),
            Concept::Exists(Role::Name("r".into()), Box::new(folds_to_top.clone())),
        ));
        ont.add(Axiom::SubClassOf(
            Concept::Name("ObjForall".into()),
            Concept::Forall(Role::Name("r".into()), Box::new(folds_to_top.clone())),
        ));
        ont.add(Axiom::SubClassOf(
            Concept::Name("ObjAtLeast".into()),
            Concept::AtLeast(1, Role::Name("r".into()), Box::new(folds_to_top.clone())),
        ));
        ont.add(Axiom::SubClassOf(
            Concept::Name("ObjAtMost".into()),
            Concept::AtMost(1, Role::Name("r".into()), Box::new(folds_to_top)),
        ));

        rewrite_ontology(&mut ont);

        let find_rhs = |lhs_name: &str| -> &Concept {
            ont.tbox()
                .find_map(|ax| match ax {
                    Axiom::SubClassOf(Concept::Name(n), rhs) if n == lhs_name => Some(rhs),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing axiom for {lhs_name}"))
        };
        assert_eq!(
            find_rhs("ObjExists"),
            &Concept::Exists(Role::Name("r".into()), Box::new(Concept::Top)),
            "ObjectSomeValuesFrom must NOT be converted into AtLeast(1, r, Top)"
        );
        assert_eq!(
            find_rhs("ObjForall"),
            &Concept::Forall(Role::Name("r".into()), Box::new(Concept::Top)),
            "ObjectAllValuesFrom must remain Forall(r, Top)"
        );
        assert_eq!(
            find_rhs("ObjAtLeast"),
            &Concept::AtLeast(1, Role::Name("r".into()), Box::new(Concept::Top)),
            "ObjectMinCardinality must remain AtLeast(1, r, Top)"
        );
        assert_eq!(
            find_rhs("ObjAtMost"),
            &Concept::AtMost(1, Role::Name("r".into()), Box::new(Concept::Top)),
            "ObjectMaxCardinality must remain AtMost(1, r, Top)"
        );
    }

    #[test]
    fn rewrite_ontology_respects_min_intervals_thread_suppression_and_object_top_forall() {
        let _test_env = crate::test_env::read();
        let make_ont = || {
            let mut ont = Ontology::new();
            let r1 = Concept::Name(
                "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"2.0\"^^xsd:float)"
                    .into(),
            );
            let r2 = Concept::Name(
                "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"3.0\"^^xsd:float xsd:maxInclusive \"4.0\"^^xsd:float)"
                    .into(),
            );
            ont.add(Axiom::SubClassOf(
                Concept::Name("S1".into()),
                Concept::Exists(Role::Name("p".into()), Box::new(r1)),
            ));
            ont.add(Axiom::SubClassOf(
                Concept::Name("S2".into()),
                Concept::Exists(Role::Name("p".into()), Box::new(r2)),
            ));
            // Non-data universal range `⊤ ⊑ ∀r.(A ⊓ ¬∃p.empty)` where `r` is an
            // object role must not be routed through `data_all` or dropped.
            let empty_r = Concept::Name(
                "__dt__c__DatatypeRestriction(xsd:float xsd:minExclusive \"2.0\"^^xsd:float xsd:maxExclusive \"1.0\"^^xsd:float)"
                    .into(),
            );
            let obj_filler = Concept::And(BTreeSet::from([
                Concept::Name("A".into()),
                Concept::Not(Box::new(Concept::Exists(
                    Role::Name("p".into()),
                    Box::new(empty_r),
                ))),
            ]));
            ont.add(Axiom::SubClassOf(
                Concept::Top,
                Concept::Forall(Role::Name("r".into()), Box::new(obj_filler)),
            ));
            ont
        };

        let mut ont_suppressed = make_ont();
        let n_sup = with_ieee_thresholds_disabled(|| rewrite_ontology(&mut ont_suppressed));
        assert_eq!(n_sup, 0, "thread-local suppression must skip rewriting");

        let mut ont_min = make_ont();
        let n_min = rewrite_ontology_with_min_intervals(&mut ont_min, CB_BASE_MAX_INTERVALS + 1);
        assert_eq!(n_min, 0, "min_intervals above unique count must skip rewriting");

        let mut ont_rw = make_ont();
        let n_rw = rewrite_ontology(&mut ont_rw);
        assert_eq!(n_rw, 2, "expected 2 unique float intervals rewritten");
        let kept_obj_forall = ont_rw.tbox().any(|ax| {
            matches!(
                ax,
                Axiom::SubClassOf(Concept::Top, Concept::Forall(Role::Name(r), _)) if r == "r"
            )
        });
        assert!(
            kept_obj_forall,
            "object-role `Top ⊑ ∀r.(...)` must be preserved without data_all splitting"
        );
    }
}

