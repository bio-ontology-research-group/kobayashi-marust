//! Exact, semantics-preserving simplification of OWL 2 data-range expressions.
//!
//! Runs in strict mode inside `parse::dt_concept` (after strict OWL 2 DL
//! conformance has already validated the raw source). Every rewrite preserves
//! the exact OWL 2 datatype-map value space of the data range; anything not
//! provably equivalent is left untouched (fail closed).
//!
//! Rewrites performed (bottom-up):
//! * Flatten nested `DataUnionOf` / `DataIntersectionOf`, drop duplicates,
//!   collapse singleton unions/intersections.
//! * Eliminate double complement (`DataComplementOf(DataComplementOf(R)) -> R`)
//!   and De Morgan when every operand is complemented (`¬(¬A ∪ ¬B) -> A ∩ B`,
//!   `¬(¬A ∩ ¬B) -> A ∪ B`).
//! * Identities with top (`rdfs:Literal`) and empty (`⊥`):
//!   `¬⊤ -> ⊥`, `¬⊥ -> ⊤`, `R ∪ ⊤ -> ⊤`, `R ∪ ⊥ -> R`, `R ∩ ⊤ -> R`, `R ∩ ⊥ -> ⊥`,
//!   `R ∪ ¬S -> ⊤` when `S ⊆ R`, `¬A ∪ ¬B -> ⊤` when `A ∩ B = ∅`,
//!   `R ∩ S -> ⊥` when `R ∩ S = ∅` (including `R ∩ ¬S -> ⊥` when `R ⊆ S`).
//! * Full OWL 2 datatype-map lattice containment:
//!   - In `DataUnionOf`: drop any member `A` provably contained in another
//!     member `B` (`dateTimeStamp ⊆ dateTime`, numeric/integer tower, string
//!     chain `language ⊂ NCName ⊂ Name ⊂ NMTOKEN ⊂ token ⊂ normalizedString ⊂
//!     string ⊂ rdf:PlainLiteral`, facet intervals, enumerations, complements).
//!   - In `DataIntersectionOf`: drop any member `B` provably containing another
//!     member `A` (including `R ∩ ¬S -> R` when `R ∩ S = ∅`).
//! * `DataOneOf`: deduplicate equal values; recognize `{true, false} ≡ xsd:boolean`;
//!   merge multiple `DataOneOf` in unions; drop enumerated values already covered
//!   by another union member; filter `DataOneOf` against intersection siblings.
//! * Exact interval folding (self-verified via round-trip parsing):
//!   - Overlapping/adjacent integer, same-stratum dense numeric (`decimal`,
//!     `rational`, `real`), and same-width IEEE (`float`, `double`) unions.
//!   - Intersections of numeric-tower / IEEE ranges into one atomic interval.
//!   - Interval minus half-line complement (`A ∩ ¬B`, e.g. `integer[>=5] ∩ ¬integer[>6]
//!     -> integer[5, 6]`) when `B`'s stratum contains `A`'s stratum (and for IEEE,
//!     when `NaN` cannot leak out of `A \ B`).
//! * Exact shrinking distribution: drop disjoint members of a nested union
//!   inside an intersection (`A ∩ (B ∪ C) -> A ∩ C` when `A ∩ B = ∅`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use super::extent::{data_range_extent, DataExtent};
use super::{
    builtin_datatype_key_abs, datatype_concept_key_abs, div_ceil_rat, div_floor_rat, ieee_lexical,
    integral_interval, parse_literal, range_disjoint, range_from_node, range_subsumed, rat_cmp,
    val_eq, val_in_range, DRange, FloatRange, Node, Parser, Partition, Rat, Val,
};
use crate::frontend::iri::{
    resolve_token, OWL_RATIONAL_IRI, OWL_REAL_IRI, RDFS_LITERAL_IRI, XSD_NS,
};
use crate::frontend::parse::{glue_literal_resolved, serialize_node_resolved};

const MAX_DEPTH: usize = 32;
const EMPTY_CONCEPT: &str =
    "__dt__c__DataComplementOf(<http://www.w3.org/2000/01/rdf-schema#Literal>)";
const TOP_CONCEPT: &str = "__dt__Literal";
const XSD_BOOLEAN_IRI: &str = "http://www.w3.org/2001/XMLSchema#boolean";
const XSD_INTEGER_IRI: &str = "http://www.w3.org/2001/XMLSchema#integer";
const XSD_DECIMAL_IRI: &str = "http://www.w3.org/2001/XMLSchema#decimal";
const XSD_FLOAT_IRI: &str = "http://www.w3.org/2001/XMLSchema#float";
const XSD_DOUBLE_IRI: &str = "http://www.w3.org/2001/XMLSchema#double";

/// Owned, prefix-resolved data-range AST used during simplification.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SimpRange {
    Top,
    Bottom,
    /// Named datatype: `token` is `<abs_iri>` when resolved, or the raw token.
    Named {
        token: String,
        abs_iri: Option<String>,
    },
    /// Non-empty `DataOneOf` with glued, prefix-resolved literals.
    OneOf(Vec<String>),
    /// `DatatypeRestriction(base f1 v1 ...)` with resolved IRIs and glued literals.
    Restriction {
        base: String,
        facets: Vec<(String, String)>,
    },
    /// `DataComplementOf(inner)` where `inner` is never `Top`, `Bottom`, or `Complement`.
    Complement(Box<SimpRange>),
    /// Flattened `DataUnionOf` with at least 2 members.
    Union(Vec<SimpRange>),
    /// Flattened `DataIntersectionOf` with at least 2 members.
    Intersection(Vec<SimpRange>),
    /// Unrecognized / malformed syntax kept verbatim (fail closed).
    Raw(String),
}

/// Simplify a non-atomic data-range `Node` under `prefixes` and return its
/// canonical internal `__dt__` concept name.
pub(crate) fn simplify_to_concept_name(
    node: &Node<'_>,
    prefixes: &BTreeMap<String, String>,
) -> String {
    let simp = from_node(node, prefixes, 0);
    // When the raw expression is already accepted directly as an atomic
    // restriction/interval by the bridge map (e.g., `DatatypeRestriction(...)`
    // or `DataIntersectionOf(DatatypeRestriction(...), ...)`), avoid a purely
    // cosmetic rename to another `Restriction` spelling that only perturbs
    // concept-ID ordering in HT saturation (while still collapsing to `Top`,
    // `Bottom`, `Named`, or singleton `OneOf`).
    if matches!(simp, SimpRange::Restriction { .. }) {
        let raw = format!("__dt__c__{}", serialize_node_resolved(node, prefixes));
        if super::bridge_tbox_atomic_family(&raw).is_some() {
            return raw;
        }
    }
    to_concept_name(&simp)
}

fn named_from_abs(abs: &str) -> SimpRange {
    if abs == RDFS_LITERAL_IRI {
        return SimpRange::Top;
    }
    SimpRange::Named {
        token: format!("<{abs}>"),
        abs_iri: Some(abs.to_string()),
    }
}

fn named_from_xsd(local: &str) -> SimpRange {
    named_from_abs(&format!("{XSD_NS}{local}"))
}

fn to_source_text(range: &SimpRange) -> String {
    match range {
        SimpRange::Top => format!("<{RDFS_LITERAL_IRI}>"),
        SimpRange::Bottom => format!("DataComplementOf(<{RDFS_LITERAL_IRI}>)"),
        SimpRange::Named { token, .. } => token.clone(),
        SimpRange::OneOf(lits) => format!("DataOneOf({})", lits.join(" ")),
        SimpRange::Restriction { base, facets } => {
            let mut out = format!("DatatypeRestriction({base}");
            for (facet, lit) in facets {
                out.push(' ');
                out.push_str(facet);
                out.push(' ');
                out.push_str(lit);
            }
            out.push(')');
            out
        }
        SimpRange::Complement(inner) => format!("DataComplementOf({})", to_source_text(inner)),
        SimpRange::Union(members) => {
            let parts: Vec<String> = members.iter().map(to_source_text).collect();
            format!("DataUnionOf({})", parts.join(" "))
        }
        SimpRange::Intersection(members) => {
            let parts: Vec<String> = members.iter().map(to_source_text).collect();
            format!("DataIntersectionOf({})", parts.join(" "))
        }
        SimpRange::Raw(text) => text.clone(),
    }
}

fn to_concept_name(range: &SimpRange) -> String {
    match range {
        SimpRange::Top => TOP_CONCEPT.to_string(),
        SimpRange::Bottom => EMPTY_CONCEPT.to_string(),
        SimpRange::Named { token, abs_iri } => {
            let key = match abs_iri {
                Some(abs) => datatype_concept_key_abs(abs),
                None => datatype_concept_key_abs(token),
            };
            format!("__dt__{key}")
        }
        other => format!("__dt__c__{}", to_source_text(other)),
    }
}

fn to_drange(range: &SimpRange) -> DRange {
    match range {
        SimpRange::Top => DRange::Top,
        SimpRange::Bottom => DRange::Complement(Box::new(DRange::Top)),
        other => {
            let text = to_source_text(other);
            Parser::new(&text)
                .parse()
                .map(|n| range_from_node(&n))
                .unwrap_or(DRange::Unknown)
        }
    }
}

fn to_extent(range: &SimpRange) -> Option<DataExtent> {
    match range {
        SimpRange::Top => Some(DataExtent::Universal),
        SimpRange::Bottom => Some(DataExtent::Empty),
        other => {
            let text = to_source_text(other);
            Parser::new(&text).parse().ok().and_then(|n| data_range_extent(&n))
        }
    }
}

fn from_node(node: &Node<'_>, prefixes: &BTreeMap<String, String>, depth: usize) -> SimpRange {
    if depth > MAX_DEPTH {
        return SimpRange::Raw(serialize_node_resolved(node, prefixes));
    }
    match node {
        Node::Atom(s) => match resolve_token(s, prefixes) {
            Some(abs) => named_from_abs(abs.as_ref()),
            None => SimpRange::Named {
                token: (*s).to_string(),
                abs_iri: None,
            },
        },
        Node::List("DataComplementOf", args) if args.len() == 1 => {
            let inner = from_node(&args[0], prefixes, depth + 1);
            simplify_complement(inner, depth + 1)
        }
        Node::List("DataUnionOf", args) if !args.is_empty() => {
            let members: Vec<SimpRange> =
                args.iter().map(|a| from_node(a, prefixes, depth + 1)).collect();
            simplify_union(members, depth + 1)
        }
        Node::List("DataIntersectionOf", args) if !args.is_empty() => {
            let members: Vec<SimpRange> =
                args.iter().map(|a| from_node(a, prefixes, depth + 1)).collect();
            simplify_intersection(members, depth + 1)
        }
        Node::List("DataOneOf", args) => {
            let refs: Vec<&Node> = args.iter().collect();
            let mut lits = Vec::new();
            let mut i = 0;
            while i < refs.len() {
                let Some((lit, used)) = glue_literal_resolved(&refs, i, prefixes) else {
                    return SimpRange::Raw(serialize_node_resolved(node, prefixes));
                };
                lits.push(lit);
                i += used;
            }
            simplify_one_of(lits)
        }
        Node::List("DatatypeRestriction", args) => {
            let refs: Vec<&Node> = args.iter().collect();
            let Some(base_tok) = refs.first().and_then(|n| n.as_atom()) else {
                return SimpRange::Raw(serialize_node_resolved(node, prefixes));
            };
            let base = match resolve_token(base_tok, prefixes) {
                Some(abs) => format!("<{abs}>"),
                None => base_tok.to_string(),
            };
            let mut facets = Vec::new();
            let mut i = 1;
            while i < refs.len() {
                let Some(facet_tok) = refs[i].as_atom() else {
                    return SimpRange::Raw(serialize_node_resolved(node, prefixes));
                };
                let facet = match resolve_token(facet_tok, prefixes) {
                    Some(abs) => format!("<{abs}>"),
                    None => facet_tok.to_string(),
                };
                i += 1;
                if i >= refs.len() {
                    return SimpRange::Raw(serialize_node_resolved(node, prefixes));
                }
                let Some((lit, used)) = glue_literal_resolved(&refs, i, prefixes) else {
                    return SimpRange::Raw(serialize_node_resolved(node, prefixes));
                };
                facets.push((facet, lit));
                i += used;
            }
            if facets.is_empty() {
                return from_node(refs[0], prefixes, depth + 1);
            }
            let restr = SimpRange::Restriction { base, facets };
            if matches!(to_drange(&restr), DRange::Lang(ref lang) if lang.is_empty()) {
                return SimpRange::Bottom;
            }
            match to_extent(&restr) {
                Some(DataExtent::Empty) => SimpRange::Bottom,
                Some(DataExtent::Universal) => SimpRange::Top,
                None => restr,
            }
        }
        _ => SimpRange::Raw(serialize_node_resolved(node, prefixes)),
    }
}

fn literal_equal(left: &str, right: &str) -> Option<bool> {
    if left == right {
        return Some(true);
    }
    let (lv, _) = parse_literal(left)?;
    let (rv, _) = parse_literal(right)?;
    val_eq(&lv, &rv)
}

/// Deterministic preference key when collapsing value-equal literals inside
/// `DataOneOf`: prefer bridge-admitted spellings (e.g. `"en"^^xsd:string` over
/// `"en"^^xsd:language`) so forced `ht_bridge` admission is invariant under
/// literal permutation, breaking ties by shorter then lexicographically smaller
/// spelling.
fn one_of_literal_rank(lit: &str) -> (u8, usize, &str) {
    let admitted = super::bridge_tbox_atomic_family(&format!("__dt__val__{lit}")).is_some();
    (if admitted { 0 } else { 1 }, lit.len(), lit)
}

fn simplify_one_of(lits: Vec<String>) -> SimpRange {
    let mut kept: Vec<String> = Vec::with_capacity(lits.len());
    let mut by_key: crate::fxhash::FxHashMap<String, usize> = crate::fxhash::FxHashMap::default();
    let mut by_exact: crate::fxhash::FxHashMap<String, usize> = crate::fxhash::FxHashMap::default();
    let mut opaque_slots: Vec<usize> = Vec::new();
    for lit in lits {
        let parsed_key = parse_literal(&lit).and_then(|(v, _)| super::value_key(&v));
        let existing_idx = if let Some(ref k) = parsed_key {
            by_key.get(k).copied()
        } else if let Some(&idx) = by_exact.get(&lit) {
            Some(idx)
        } else {
            opaque_slots
                .iter()
                .copied()
                .find(|&idx| literal_equal(&kept[idx], &lit) == Some(true))
        };
        if let Some(idx) = existing_idx {
            if one_of_literal_rank(&lit) < one_of_literal_rank(&kept[idx]) {
                kept[idx] = lit;
            }
        } else {
            let idx = kept.len();
            if let Some(k) = parsed_key {
                by_key.insert(k, idx);
            } else {
                by_exact.insert(lit.clone(), idx);
                opaque_slots.push(idx);
            }
            kept.push(lit);
        }
    }
    if kept.is_empty() {
        return SimpRange::Bottom;
    }
    // `{false, true}` is extensionally identical to `xsd:boolean`.
    if kept.len() == 2 {
        let mut saw_true = false;
        let mut saw_false = false;
        for lit in &kept {
            match parse_literal(lit) {
                Some((Val::Bool(true), _)) => saw_true = true,
                Some((Val::Bool(false), _)) => saw_false = true,
                _ => {}
            }
        }
        if saw_true && saw_false {
            return named_from_abs(XSD_BOOLEAN_IRI);
        }
    }
    SimpRange::OneOf(kept)
}

fn simplify_complement(inner: SimpRange, depth: usize) -> SimpRange {
    if depth > MAX_DEPTH {
        return SimpRange::Complement(Box::new(inner));
    }
    match inner {
        SimpRange::Top => SimpRange::Bottom,
        SimpRange::Bottom => SimpRange::Top,
        SimpRange::Complement(x) => *x,
        // De Morgan only when every operand is complemented, strictly eliminating
        // complement layers: `¬(¬A ∪ ¬B) = A ∩ B` and `¬(¬A ∩ ¬B) = A ∪ B`.
        SimpRange::Union(members)
            if members.iter().all(|m| matches!(m, SimpRange::Complement(_))) =>
        {
            let unwrapped: Vec<SimpRange> = members
                .into_iter()
                .map(|m| match m {
                    SimpRange::Complement(x) => *x,
                    _ => unreachable!(),
                })
                .collect();
            simplify_intersection(unwrapped, depth + 1)
        }
        SimpRange::Intersection(members)
            if members.iter().all(|m| matches!(m, SimpRange::Complement(_))) =>
        {
            let unwrapped: Vec<SimpRange> = members
                .into_iter()
                .map(|m| match m {
                    SimpRange::Complement(x) => *x,
                    _ => unreachable!(),
                })
                .collect();
            simplify_union(unwrapped, depth + 1)
        }
        other => match to_extent(&other) {
            Some(DataExtent::Empty) => SimpRange::Top,
            Some(DataExtent::Universal) => SimpRange::Bottom,
            None => SimpRange::Complement(Box::new(other)),
        },
    }
}

/// Provably `left ⊆ right`? `None` = unknown (fail closed).
fn simp_subset(left: &SimpRange, right: &SimpRange, depth: usize) -> Option<bool> {
    if depth > MAX_DEPTH {
        return None;
    }
    if left == right {
        return Some(true);
    }
    if matches!(left, SimpRange::Bottom) || matches!(right, SimpRange::Top) {
        return Some(true);
    }
    if let SimpRange::Complement(y) = right {
        return simp_disjoint(left, y, depth + 1);
    }
    if let (SimpRange::Complement(x), SimpRange::Complement(y)) = (left, right) {
        return simp_subset(y, x, depth + 1);
    }
    if let SimpRange::Union(ms) = left {
        if ms.iter().all(|m| simp_subset(m, right, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    if let SimpRange::Intersection(ms) = right {
        if ms.iter().all(|m| simp_subset(left, m, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    if let SimpRange::Intersection(ms) = left {
        if ms.iter().any(|m| simp_subset(m, right, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    if let SimpRange::Union(ms) = right {
        if ms.iter().any(|m| simp_subset(left, m, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    let dl = to_drange(left);
    let dr = to_drange(right);
    // Exact integer interval check catches e.g. `integer(>0) ⊆ positiveInteger`.
    if let (Some((alo, ahi)), Some((blo, bhi))) = (integral_interval(&dl), integral_interval(&dr)) {
        if let (Some(l), Some(h)) = (alo, ahi) {
            if l > h {
                return Some(true);
            }
        }
        let lo_ok = match (alo, blo) {
            (_, None) => true,
            (Some(a), Some(b)) => a >= b,
            (None, Some(_)) => false,
        };
        let hi_ok = match (ahi, bhi) {
            (_, None) => true,
            (Some(a), Some(b)) => a <= b,
            (None, Some(_)) => false,
        };
        return Some(lo_ok && hi_ok);
    }
    range_subsumed(&dl, &dr)
}

/// Provably `left ∩ right = ∅`? `None` = unknown (fail closed).
fn simp_disjoint(left: &SimpRange, right: &SimpRange, depth: usize) -> Option<bool> {
    if depth > MAX_DEPTH {
        return None;
    }
    if matches!(left, SimpRange::Bottom) || matches!(right, SimpRange::Bottom) {
        return Some(true);
    }
    if let SimpRange::Complement(x) = left {
        if let SimpRange::Complement(y) = right {
            // `¬x ∩ ¬y = ∅` iff `x ∪ y = ⊤`.
            let union = SimpRange::Union(vec![(**x).clone(), (**y).clone()]);
            return (to_extent(&union) == Some(DataExtent::Universal)).then_some(true);
        }
        return simp_subset(right, x, depth + 1);
    }
    if let SimpRange::Complement(y) = right {
        return simp_subset(left, y, depth + 1);
    }
    if let SimpRange::Union(ms) = left {
        if ms.iter().all(|m| simp_disjoint(m, right, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    if let SimpRange::Union(ms) = right {
        if ms.iter().all(|m| simp_disjoint(left, m, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    if let SimpRange::Intersection(ms) = left {
        if ms.iter().any(|m| simp_disjoint(m, right, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    if let SimpRange::Intersection(ms) = right {
        if ms.iter().any(|m| simp_disjoint(left, m, depth + 1) == Some(true)) {
            return Some(true);
        }
    }
    let dl = to_drange(left);
    let dr = to_drange(right);
    if let (Some((alo, ahi)), Some((blo, bhi))) = (integral_interval(&dl), integral_interval(&dr)) {
        if matches!((ahi, blo), (Some(h), Some(l)) if h < l)
            || matches!((bhi, alo), (Some(h), Some(l)) if h < l)
        {
            return Some(true);
        }
    }
    range_disjoint(&dl, &dr)
}

/// Prefer keeping a named datatype over a complex equivalent when two union/intersection
/// members are mutually subsumed (e.g. `xsd:integer` vs `DatatypeRestriction(xsd:integer ...)`).
fn simplicity_rank(r: &SimpRange) -> u8 {
    match r {
        SimpRange::Named { .. } => 0,
        SimpRange::OneOf(_) => 1,
        SimpRange::Restriction { .. } => 2,
        SimpRange::Complement(_) => 3,
        _ => 4,
    }
}

fn simplify_union(raw: Vec<SimpRange>, depth: usize) -> SimpRange {
    if depth > MAX_DEPTH {
        return match raw.len() {
            0 => SimpRange::Bottom,
            1 => raw.into_iter().next().unwrap(),
            _ => SimpRange::Union(raw),
        };
    }
    // 1. Flatten nested unions and drop Bottom; short-circuit on Top.
    let mut flat: Vec<SimpRange> = Vec::with_capacity(raw.len());
    for m in raw {
        match m {
            SimpRange::Top => return SimpRange::Top,
            SimpRange::Bottom => {}
            SimpRange::Union(inner) => flat.extend(inner),
            other => flat.push(other),
        }
    }
    if flat.is_empty() {
        return SimpRange::Bottom;
    }

    // 2. Excluded middle & De Morgan tautology:
    //    `¬x ∪ y = ⊤` when `x ⊆ y`; `¬x ∪ ¬y = ⊤` when `x ∩ y = ∅`.
    for (i, a) in flat.iter().enumerate() {
        if let SimpRange::Complement(x) = a {
            for (j, b) in flat.iter().enumerate() {
                if i == j {
                    continue;
                }
                if simp_subset(x, b, depth + 1) == Some(true) {
                    return SimpRange::Top;
                }
                if let SimpRange::Complement(y) = b {
                    if simp_disjoint(x, y, depth + 1) == Some(true) {
                        return SimpRange::Top;
                    }
                }
            }
        }
    }

    // 3. Merge multiple `DataOneOf` members into one, and drop enumerated values
    //    already contained in another union member.
    let oneof_count = flat.iter().filter(|m| matches!(m, SimpRange::OneOf(_))).count();
    if oneof_count >= 2 {
        let mut combined_lits = Vec::new();
        let mut first_pos = None;
        let mut rebuilt = Vec::with_capacity(flat.len());
        for m in flat {
            match m {
                SimpRange::OneOf(lits) => {
                    if first_pos.is_none() {
                        first_pos = Some(rebuilt.len());
                        rebuilt.push(SimpRange::Bottom); // placeholder
                    }
                    combined_lits.extend(lits);
                }
                other => rebuilt.push(other),
            }
        }
        if let Some(pos) = first_pos {
            rebuilt[pos] = simplify_one_of(combined_lits);
        }
        return simplify_union(rebuilt, depth + 1);
    }

    // Drop any literal in a `DataOneOf` already covered by another union member.
    let mut trimmed_oneof = false;
    for i in 0..flat.len() {
        if let SimpRange::OneOf(lits) = &flat[i] {
            let other_dranges: Vec<DRange> = flat
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != i)
                .map(|(_, m)| to_drange(m))
                .collect();
            let mut survivors = Vec::with_capacity(lits.len());
            for lit in lits {
                let covered = parse_literal(lit).is_some_and(|(v, _)| {
                    other_dranges
                        .iter()
                        .any(|dr| val_in_range(&v, dr) == Some(true))
                });
                if covered {
                    trimmed_oneof = true;
                } else {
                    survivors.push(lit.clone());
                }
            }
            if trimmed_oneof {
                flat[i] = simplify_one_of(survivors);
                return simplify_union(flat, depth + 1);
            }
        }
    }

    // 4. Shrinking absorption on nested intersections:
    //    in `A ∪ (B₁ ∩ … ∩ Bₖ)`, if `A ∪ Bᵢ = ⊤` (i.e. `¬A ⊆ Bᵢ` or `Bᵢ = ¬X` with `X ⊆ A`),
    //    then `Bᵢ` is redundant in the intersection.
    for i in 0..flat.len() {
        if let SimpRange::Intersection(conjuncts) = &flat[i] {
            let mut new_conjuncts = Vec::with_capacity(conjuncts.len());
            let mut dropped_any = false;
            for c in conjuncts {
                let redundant = flat.iter().enumerate().any(|(j, other)| {
                    if i == j {
                        return false;
                    }
                    match (other, c) {
                        (SimpRange::Complement(x), y) | (y, SimpRange::Complement(x)) => {
                            simp_subset(x, y, depth + 1) == Some(true)
                        }
                        _ => false,
                    }
                });
                if redundant {
                    dropped_any = true;
                } else {
                    new_conjuncts.push(c.clone());
                }
            }
            if dropped_any {
                flat[i] = simplify_intersection(new_conjuncts, depth + 1);
                return simplify_union(flat, depth + 1);
            }
        }
    }

    // 5. Drop duplicate and subsumed members (`A ⊆ B` => drop `A`).
    let n = flat.len();
    let mut drop_mask = vec![false; n];
    for i in 0..n {
        if drop_mask[i] {
            continue;
        }
        for j in 0..n {
            if i == j || drop_mask[j] {
                continue;
            }
            if simp_subset(&flat[i], &flat[j], depth + 1) == Some(true) {
                let equiv = simp_subset(&flat[j], &flat[i], depth + 1) == Some(true);
                if !equiv {
                    drop_mask[i] = true;
                    break;
                }
                // Equivalent members: keep the simpler one (tie-break: earlier index).
                let ri = simplicity_rank(&flat[i]);
                let rj = simplicity_rank(&flat[j]);
                if ri > rj || (ri == rj && i > j) {
                    drop_mask[i] = true;
                    break;
                }
            }
        }
    }
    let mut kept: Vec<SimpRange> = flat
        .into_iter()
        .enumerate()
        .filter_map(|(i, m)| (!drop_mask[i]).then_some(m))
        .collect();

    if kept.len() <= 1 {
        return kept.pop().unwrap_or(SimpRange::Bottom);
    }

    // 6. Merge adjacent/overlapping integer, same-stratum dense numeric, or IEEE intervals.
    if let Some(merged) = try_merge_union_intervals(&kept) {
        return simplify_union(merged, depth + 1);
    }

    // 7. Final extent check (e.g. multi-way cover of `rdfs:Literal`).
    let result = SimpRange::Union(kept);
    match to_extent(&result) {
        Some(DataExtent::Universal) => SimpRange::Top,
        Some(DataExtent::Empty) => SimpRange::Bottom,
        None => result,
    }
}

fn simplify_intersection(raw: Vec<SimpRange>, depth: usize) -> SimpRange {
    if depth > MAX_DEPTH {
        return match raw.len() {
            0 => SimpRange::Top,
            1 => raw.into_iter().next().unwrap(),
            _ => SimpRange::Intersection(raw),
        };
    }
    // 1. Flatten nested intersections and drop Top; short-circuit on Bottom.
    let mut flat: Vec<SimpRange> = Vec::with_capacity(raw.len());
    for m in raw {
        match m {
            SimpRange::Bottom => return SimpRange::Bottom,
            SimpRange::Top => {}
            SimpRange::Intersection(inner) => flat.extend(inner),
            other => flat.push(other),
        }
    }
    if flat.is_empty() {
        return SimpRange::Top;
    }

    // 2. Pairwise disjointness -> Bottom.
    for i in 0..flat.len() {
        for j in (i + 1)..flat.len() {
            if simp_disjoint(&flat[i], &flat[j], depth + 1) == Some(true) {
                return SimpRange::Bottom;
            }
        }
    }

    // 3. Shrinking distribution on nested unions:
    //    in `A ∩ (B₁ ∪ … ∪ Bₖ)`, drop any `Bᵢ` disjoint from some sibling `A`.
    for i in 0..flat.len() {
        if let SimpRange::Union(disjuncts) = &flat[i] {
            let mut new_disjuncts = Vec::with_capacity(disjuncts.len());
            let mut dropped_any = false;
            for d in disjuncts {
                let impossible = flat
                    .iter()
                    .enumerate()
                    .any(|(j, other)| i != j && simp_disjoint(other, d, depth + 1) == Some(true));
                if impossible {
                    dropped_any = true;
                } else {
                    new_disjuncts.push(d.clone());
                }
            }
            if dropped_any {
                flat[i] = simplify_union(new_disjuncts, depth + 1);
                return simplify_intersection(flat, depth + 1);
            }
        }
    }

    // 4. Filter `DataOneOf` (and the 2-value `xsd:boolean`) against all sibling members.
    if let Some(bool_idx) = flat.iter().position(|m| {
        matches!(m, SimpRange::Named { abs_iri: Some(iri), .. } if iri == XSD_BOOLEAN_IRI)
    }) {
        if flat.len() >= 2 {
            let other_dranges: Vec<DRange> = flat
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != bool_idx)
                .map(|(_, m)| to_drange(m))
                .collect();
            let eval_bool = |b: bool| -> Option<bool> {
                let v = Val::Bool(b);
                let mut all_true = true;
                for dr in &other_dranges {
                    match val_in_range(&v, dr) {
                        Some(false) => return Some(false),
                        Some(true) => {}
                        None => all_true = false,
                    }
                }
                all_true.then_some(true)
            };
            match (eval_bool(false), eval_bool(true)) {
                (Some(false), Some(false)) => return SimpRange::Bottom,
                (Some(true), Some(false)) => {
                    return SimpRange::OneOf(vec!["\"false\"^^xsd:boolean".to_string()]);
                }
                (Some(false), Some(true)) => {
                    return SimpRange::OneOf(vec!["\"true\"^^xsd:boolean".to_string()]);
                }
                (Some(true), Some(true)) => return named_from_abs(XSD_BOOLEAN_IRI),
                _ => {}
            }
        }
    }
    if let Some(oneof_idx) = flat.iter().position(|m| matches!(m, SimpRange::OneOf(_))) {
        if flat.len() >= 2 {
            let SimpRange::OneOf(lits) = &flat[oneof_idx] else { unreachable!() };
            let other_dranges: Vec<(usize, DRange)> = flat
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != oneof_idx)
                .map(|(j, m)| (j, to_drange(m)))
                .collect();
            let mut survivors = Vec::new();
            let mut all_decided = true;
            let mut dropped_lit = false;
            for lit in lits {
                let Some((v, _)) = parse_literal(lit) else {
                    all_decided = false;
                    survivors.push(lit.clone());
                    continue;
                };
                let mut ruled_out = false;
                for (_, dr) in &other_dranges {
                    match val_in_range(&v, dr) {
                        Some(false) => {
                            ruled_out = true;
                            break;
                        }
                        Some(true) => {}
                        None => all_decided = false,
                    }
                }
                if ruled_out {
                    dropped_lit = true;
                } else {
                    survivors.push(lit.clone());
                }
            }
            if survivors.is_empty() {
                return SimpRange::Bottom;
            }
            if all_decided {
                // Every sibling accepted every surviving literal, so the entire
                // intersection equals `DataOneOf(survivors)`.
                return simplify_one_of(survivors);
            }
            if dropped_lit {
                flat[oneof_idx] = simplify_one_of(survivors);
                return simplify_intersection(flat, depth + 1);
            }
        }
    }

    // 5. Drop duplicate and superset members (`A ⊆ B` => drop `B`).
    let n = flat.len();
    let mut drop_mask = vec![false; n];
    for i in 0..n {
        if drop_mask[i] {
            continue;
        }
        for j in 0..n {
            if i == j || drop_mask[j] {
                continue;
            }
            if simp_subset(&flat[j], &flat[i], depth + 1) == Some(true) {
                let equiv = simp_subset(&flat[i], &flat[j], depth + 1) == Some(true);
                if !equiv {
                    drop_mask[i] = true;
                    break;
                }
                let ri = simplicity_rank(&flat[i]);
                let rj = simplicity_rank(&flat[j]);
                if ri > rj || (ri == rj && i > j) {
                    drop_mask[i] = true;
                    break;
                }
            }
        }
    }
    let mut kept: Vec<SimpRange> = flat
        .into_iter()
        .enumerate()
        .filter_map(|(i, m)| (!drop_mask[i]).then_some(m))
        .collect();

    if kept.len() <= 1 {
        return kept.pop().unwrap_or(SimpRange::Top);
    }

    // 6. Combine numeric-tower / IEEE intervals and interval-minus-complement (`A ∩ ¬B`).
    if let Some(folded) = try_fold_intersection_intervals(&kept) {
        return simplify_intersection(folded, depth + 1);
    }

    // 7. Final extent check (e.g. finite intersection `[1,2] ∩ ¬{1} ∩ ¬{2} = ∅`).
    let result = SimpRange::Intersection(kept);
    match to_extent(&result) {
        Some(DataExtent::Empty) => SimpRange::Bottom,
        Some(DataExtent::Universal) => SimpRange::Top,
        None => result,
    }
}

// ---------------------------------------------------------------------------
// Exact interval extraction, merging, difference, and self-verified emission
// ---------------------------------------------------------------------------

/// Stratum level in the OWL 2 decimal tower: `Z < D < Q < R`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum NumStratum {
    Int = 0,
    Decimal = 1,
    Rational = 2,
    Real = 3,
}

impl NumStratum {
    fn base_iri(self) -> &'static str {
        match self {
            NumStratum::Int => XSD_INTEGER_IRI,
            NumStratum::Decimal => XSD_DECIMAL_IRI,
            NumStratum::Rational => OWL_RATIONAL_IRI,
            NumStratum::Real => OWL_REAL_IRI,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SimpleNumInterval {
    stratum: NumStratum,
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
}

fn extract_num_interval(r: &SimpRange) -> Option<SimpleNumInterval> {
    let dr = to_drange(r);
    match dr {
        DRange::Named(dt)
            if dt.part == Partition::Numeric && !matches!(dt.kind, "float" | "double") =>
        {
            let stratum = if dt.integral {
                NumStratum::Int
            } else {
                match dt.kind {
                    "decimal" => NumStratum::Decimal,
                    "rational" => NumStratum::Rational,
                    "real" => NumStratum::Real,
                    _ => return None,
                }
            };
            Some(SimpleNumInterval {
                stratum,
                lo: dt.min.map(|v| (Rat::from_int(v), true)),
                hi: dt.max.map(|v| (Rat::from_int(v), true)),
            })
        }
        DRange::Num(nr) => {
            let stratum = if nr.integral {
                NumStratum::Int
            } else {
                match nr.base_kind {
                    "decimal" => NumStratum::Decimal,
                    "rational" => NumStratum::Rational,
                    "real" => NumStratum::Real,
                    _ => return None,
                }
            };
            Some(SimpleNumInterval {
                stratum,
                lo: nr.min,
                hi: nr.max,
            })
        }
        // Singleton numeric `DataOneOf(v)` acts as `[v, v]` at `v`'s exact stratum.
        DRange::OneOf(ref vals) if vals.len() == 1 => match vals[0] {
            Val::Num(rv) => {
                let stratum = if rv.is_integer() {
                    NumStratum::Int
                } else if rv.is_decimal() {
                    NumStratum::Decimal
                } else {
                    NumStratum::Rational
                };
                Some(SimpleNumInterval {
                    stratum,
                    lo: Some((rv, true)),
                    hi: Some((rv, true)),
                })
            }
            _ => None,
        },
        _ => None,
    }
}

fn extract_int_interval(r: &SimpRange) -> Option<(Option<i128>, Option<i128>)> {
    let dr = to_drange(r);
    if let Some(iv) = integral_interval(&dr) {
        return Some(iv);
    }
    if let DRange::OneOf(vals) = dr {
        if vals.len() == 1 {
            if let Val::Num(rv) = vals[0] {
                if rv.is_integer() {
                    return Some((Some(rv.num), Some(rv.num)));
                }
            }
        }
    }
    None
}

fn extract_float_interval(r: &SimpRange) -> Option<FloatRange> {
    match to_drange(r) {
        DRange::Float(fr) => Some(fr),
        DRange::Named(dt) if matches!(dt.part, Partition::Float32 | Partition::Float64) => {
            Some(FloatRange::full(dt.part))
        }
        _ => None,
    }
}

fn format_rat_literal(v: &Rat) -> Option<String> {
    if v.is_integer() {
        return Some(format!("\"{}\"^^xsd:integer", v.num));
    }
    if v.is_decimal() {
        let magnitude = v.num.unsigned_abs();
        let denominator = v.den as u128;
        let mut lex = format!(
            "{}{}",
            if v.num < 0 { "-" } else { "" },
            magnitude / denominator
        );
        let mut rem = magnitude % denominator;
        if rem != 0 {
            lex.push('.');
            let mut digits = 0usize;
            while rem != 0 {
                if digits >= 64 {
                    return None;
                }
                rem = rem.checked_mul(10)?;
                lex.push(char::from(b'0' + (rem / denominator) as u8));
                rem %= denominator;
                digits += 1;
            }
        }
        return Some(format!("\"{lex}\"^^xsd:decimal"));
    }
    Some(format!("\"{}/{}\"^^owl:rational", v.num, v.den))
}

fn emit_int_interval(lo: Option<i128>, hi: Option<i128>) -> Option<SimpRange> {
    if let (Some(l), Some(h)) = (lo, hi) {
        if l > h {
            return Some(SimpRange::Bottom);
        }
    }
    // Map exact built-in named integer datatypes cleanly.
    let named = match (lo, hi) {
        (None, None) => Some("integer"),
        (Some(0), None) => Some("nonNegativeInteger"),
        (Some(1), None) => Some("positiveInteger"),
        (None, Some(0)) => Some("nonPositiveInteger"),
        (None, Some(-1)) => Some("negativeInteger"),
        (Some(l), Some(h)) if l == i64::MIN as i128 && h == i64::MAX as i128 => Some("long"),
        (Some(l), Some(h)) if l == i32::MIN as i128 && h == i32::MAX as i128 => Some("int"),
        (Some(l), Some(h)) if l == i16::MIN as i128 && h == i16::MAX as i128 => Some("short"),
        (Some(l), Some(h)) if l == i8::MIN as i128 && h == i8::MAX as i128 => Some("byte"),
        (Some(0), Some(h)) if h == u64::MAX as i128 => Some("unsignedLong"),
        (Some(0), Some(h)) if h == u32::MAX as i128 => Some("unsignedInt"),
        (Some(0), Some(h)) if h == u16::MAX as i128 => Some("unsignedShort"),
        (Some(0), Some(h)) if h == u8::MAX as i128 => Some("unsignedByte"),
        _ => None,
    };
    if let Some(local) = named {
        return Some(named_from_xsd(local));
    }
    let mut facets = Vec::new();
    if let Some(l) = lo {
        facets.push((
            format!("<{XSD_NS}minInclusive>"),
            format!("\"{l}\"^^xsd:integer"),
        ));
    }
    if let Some(h) = hi {
        facets.push((
            format!("<{XSD_NS}maxInclusive>"),
            format!("\"{h}\"^^xsd:integer"),
        ));
    }
    let cand = SimpRange::Restriction {
        base: format!("<{XSD_INTEGER_IRI}>"),
        facets,
    };
    // Self-verify round-trip exactness (matching `emit_num_interval` / `emit_float_interval`).
    (extract_int_interval(&cand) == Some((lo, hi))).then_some(cand)
}

fn tighten_int_bounds(lo: Option<(Rat, bool)>, hi: Option<(Rat, bool)>) -> Option<(Option<i128>, Option<i128>)> {
    let ilo = match lo {
        None => None,
        Some((bound, incl)) => {
            let mut v = div_ceil_rat(&bound)?;
            if !incl && Rat::from_int(v) == bound {
                v = v.checked_add(1)?;
            }
            Some(v)
        }
    };
    let ihi = match hi {
        None => None,
        Some((bound, incl)) => {
            let mut v = div_floor_rat(&bound)?;
            if !incl && Rat::from_int(v) == bound {
                v = v.checked_sub(1)?;
            }
            Some(v)
        }
    };
    Some((ilo, ihi))
}

fn num_interval_empty(iv: &SimpleNumInterval) -> Option<bool> {
    if iv.stratum == NumStratum::Int {
        let (lo, hi) = tighten_int_bounds(iv.lo, iv.hi)?;
        return Some(matches!((lo, hi), (Some(l), Some(h)) if l > h));
    }
    match (&iv.lo, &iv.hi) {
        (Some((l, li)), Some((h, hi))) => match rat_cmp(l, h)? {
            Ordering::Greater => Some(true),
            Ordering::Equal => {
                Some(!(*li && *hi) || (iv.stratum == NumStratum::Decimal && !l.is_decimal()))
            }
            Ordering::Less => Some(false),
        },
        _ => Some(false),
    }
}

fn emit_num_interval(iv: &SimpleNumInterval) -> Option<SimpRange> {
    if num_interval_empty(iv)? {
        return Some(SimpRange::Bottom);
    }
    if iv.stratum == NumStratum::Int {
        let (lo, hi) = tighten_int_bounds(iv.lo, iv.hi)?;
        return emit_int_interval(lo, hi);
    }
    if iv.lo.is_none() && iv.hi.is_none() {
        return Some(named_from_abs(iv.stratum.base_iri()));
    }
    let mut facets = Vec::new();
    if let Some((bound, incl)) = &iv.lo {
        let f = if *incl { "minInclusive" } else { "minExclusive" };
        facets.push((format!("<{XSD_NS}{f}>"), format_rat_literal(bound)?));
    }
    if let Some((bound, incl)) = &iv.hi {
        let f = if *incl { "maxInclusive" } else { "maxExclusive" };
        facets.push((format!("<{XSD_NS}{f}>"), format_rat_literal(bound)?));
    }
    let cand = SimpRange::Restriction {
        base: format!("<{}>", iv.stratum.base_iri()),
        facets,
    };
    // Self-verify round-trip exactness.
    let parsed = extract_num_interval(&cand)?;
    (parsed == *iv).then_some(cand)
}

fn format_ieee_literal(bits: u64, part: Partition) -> String {
    if part == Partition::Float32 {
        let f = f32::from_bits(bits as u32);
        let text = ieee_lexical(f as f64, f.to_string(), format!("{f:e}"));
        format!("\"{text}\"^^xsd:float")
    } else {
        let f = f64::from_bits(bits);
        let text = ieee_lexical(f, f.to_string(), format!("{f:e}"));
        format!("\"{text}\"^^xsd:double")
    }
}

fn emit_float_interval(fr: &FloatRange) -> Option<SimpRange> {
    if fr.empty() {
        return Some(SimpRange::Bottom);
    }
    let full = FloatRange::full(fr.part);
    if fr.lo == full.lo && fr.hi == full.hi && fr.nan {
        return Some(named_from_abs(if fr.part == Partition::Float32 {
            XSD_FLOAT_IRI
        } else {
            XSD_DOUBLE_IRI
        }));
    }
    // `DatatypeRestriction` on float/double excludes `NaN` and treats `-0.0 == +0.0`.
    if fr.nan || fr.lo > fr.hi {
        return None;
    }
    let base_iri = if fr.part == Partition::Float32 {
        XSD_FLOAT_IRI
    } else {
        XSD_DOUBLE_IRI
    };
    let mut facets = Vec::new();
    if fr.lo > full.lo {
        let bits = FloatRange::unrank(fr.lo, fr.part);
        facets.push((
            format!("<{XSD_NS}minInclusive>"),
            format_ieee_literal(bits, fr.part),
        ));
    }
    if fr.hi < full.hi {
        let bits = FloatRange::unrank(fr.hi, fr.part);
        facets.push((
            format!("<{XSD_NS}maxInclusive>"),
            format_ieee_literal(bits, fr.part),
        ));
    }
    if facets.is_empty() {
        // Every finite/infinite value without NaN: `minInclusive "-INF"`.
        let bits = FloatRange::unrank(full.lo, fr.part);
        facets.push((
            format!("<{XSD_NS}minInclusive>"),
            format_ieee_literal(bits, fr.part),
        ));
    }
    let cand = SimpRange::Restriction {
        base: format!("<{base_iri}>"),
        facets,
    };
    // Self-verify round-trip exactness (guarantees `-0.0`/`+0.0` symmetry and bit-exact bounds).
    let parsed = extract_float_interval(&cand)?;
    (parsed.part == fr.part
        && parsed.lo == fr.lo
        && parsed.hi == fr.hi
        && parsed.nan == fr.nan)
        .then_some(cand)
}

fn max_lo(a: Option<(Rat, bool)>, b: Option<(Rat, bool)>) -> Option<Option<(Rat, bool)>> {
    Some(match (a, b) {
        (None, x) | (x, None) => x,
        (Some((va, ia)), Some((vb, ib))) => match rat_cmp(&va, &vb)? {
            Ordering::Less => Some((vb, ib)),
            Ordering::Greater => Some((va, ia)),
            Ordering::Equal => Some((va, ia && ib)),
        },
    })
}

fn min_hi(a: Option<(Rat, bool)>, b: Option<(Rat, bool)>) -> Option<Option<(Rat, bool)>> {
    Some(match (a, b) {
        (None, x) | (x, None) => x,
        (Some((va, ia)), Some((vb, ib))) => match rat_cmp(&va, &vb)? {
            Ordering::Less => Some((va, ia)),
            Ordering::Greater => Some((vb, ib)),
            Ordering::Equal => Some((va, ia && ib)),
        },
    })
}

fn min_lo(a: Option<(Rat, bool)>, b: Option<(Rat, bool)>) -> Option<Option<(Rat, bool)>> {
    Some(match (a, b) {
        (None, _) | (_, None) => None,
        (Some((va, ia)), Some((vb, ib))) => match rat_cmp(&va, &vb)? {
            Ordering::Less => Some((va, ia)),
            Ordering::Greater => Some((vb, ib)),
            Ordering::Equal => Some((va, ia || ib)),
        },
    })
}

fn max_hi(a: Option<(Rat, bool)>, b: Option<(Rat, bool)>) -> Option<Option<(Rat, bool)>> {
    Some(match (a, b) {
        (None, _) | (_, None) => None,
        (Some((va, ia)), Some((vb, ib))) => match rat_cmp(&va, &vb)? {
            Ordering::Less => Some((vb, ib)),
            Ordering::Greater => Some((va, ia)),
            Ordering::Equal => Some((va, ia || ib)),
        },
    })
}

/// Compare two lower bounds: `a <= b` (`a` extends at least as far left as `b`).
fn lo_le(a: Option<(Rat, bool)>, b: Option<(Rat, bool)>) -> Option<bool> {
    Some(match (a, b) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some((va, ia)), Some((vb, ib))) => match rat_cmp(&va, &vb)? {
            Ordering::Less => true,
            Ordering::Greater => false,
            Ordering::Equal => ia || !ib,
        },
    })
}

/// Compare two upper bounds: `a >= b` (`a` extends at least as far right as `b`).
fn hi_ge(a: Option<(Rat, bool)>, b: Option<(Rat, bool)>) -> Option<bool> {
    Some(match (a, b) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some((va, ia)), Some((vb, ib))) => match rat_cmp(&va, &vb)? {
            Ordering::Greater => true,
            Ordering::Less => false,
            Ordering::Equal => ia || !ib,
        },
    })
}

/// Try to merge one pair of adjacent/overlapping intervals in a `DataUnionOf`.
fn try_merge_union_intervals(members: &[SimpRange]) -> Option<Vec<SimpRange>> {
    let n = members.len();
    for i in 0..n {
        for j in (i + 1)..n {
            // 1. Integer intervals (named, facet, or singleton `DataOneOf`).
            if let (Some((alo, ahi)), Some((blo, bhi))) =
                (extract_int_interval(&members[i]), extract_int_interval(&members[j]))
            {
                let a_before_b = match (ahi, blo) {
                    (Some(ah), Some(bl)) => ah.checked_add(1).is_some_and(|next| next < bl),
                    _ => false,
                };
                let b_before_a = match (bhi, alo) {
                    (Some(bh), Some(al)) => bh.checked_add(1).is_some_and(|next| next < al),
                    _ => false,
                };
                if !a_before_b && !b_before_a {
                    let lo = match (alo, blo) {
                        (None, _) | (_, None) => None,
                        (Some(a), Some(b)) => Some(a.min(b)),
                    };
                    let hi = match (ahi, bhi) {
                        (None, _) | (_, None) => None,
                        (Some(a), Some(b)) => Some(a.max(b)),
                    };
                    if let Some(merged) = emit_int_interval(lo, hi) {
                        return Some(replace_pair(members, i, j, merged));
                    }
                }
            }
            // 2. Same-stratum dense numeric intervals (`decimal`, `rational`, `real`).
            if let (Some(a), Some(b)) =
                (extract_num_interval(&members[i]), extract_num_interval(&members[j]))
            {
                if a.stratum == b.stratum && a.stratum != NumStratum::Int {
                    let gap_ab = match (&a.hi, &b.lo) {
                        (Some((ah, ahi)), Some((bl, bli))) => match rat_cmp(ah, bl) {
                            Some(Ordering::Less) => true,
                            Some(Ordering::Equal) => !(*ahi || *bli),
                            _ => false,
                        },
                        _ => false,
                    };
                    let gap_ba = match (&b.hi, &a.lo) {
                        (Some((bh, bhi)), Some((al, ali))) => match rat_cmp(bh, al) {
                            Some(Ordering::Less) => true,
                            Some(Ordering::Equal) => !(*bhi || *ali),
                            _ => false,
                        },
                        _ => false,
                    };
                    if !gap_ab && !gap_ba {
                        if let (Some(lo), Some(hi)) = (min_lo(a.lo, b.lo), max_hi(a.hi, b.hi)) {
                            let iv = SimpleNumInterval {
                                stratum: a.stratum,
                                lo,
                                hi,
                            };
                            if let Some(merged) = emit_num_interval(&iv) {
                                return Some(replace_pair(members, i, j, merged));
                            }
                        }
                    }
                }
            }
            // 3. Same-width IEEE intervals (`float` / `double`).
            if let (Some(a), Some(b)) =
                (extract_float_interval(&members[i]), extract_float_interval(&members[j]))
            {
                if a.part == b.part && !a.empty() && !b.empty() && a.lo <= a.hi && b.lo <= b.hi {
                    let gap_ab = a.hi.checked_add(1).is_some_and(|next| next < b.lo);
                    let gap_ba = b.hi.checked_add(1).is_some_and(|next| next < a.lo);
                    if !gap_ab && !gap_ba {
                        let merged_fr = FloatRange {
                            part: a.part,
                            lo: a.lo.min(b.lo),
                            hi: a.hi.max(b.hi),
                            nan: a.nan || b.nan,
                        };
                        if let Some(merged) = emit_float_interval(&merged_fr) {
                            return Some(replace_pair(members, i, j, merged));
                        }
                    }
                }
            }
        }
    }
    None
}

/// Try to fold one pair in a `DataIntersectionOf`:
/// * Two numeric-tower intervals -> one intersected interval.
/// * Two same-width IEEE intervals -> one intersected interval.
/// * Numeric interval `A` and `Complement(B)` with `B.stratum >= A.stratum`
///   cutting off one tail (or all) of `A` -> tightened interval `A \ B`.
/// * IEEE interval `A` and `Complement(B)` (same width, `!(A.nan && !B.nan)`)
///   cutting off one tail (or all) of `A` -> tightened interval `A \ B`.
fn try_fold_intersection_intervals(members: &[SimpRange]) -> Option<Vec<SimpRange>> {
    let n = members.len();
    for i in 0..n {
        for j in (i + 1)..n {
            // 1. Positive numeric-tower intersection.
            if let (Some(a), Some(b)) =
                (extract_num_interval(&members[i]), extract_num_interval(&members[j]))
            {
                let stratum = a.stratum.min(b.stratum);
                if let (Some(lo), Some(hi)) = (max_lo(a.lo, b.lo), min_hi(a.hi, b.hi)) {
                    let iv = SimpleNumInterval { stratum, lo, hi };
                    if let Some(merged) = emit_num_interval(&iv) {
                        return Some(replace_pair(members, i, j, merged));
                    }
                }
            }
            // 2. Positive same-width IEEE intersection.
            if let (Some(a), Some(b)) =
                (extract_float_interval(&members[i]), extract_float_interval(&members[j]))
            {
                if a.part == b.part {
                    let merged_fr = FloatRange {
                        part: a.part,
                        lo: a.lo.max(b.lo),
                        hi: a.hi.min(b.hi),
                        nan: a.nan && b.nan,
                    };
                    if let Some(merged) = emit_float_interval(&merged_fr) {
                        return Some(replace_pair(members, i, j, merged));
                    }
                }
            }
            // 3. `A ∩ ¬B` (both orientations).
            for (pos_idx, neg_idx) in [(i, j), (j, i)] {
                let SimpRange::Complement(inner) = &members[neg_idx] else { continue };
                if let Some(diff) = try_interval_minus(&members[pos_idx], inner) {
                    return Some(replace_pair(members, i, j, diff));
                }
            }
        }
    }
    None
}

/// Exact set difference `pos \ neg` as a single `SimpRange`, when exact.
fn try_interval_minus(pos: &SimpRange, neg: &SimpRange) -> Option<SimpRange> {
    // A. Numeric tower (`neg.stratum >= pos.stratum` is REQUIRED for soundness!).
    if let (Some(a), Some(b)) = (extract_num_interval(pos), extract_num_interval(neg)) {
        if b.stratum >= a.stratum {
            let covers_left = lo_le(b.lo, a.lo)?;
            let covers_right = hi_ge(b.hi, a.hi)?;
            if covers_left && covers_right {
                return Some(SimpRange::Bottom);
            }
            // Note: for integer `A`, first normalize `A` to closed integer bounds
            // so e.g. `integer[>=5] \ integer[>6]` and `[0, ∞) \ {0}` work cleanly.
            if a.stratum == NumStratum::Int {
                let (alo, ahi) = tighten_int_bounds(a.lo, a.hi)?;
                let (blo, bhi) = tighten_int_bounds(b.lo, b.hi)?;
                if matches!((blo, bhi), (Some(l), Some(h)) if l > h) {
                    return Some(pos.clone());
                }
                let b_covers_l = match (blo, alo) {
                    (None, _) => true,
                    (Some(_), None) => false,
                    (Some(bl), Some(al)) => bl <= al,
                };
                let b_covers_r = match (bhi, ahi) {
                    (None, _) => true,
                    (Some(_), None) => false,
                    (Some(bh), Some(ah)) => bh >= ah,
                };
                if b_covers_l && b_covers_r {
                    return Some(SimpRange::Bottom);
                }
                if b_covers_r {
                    // `B` cuts off upper tail `[bl, ∞)`: new hi is `min(ahi, bl - 1)`.
                    let bl = blo?;
                    let new_hi = bl.checked_sub(1)?;
                    let hi = Some(match ahi {
                        Some(ah) => ah.min(new_hi),
                        None => new_hi,
                    });
                    return emit_int_interval(alo, hi);
                }
                if b_covers_l {
                    // `B` cuts off lower tail `(-∞, bh]`: new lo is `max(alo, bh + 1)`.
                    let bh = bhi?;
                    let new_lo = bh.checked_add(1)?;
                    let lo = Some(match alo {
                        Some(al) => al.max(new_lo),
                        None => new_lo,
                    });
                    return emit_int_interval(lo, ahi);
                }
                return None;
            }
            // Dense numeric (`decimal`, `rational`, `real`):
            if covers_right {
                // `B` cuts off upper tail: new upper bound is negation of `b.lo`.
                let (bl, bl_incl) = b.lo?;
                let new_hi = min_hi(a.hi, Some((bl, !bl_incl)))?;
                let iv = SimpleNumInterval {
                    stratum: a.stratum,
                    lo: a.lo,
                    hi: new_hi,
                };
                return emit_num_interval(&iv);
            }
            if covers_left {
                // `B` cuts off lower tail: new lower bound is negation of `b.hi`.
                let (bh, bh_incl) = b.hi?;
                let new_lo = max_lo(a.lo, Some((bh, !bh_incl)))?;
                let iv = SimpleNumInterval {
                    stratum: a.stratum,
                    lo: new_lo,
                    hi: a.hi,
                };
                return emit_num_interval(&iv);
            }
        }
    }

    // B. IEEE `float` / `double` (same width, and `NaN` must not leak out of `A \ B`).
    if let (Some(a), Some(b)) = (extract_float_interval(pos), extract_float_interval(neg)) {
        if a.part == b.part {
            let rem_nan = a.nan && !b.nan;
            if rem_nan {
                // Remaining set contains `NaN` while proper subset of ranks: cannot be
                // expressed as a single `DatatypeRestriction` (which excludes `NaN`).
                return None;
            }
            if b.empty() || b.lo > b.hi {
                return emit_float_interval(&FloatRange {
                    part: a.part,
                    lo: a.lo,
                    hi: a.hi,
                    nan: false,
                });
            }
            if a.empty() || a.lo > a.hi {
                return Some(SimpRange::Bottom);
            }
            let covers_left = b.lo <= a.lo;
            let covers_right = b.hi >= a.hi;
            if covers_left && covers_right {
                return Some(SimpRange::Bottom);
            }
            if covers_right {
                let new_hi = b.lo.checked_sub(1)?;
                return emit_float_interval(&FloatRange {
                    part: a.part,
                    lo: a.lo,
                    hi: a.hi.min(new_hi),
                    nan: false,
                });
            }
            if covers_left {
                let new_lo = b.hi.checked_add(1)?;
                return emit_float_interval(&FloatRange {
                    part: a.part,
                    lo: a.lo.max(new_lo),
                    hi: a.hi,
                    nan: false,
                });
            }
        }
    }
    None
}

fn replace_pair(members: &[SimpRange], i: usize, j: usize, replacement: SimpRange) -> Vec<SimpRange> {
    let mut out = Vec::with_capacity(members.len() - 1);
    for (idx, m) in members.iter().enumerate() {
        if idx == i {
            out.push(replacement.clone());
        } else if idx != j {
            out.push(m.clone());
        }
    }
    out
}

/// Public helper for tests/callers: check whether `abs_iri` is an OWL 2 built-in datatype.
#[allow(dead_code)]
fn is_builtin(abs_iri: &str) -> bool {
    builtin_datatype_key_abs(abs_iri).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::iri::standard_prefixes;

    fn simp(text: &str) -> String {
        let mut prefixes = standard_prefixes();
        prefixes.insert("ex".to_string(), "http://example.org/dt#".to_string());
        let node = Parser::new(text).parse().expect("parse data range");
        simplify_to_concept_name(&node, &prefixes)
    }

    #[test]
    fn issue13_datetime_union_and_lattice_unions() {
        let _test_env = crate::test_env::read();
        assert_eq!(simp("DataUnionOf(xsd:dateTime xsd:dateTimeStamp)"), "__dt__dateTime");
        assert_eq!(simp("DataUnionOf(xsd:dateTimeStamp xsd:dateTime)"), "__dt__dateTime");
        assert_eq!(simp("DataIntersectionOf(xsd:dateTime xsd:dateTimeStamp)"), "__dt__dateTimeStamp");
        assert_eq!(simp("DataUnionOf(xsd:integer xsd:decimal)"), "__dt__decimal");
        assert_eq!(simp("DataUnionOf(xsd:byte xsd:int xsd:long xsd:integer owl:rational owl:real)"), "__dt__real");
        assert_eq!(simp("DataUnionOf(xsd:unsignedByte xsd:short)"), "__dt__short");
        assert_eq!(simp("DataUnionOf(xsd:language xsd:NCName xsd:Name xsd:NMTOKEN xsd:token xsd:normalizedString xsd:string)"), "__dt__string");
        assert_eq!(simp("DataUnionOf(xsd:string rdf:PlainLiteral)"), "__dt__PlainLiteral");
        assert_eq!(simp("DataUnionOf(xsd:string rdfs:Literal)"), "__dt__Literal");
        // Pairwise disjoint float / double / decimal must NOT collapse!
        assert_eq!(
            simp("DataUnionOf(xsd:decimal xsd:float xsd:integer xsd:long)"),
            "__dt__c__DataUnionOf(<http://www.w3.org/2001/XMLSchema#decimal> <http://www.w3.org/2001/XMLSchema#float>)"
        );
        assert_eq!(simp("DataIntersectionOf(xsd:float xsd:double)"), EMPTY_CONCEPT);
        assert_eq!(simp("DataIntersectionOf(xsd:float xsd:decimal)"), EMPTY_CONCEPT);
        assert_eq!(simp("DataIntersectionOf(xsd:hexBinary xsd:base64Binary)"), EMPTY_CONCEPT);
        assert_eq!(simp("DataIntersectionOf(xsd:string xsd:anyURI)"), EMPTY_CONCEPT);
    }

    #[test]
    fn nested_duplicate_singleton_and_double_complement() {
        let _test_env = crate::test_env::read();
        assert_eq!(simp("DataUnionOf(xsd:integer xsd:integer)"), "__dt__integer");
        assert_eq!(simp("DataUnionOf(ex:Custom ex:Custom)"), "__dt__iri__28_687474703a2f2f6578616d706c652e6f72672f647423437573746f6d");
        assert_eq!(simp("DataUnionOf(DataUnionOf(xsd:dateTimeStamp xsd:dateTime) xsd:dateTime)"), "__dt__dateTime");
        assert_eq!(simp("DataComplementOf(DataComplementOf(xsd:integer))"), "__dt__integer");
        assert_eq!(simp("DataComplementOf(DataComplementOf(ex:Custom))"), "__dt__iri__28_687474703a2f2f6578616d706c652e6f72672f647423437573746f6d");
        assert_eq!(simp("DataUnionOf(xsd:nonNegativeInteger xsd:negativeInteger)"), "__dt__integer");
        assert_eq!(simp("DataUnionOf(xsd:positiveInteger xsd:nonPositiveInteger)"), "__dt__integer");
        assert_eq!(simp("DataIntersectionOf(xsd:integer DataComplementOf(xsd:string))"), "__dt__integer");
        assert_eq!(simp("DataUnionOf(DataComplementOf(xsd:integer) DataComplementOf(xsd:string))"), "__dt__Literal");
    }

    #[test]
    fn adher_intcare_interval_minus_halfline_and_decimal_safety() {
        let _test_env = crate::test_env::read();
        assert_eq!(
            simp(r#"DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "6"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:integer))"#),
            r#"__dt__c__DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#integer> <http://www.w3.org/2001/XMLSchema#minInclusive> "5"^^xsd:integer <http://www.w3.org/2001/XMLSchema#maxInclusive> "6"^^xsd:integer)"#
        );
        assert_eq!(
            simp(r#"DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "12"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer))"#),
            r#"__dt__c__DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#integer> <http://www.w3.org/2001/XMLSchema#minInclusive> "1"^^xsd:integer <http://www.w3.org/2001/XMLSchema#maxInclusive> "11"^^xsd:integer)"#
        );
        // Soundness check: `decimal[>=5] ∩ ¬integer[>6]` MUST NOT drop `7.5`!
        let mixed = simp(r#"DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minInclusive "5"^^xsd:decimal) DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "6"^^xsd:integer)))"#);
        assert!(mixed.starts_with("__dt__c__DataIntersectionOf("), "must not unsafely fold decimal \\ integer: {mixed}");

        // Boundary round-trip checks at `-i128::MAX` and `i128::MIN`.
        let neg_max = -i128::MAX;
        let min_val = i128::MIN;
        let folded_min = simp(&format!(
            r#"DataIntersectionOf(xsd:integer DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "{neg_max}"^^xsd:integer)))"#
        ));
        assert_eq!(
            folded_min,
            format!(r#"__dt__c__DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#integer> <http://www.w3.org/2001/XMLSchema#maxInclusive> "{min_val}"^^xsd:integer)"#)
        );
        assert!(super::super::synthesized_name_valid(&folded_min));

        let unsimplified = simp(&format!(
            r#"DataIntersectionOf(xsd:integer DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive "{min_val}"^^xsd:integer)))"#
        ));
        assert!(
            unsimplified.starts_with("__dt__c__DataIntersectionOf("),
            "i128::MIN - 1 must not fold into an unparseable restriction: {unsimplified}"
        );
    }
}
