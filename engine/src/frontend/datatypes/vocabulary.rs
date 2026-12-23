//! The data vocabulary the relation generator decides, made exact
//! (docs/DATATYPES.md, "Boolean data ranges and ordered cells").
//!
//! The relation generator relates the `__dt__` names of a clause set pairwise
//! and adds covers. That is exact only when every admissible label set of a
//! data node (a set of names closed under the emitted clauses) has a value
//! with exactly those labels. This module supplies the three parts that
//! make it so, and reports every name for which it cannot:
//!
//! 1. *Boolean structure.* `DataIntersectionOf`, `DataUnionOf` and
//!    `DataComplementOf` names get definitional clauses over their operands,
//!    and the operands join the vocabulary and the role groups. A complex
//!    name is then equivalent, in every model of the clauses, to the Boolean
//!    combination of its operand names.
//! 2. *Ordered cells.* In a role group with two or more atomic ranges of the
//!    decimal tower (one of them not integral), of one IEEE width, or of the
//!    dateTime family (one of them a facet interval), the
//!    range endpoints cut the partition into cells (points, open decimal
//!    gaps split into their integers and their non-integers, IEEE rank
//!    segments). Every cell lies inside or outside each range of the group,
//!    and every range is covered by its cells, so every data node with a
//!    range of the partition carries a cell, which fixes its membership in
//!    every range.
//! 3. *The decided fragment.* A name whose structure or value the datatype
//!    map defines but the oracle does not decide (a pattern or length facet
//!    over a base other than `xsd:string`,
//!    an ill-typed literal, an `rdf:XMLLiteral` with markup outside the
//!    canonical fragment, a literal whose membership in a range is
//!    undecided) is reported, and the frontend publishes the input
//!    as not represented (`DROPPED`). Datatypes outside the OWL 2 datatype
//!    map (custom IRIs, `xsd:date`, `xsd:duration`, ...) have no fixed value
//!    space and keep the free abstraction.
use super::{
    builtin_datatype_key, cx, datatype_concept_key, glued_atoms, integral_cell_name,
    parse_literal, range_disjoint, range_from_node, range_of_internal_name, range_subsumed,
    rat_cmp, string_side, string_value, strlang, time_axes, val_in_range, DRange, FloatRange, Node,
    NumRange, Parser, Partition, Rat, Val,
};
use super::time::{self, Axis, TimePoint, TimeRange};
use crate::frontend::clauses::{clause, DLClause};
use std::collections::BTreeSet;

/// Upper bound on the cells of one partition in one role group. A group
/// that needs more is reported (`too many data cells`), not approximated.
const MAX_CELLS: usize = 512;

/// The expanded vocabulary and the clauses that make it exact.
#[derive(Default)]
pub(crate) struct DataVocabulary {
    /// Source names, the operands of their Boolean structure (closed
    /// transitively) and the cells.
    pub(crate) names: BTreeSet<String>,
    /// The role groups with the operands and cells added.
    pub(crate) groups: Option<Vec<BTreeSet<String>>>,
    /// `DataUnionOf` names with their member names (cover `U → ⋁ M`).
    pub(crate) unions: Vec<(String, Vec<String>)>,
    /// `DataComplementOf` names with their operand (excluded middle).
    pub(crate) complements: Vec<(String, String)>,
    /// Names with Boolean structure: their exhaustion and counting are
    /// decided on their operands and cells, not on the name itself.
    pub(crate) boolean: BTreeSet<String>,
    /// Definitional clauses beyond the union covers and excluded middles,
    /// and the cell clauses.
    pub(crate) extra: Vec<DLClause>,
    /// Indices of role groups for which `decimal_cells` emitted a full
    /// decimal-tower cell partition (so `integral_cell_covers` is redundant).
    pub(crate) decimal_celled_groups: BTreeSet<usize>,
    /// IEEE widths (`Float32` / `Float64`) whose ranges form a monotone
    /// upper-threshold chain (no disjoint rank cells emitted).
    pub(crate) ieee_chained_partitions: BTreeSet<Partition>,
    /// Names outside the decided fragment, with the reason.
    pub(crate) undecided: Vec<(&'static str, String)>,
}

/// The `__dt__` name of a data-range node, as the parser names it.
fn operand_name(node: &Node) -> String {
    match node {
        Node::Atom(atom) => format!("__dt__{}", datatype_concept_key(atom)),
        list => format!("__dt__c__{}", crate::frontend::parse::serialize_node(list)),
    }
}

enum Structure {
    Union(Vec<String>),
    Intersection(Vec<String>),
    Complement(String),
}

/// The Boolean structure of a complex range name. An intersection of facet
/// intervals of one base is an atomic interval (`range_from_node` merges
/// it) and has none.
fn structure(name: &str) -> Option<Structure> {
    let text = name.strip_prefix("__dt__c__")?;
    let node = Parser::new(text).parse().ok()?;
    match &node {
        Node::List("DataUnionOf", args) if args.len() >= 2 =>
            Some(Structure::Union(args.iter().map(operand_name).collect())),
        Node::List("DataComplementOf", args) if args.len() == 1 =>
            Some(Structure::Complement(operand_name(&args[0]))),
        Node::List("DataIntersectionOf", args) if args.len() >= 2 => match range_from_node(&node) {
            DRange::Intersection(_) => Some(Structure::Intersection(args.iter().map(operand_name).collect())),
            _ => None,
        },
        _ => None,
    }
}

fn parsed(name: &str) -> Option<DRange> {
    match super::classify_name(name)? {
        super::DtEntry::Range(_, range) => Some(range),
        super::DtEntry::Value(_, value) => Some(DRange::OneOf(vec![value])),
    }
}

/// Datatypes the parser recognises that are not in the OWL 2 datatype map:
/// their value spaces are not fixed, so their names and literals are free.
fn outside_map(key: &str) -> bool {
    matches!(key, "date" | "time" | "gYear" | "gMonth" | "gDay" | "gYearMonth" | "gMonthDay" | "duration")
}

fn literal_status(literal: &str) -> Result<(), &'static str> {
    let Some((value, datatype)) = parse_literal(literal) else {
        return Err("a data literal that does not parse");
    };
    if let Val::Opaque(_) = value {
        let key = datatype.as_deref().and_then(builtin_datatype_key);
        if matches!(key, Some("rdfs:Literal" | "Literal"))
            && crate::frontend::conformance::unknown_datatypes_free()
        {
            return Ok(());
        }
        if key.is_some_and(|key| !outside_map(key)) {
            return Err("a literal of the datatype map outside the decided value fragment");
        }
    }
    Ok(())
}

fn atomic_status(key: &str) -> Result<(), &'static str> {
    if key.starts_with("iri__") {
        return Ok(());
    }
    match range_of_internal_name(key) {
        DRange::Unknown if !outside_map(key) => Err("a datatype of the map outside the decided fragment"),
        _ => Ok(()),
    }
}

fn node_status(node: &Node) -> Result<(), &'static str> {
    match node {
        Node::Atom(atom) => atomic_status(&datatype_concept_key(atom)),
        Node::List("DataIntersectionOf" | "DataUnionOf", args) => args.iter().try_for_each(node_status),
        Node::List("DataComplementOf", args) if args.len() == 1 => node_status(&args[0]),
        Node::List("DataOneOf", args) => match glued_atoms(args) {
            Some(literals) => literals.iter().try_for_each(|literal| literal_status(literal)),
            None => Err("a data enumeration with a non-literal member"),
        },
        Node::List("DatatypeRestriction", args) => {
            let base = args.first().and_then(|arg| arg.as_atom());
            match base.and_then(builtin_datatype_key) {
                None if base.is_some() => Ok(()),
                Some(key) if outside_map(key) => Ok(()),
                _ if matches!(range_from_node(node), DRange::Unknown) =>
                    Err("a facet restriction outside the decided fragment (pattern, length, digits, or a non-numeric base)"),
                _ => Ok(()),
            }
        }
        _ => Err("a data range of unknown shape"),
    }
}

/// Whether `name` is inside the decided fragment (see the module comment).
pub(super) fn name_status(name: &str) -> Result<(), &'static str> {
    if super::is_value_aux_name(name) {
        return Ok(());
    }
    let Some(rest) = name.strip_prefix("__dt__") else { return Ok(()) };
    if matches!(rest, "opaque" | "val" | "val__opaque") {
        return Err("an unparsed data literal or range");
    }
    if let Some(literal) = rest.strip_prefix("val__") {
        return literal_status(literal);
    }
    if let Some(text) = rest.strip_prefix("c__") {
        return match Parser::new(text).parse() {
            Ok(node) => node_status(&node),
            Err(_) => Err("a data range of unknown shape"),
        };
    }
    atomic_status(rest)
}

/// An atomic range of the decided map (not an enumeration).
fn ordered_or_named(range: &DRange) -> bool {
    matches!(range, DRange::Named(_) | DRange::Num(_) | DRange::Float(_) | DRange::Time(_) | DRange::Lang(_))
}

/// Expand `names` (and `groups`) as described in the module comment.
pub(crate) fn expand(names: &BTreeSet<String>, groups: Option<&[BTreeSet<String>]>) -> DataVocabulary {
    let mut out = DataVocabulary::default();
    // 1. Boolean structure, closed transitively over operands.
    let mut all: BTreeSet<String> = names.clone();
    let mut pending: Vec<String> = names.iter().cloned().collect();
    let mut links: Vec<(String, Vec<String>)> = Vec::new();
    let mut intersections: Vec<(String, Vec<String>)> = Vec::new();
    while let Some(name) = pending.pop() {
        let Some(found) = structure(&name) else { continue };
        let operands = match &found {
            Structure::Union(members) | Structure::Intersection(members) => members.clone(),
            Structure::Complement(operand) => vec![operand.clone()],
        };
        for operand in &operands {
            if all.insert(operand.clone()) {
                pending.push(operand.clone());
            }
        }
        match found {
            Structure::Union(members) => out.unions.push((name.clone(), members)),
            Structure::Intersection(members) => intersections.push((name.clone(), members)),
            Structure::Complement(operand) => out.complements.push((name.clone(), operand)),
        }
        out.boolean.insert(name.clone());
        links.push((name, operands));
    }
    out.unions.sort();
    out.complements.sort();
    intersections.sort();
    let mut expanded_groups: Option<Vec<BTreeSet<String>>> = groups.map(|groups| groups.iter().map(|group| {
        let mut group = group.clone();
        loop {
            let before = group.len();
            for (name, operands) in &links {
                if group.contains(name) {
                    group.extend(operands.iter().cloned());
                }
            }
            if group.len() == before {
                break;
            }
        }
        group
    }).collect());
    // Definitional clauses not already emitted by the historical union
    // covers, excluded middles and the oracle's pairwise relations.
    for (union, members) in &out.unions {
        let whole = parsed(union);
        for member in members {
            if matches!(parsed(member), Some(DRange::Top)) {
                out.undecided.push(("rdfs:Literal inside a data union", union.clone()));
            }
            let decided = match (parsed(member), &whole) {
                (Some(m), Some(w)) => range_subsumed(&m, w) == Some(true),
                _ => false,
            };
            if !decided {
                out.extra.push(clause([cx(member)], [cx(union)]));
            }
        }
    }
    for (complement, operand) in &out.complements {
        let operand_range = parsed(operand);
        if matches!(operand_range, Some(DRange::Top)) {
            out.extra.push(clause([cx(complement)], []));
            continue;
        }
        let decided = match (parsed(complement), &operand_range) {
            (Some(c), Some(o)) => range_disjoint(&c, o) == Some(true),
            _ => false,
        };
        if !decided {
            out.extra.push(clause([cx(complement), cx(operand)], []));
        }
    }
    for (intersection, members) in &intersections {
        let mut body = Vec::new();
        for member in members {
            if matches!(parsed(member), Some(DRange::Top)) {
                continue;
            }
            out.extra.push(clause([cx(intersection)], [cx(member)]));
            body.push(cx(member));
        }
        out.extra.push(clause(body, [cx(intersection)]));
    }
    // 3. The decided fragment.
    for name in &all {
        if let Err(reason) = name_status(name) {
            out.undecided.push((reason, name.clone()));
        }
    }
    let atomic: Vec<(String, DRange)> = all.iter()
        .filter_map(|name| parsed(name).filter(ordered_or_named).map(|range| (name.clone(), range)))
        .filter(|(name, _)| !name.starts_with("__dt__val__"))
        .collect();
    for name in all.iter().filter(|name| name.starts_with("__dt__val__")) {
        let Some(super::DtEntry::Value(_, value)) = super::classify_name(name) else { continue };
        if matches!(value, Val::Opaque(_)) {
            continue;
        }
        if let Some((range, _)) = atomic.iter().find(|(range_name, range)|
            !range_name.starts_with("__dt__iri__") && val_in_range(&value, range).is_none()
                && !free_range(range_name))
        {
            out.undecided.push(("a literal with an undecided membership in a data range", format!("{name} in {range}")));
        }
    }
    // 2a. Detect monotone IEEE upper-threshold chains before running
    // cell partitioning: when all non-value ranges of an IEEE width form a
    // chain `T_m ⊂ … ⊂ T_0` (plus optional `FULL`), we emit O(m) Hasse chain
    // clauses + exact small-gap covers instead of O(m) disjoint rank cells and
    // O(m)-wide cell-cover disjunctions.
    for part in [Partition::Float32, Partition::Float64] {
        if let Some(chain) = super::ieee_thresholds::detect_chain(part, &all) {
            let mut chain_extras: Vec<String> = Vec::new();
            if !chain.full_names.is_empty() {
                if chain.levels[0].0 != chain.full.lo {
                    let Some(t0) = super::ieee_thresholds::canonical_threshold_name(part, chain.full.lo) else {
                        continue;
                    };
                    chain_extras.push(t0);
                }
                chain_extras.push(chain.nan_name.clone());
            }
            for extra in &chain_extras {
                all.insert(extra.clone());
            }
            if let Some(groups) = expanded_groups.as_mut() {
                if !chain_extras.is_empty() {
                    for group in groups.iter_mut() {
                        if chain.full_names.iter().any(|f| group.contains(f)) {
                            group.extend(chain_extras.iter().cloned());
                        }
                    }
                }
            }
            out.ieee_chained_partitions.insert(part);
        }
    }
    // 2. Ordered cells, per role group.
    let cell_groups: Vec<BTreeSet<String>> = match &expanded_groups {
        Some(groups) => groups.clone(),
        None => vec![all.clone()],
    };
    let mut seen_cells: BTreeSet<String> = BTreeSet::new();
    let mut added: Vec<(usize, Vec<String>)> = Vec::new();
    for (index, group) in cell_groups.iter().enumerate() {
        let ranges: Vec<(&String, &DRange)> = atomic.iter()
            .filter(|(name, _)| group.contains(name))
            .map(|(name, range)| (name, range))
            .collect();
        let mut group_cells: Vec<String> = Vec::new();
        for partition in [Partition::Numeric, Partition::Float32, Partition::Float64, Partition::Time, Partition::Strings] {
            if out.ieee_chained_partitions.contains(&partition) {
                continue;
            }
            match partition_cells(partition, &ranges) {
                Ok(None) => {}
                Ok(Some(cells)) => {
                    if let Some(bad) = cells.iter().find(|cell| !super::synthesized_name_valid(&cell.name)) {
                        out.undecided.push((
                            "a synthesized data cell outside the decided fragment",
                            bad.name.clone(),
                        ));
                        continue;
                    }
                    if partition == Partition::Numeric {
                        out.decimal_celled_groups.insert(index);
                    }
                    emit_cells(&cells, &ranges, partition, &mut out, &mut seen_cells);
                    group_cells.extend(cells.into_iter().map(|cell| cell.name));
                }
                Err(reason) => out.undecided.push((reason, format!("role group {index}"))),
            }
        }
        if !group_cells.is_empty() {
            added.push((index, group_cells));
        }
    }
    for (index, cells) in added {
        all.extend(cells.iter().cloned());
        if let Some(groups) = expanded_groups.as_mut() {
            groups[index].extend(cells);
        }
    }
    out.names = all;
    out.groups = expanded_groups;
    out
}

/// A range named by a custom datatype IRI (free) or a datatype outside the map.
fn free_range(name: &str) -> bool {
    let rest = name.strip_prefix("__dt__").unwrap_or(name);
    rest.starts_with("iri__") || outside_map(rest)
}

struct Cell {
    name: String,
    /// A value of the cell. Every atomic range of the cell's partition in
    /// the group contains either every value of the cell or none, so the
    /// representative decides the cell's membership (unless `decimal_band` or
    /// `lang` is set).
    rep: Val,
    /// For a non-integer decimal-tower open-gap band `(lo, hi)` at tower
    /// `level` (1 = decimal, 2 = rational, 3 = real): membership in any
    /// numeric range of the group is decided directly by `kind_level >= level`
    /// and interval containment `(lo, hi) ⊆ I_range`.
    decimal_band: Option<(u8, Option<Rat>, Option<Rat>)>,
    /// For a string-language cell: membership in any atomic range of the group
    /// is decided arithmetically via `subset_of` / `disjoint_from` without
    /// materializing a witness string (which could have length >= 10^6).
    lang: Option<std::sync::Arc<strlang::Lang>>,
    /// The cell is a single value (its name is a value concept).
    point: bool,
    /// Number of values (`u128::MAX` = infinite).
    size: u128,
}

fn partition_of(range: &DRange) -> Option<Partition> {
    match range {
        DRange::Named(datatype) => Some(datatype.part),
        DRange::Num(_) => Some(Partition::Numeric),
        DRange::Float(range) => Some(range.part),
        DRange::Time(_) => Some(Partition::Time),
        DRange::Lang(_) => Some(Partition::Strings),
        _ => None,
    }
}

/// `range` belongs to the cells of `partition`. In the temporal partition
/// only the dateTime family has a value space of the map; `xsd:date`,
/// `xsd:time` and the `g*` types are free.
fn in_partition(range: &DRange, partition: Partition) -> bool {
    if partition == Partition::Time {
        return time_axes(range).is_some();
    }
    // `rdf:PlainLiteral` holds every string and the tagged literals, which
    // no other range of the partition holds: it needs no cell.
    if matches!(range, DRange::Named(datatype) if datatype.kind == "PlainLiteral") {
        return false;
    }
    partition_of(range) == Some(partition)
}

fn integral(range: &DRange) -> bool {
    match range {
        DRange::Named(datatype) => datatype.integral,
        DRange::Num(range) => range.integral,
        _ => false,
    }
}

/// The cells of `partition` for the atomic ranges of one group, or `None`
/// when the group needs none: fewer than two ranges of the partition, or (on
/// the decimal tower) only integral ones, which the integral cells of
/// `integral_cell_covers` already decide.
fn partition_cells(partition: Partition, ranges: &[(&String, &DRange)]) -> Result<Option<Vec<Cell>>, &'static str> {
    let members: Vec<&DRange> = ranges.iter().map(|(_, range)| *range)
        .filter(|range| in_partition(range, partition))
        .collect();
    if members.len() < 2 {
        return Ok(None);
    }
    let cells = match partition {
        // The string types alone form a chain with infinite differences.
        Partition::Strings if !members.iter().any(|range| matches!(range, DRange::Lang(_))) => return Ok(None),
        Partition::Strings => string_cells(ranges)?,
        // `xsd:dateTime` and `xsd:dateTimeStamp` alone form a chain with an
        // infinite difference and need no cells.
        Partition::Time if !members.iter().any(|range| matches!(range, DRange::Time(_))) => return Ok(None),
        Partition::Time => time_cells(&members)?,
        Partition::Numeric => {
            // Only integral ranges, or integral ranges next to the unbounded
            // named types `xsd:decimal`, `owl:rational`, `owl:real`: the
            // integral cells of `integral_cell_covers` (or a single integral
            // range with its exhaustion cover) decide the integers; every
            // unbounded named type contains every integer (its inclusion
            // clauses are emitted), the three form a chain, and a node with
            // no integral range is realized by a non-integer of the least
            // named type it carries, which no integral range contains and of
            // which there are infinitely many.
            if members.iter().all(|range| integral(range)
                || matches!(range, DRange::Named(datatype) if datatype.min.is_none() && datatype.max.is_none()))
            {
                return Ok(None);
            }
            decimal_cells(&members)?
        }
        _ => ieee_cells(partition, &members)?,
    };
    // Only cells inside some range of the partition are needed.
    let cells: Vec<Cell> = cells.into_iter()
        .filter(|cell| members.iter().any(|range| cell_member(cell, range) == Some(true)))
        .collect();
    if cells.len() > MAX_CELLS {
        return Err("too many data cells in one role group");
    }
    if laminar_with_large_residues(&members, &cells) {
        return Ok(None);
    }
    Ok(Some(cells))
}

/// A cell no finite set of excluded values and counted successors can
/// exhaust: an infinite band, an unbounded integer interval, or an IEEE
/// segment of at least 2^62 values.
fn large(cell: &Cell) -> bool {
    cell.size >= 1u128 << 62
}

/// Whether the pairwise relation clauses alone already make every label set
/// of the partition realizable, so that the cells add nothing: every two
/// ranges are decided nested or disjoint by the oracle (whose clauses the
/// generator emits), and every range has a large cell outside all ranges
/// strictly inside it. A label set closed under the clauses then holds a
/// least range `R` and no range disjoint from it or strictly inside it, and
/// the large residue of `R` has a value with exactly those labels that
/// avoids every vocabulary value and every sibling's value. A chain of named
/// types (`long ⊂ integer ⊂ decimal`) is the common case; it keeps its
/// clause stream unchanged.
fn laminar_with_large_residues(members: &[&DRange], cells: &[Cell]) -> bool {
    let decided = |a: &DRange, b: &DRange| range_subsumed(a, b) == Some(true);
    for (index, left) in members.iter().enumerate() {
        for right in &members[index + 1..] {
            if !(decided(left, right) || decided(right, left) || range_disjoint(left, right) == Some(true)) {
                return false;
            }
        }
    }
    members.iter().all(|outer| {
        let inner: Vec<&&DRange> = members.iter()
            .filter(|inner| decided(inner, outer) && !decided(outer, inner))
            .collect();
        cells.iter().any(|cell| large(cell) && cell_member(cell, outer) == Some(true)
            && inner.iter().all(|inner| cell_member(cell, inner) == Some(false)))
    })
}

/// Cells of the untagged strings: the non-empty atoms of the Boolean
/// algebra that the languages of the group generate (`strlang::Lang::atoms`).
/// An atom that is one of the ranges keeps that range's name; every other
/// atom is named as the intersection that defines it.
fn string_cells(ranges: &[(&String, &DRange)]) -> Result<Vec<Cell>, &'static str> {
    const UNDECIDED: &str = "a pattern or length facet next to a string datatype whose language is not decided";
    const LARGE: &str = "string languages whose product is too large";
    let mut named: Vec<(&String, std::sync::Arc<strlang::Lang>)> = Vec::new();
    for (name, range) in ranges {
        if !in_partition(range, Partition::Strings) {
            continue;
        }
        match string_side(range) {
            Some((lang, false)) => named.push((name, lang)),
            _ => return Err(UNDECIDED),
        }
    }
    let langs: Vec<&strlang::Lang> = named.iter().map(|(_, lang)| lang.as_ref()).collect();
    // The source text of a range name, as an operand of a cell's name.
    let text = |name: &str| -> Option<String> {
        let rest = name.strip_prefix("__dt__")?;
        Some(match rest.strip_prefix("c__") {
            Some(complex) => complex.to_string(),
            None => format!("xsd:{}", match parsed(name)? { DRange::Named(datatype) => datatype.kind, _ => return None }),
        })
    };
    let mut cells = Vec::new();
    for (inside, atom) in strlang::Lang::atoms(&langs).ok_or(LARGE)? {
        let name = match named.iter().find(|(_, lang)| *lang == atom) {
            Some((name, _)) => (*name).clone(),
            None => {
                // The cell as an intersection: the ranges that hold it, and
                // the complements of those that still meet their common part.
                let holders: Vec<&strlang::Lang> = langs.iter().zip(&inside)
                    .filter(|(_, inside)| **inside).map(|(lang, _)| *lang).collect();
                let common = strlang::Lang::combine(&holders, |v| v.iter().all(|&v| v)).ok_or(LARGE)?;
                let mut operands: Vec<String> = Vec::new();
                for ((member, lang), inside) in named.iter().zip(&inside) {
                    if *inside {
                        operands.push(text(member).ok_or(UNDECIDED)?);
                    } else if common.disjoint_from(lang) != Some(true) {
                        operands.push(format!("DataComplementOf({})", text(member).ok_or(UNDECIDED)?));
                    }
                }
                let name = format!("__dt__c__DataIntersectionOf({})", operands.join(" "));
                // The name must read back as this very cell inside the decided fragment.
                if !super::synthesized_name_valid(&name) {
                    return Err(UNDECIDED);
                }
                match parsed(&name) {
                    Some(DRange::Lang(read)) if read == atom => name,
                    _ => return Err(UNDECIDED),
                }
            }
        };
        let size = atom.size().ok_or(LARGE)?;
        cells.push(Cell {
            name,
            rep: string_value(""),
            decimal_band: None,
            lang: Some(atom),
            point: false,
            size,
        });
    }
    Ok(cells)
}

fn decimal_lexical(value: &Rat) -> Option<String> {
    if value.is_integer() {
        return Some(value.num.to_string());
    }
    // A finite decimal has a denominator 2^a 5^b; scale it to 10^max(a,b).
    let mut den = value.den;
    let (mut twos, mut fives) = (0u32, 0u32);
    while den % 2 == 0 { den /= 2; twos += 1; }
    while den % 5 == 0 { den /= 5; fives += 1; }
    if den != 1 {
        return None;
    }
    let digits = twos.max(fives);
    let scale = 10i128.checked_pow(digits)?;
    let scaled = value.num.checked_mul(scale / value.den)?;
    let negative = scaled < 0;
    let text = scaled.unsigned_abs().to_string();
    let text = if text.len() <= digits as usize {
        format!("{}{}", "0".repeat(digits as usize + 1 - text.len()), text)
    } else {
        text
    };
    let (whole, fraction) = text.split_at(text.len() - digits as usize);
    Some(format!("{}{whole}.{fraction}", if negative { "-" } else { "" }))
}

/// Exact OWL literal spelling of a rational value (`xsd:integer` when
/// integral, `xsd:decimal` when representable within `i128` scale, and
/// `owl:rational` otherwise).
pub(super) fn numeric_literal(value: &Rat) -> String {
    if value.is_integer() {
        format!("\"{}\"^^xsd:integer", value.num)
    } else if let Some(lexical) = decimal_lexical(value) {
        format!("\"{lexical}\"^^xsd:decimal")
    } else {
        format!("\"{}/{}\"^^owl:rational", value.num, value.den)
    }
}

fn numeric_bound_literal(value: &Rat) -> String {
    if let Some(lexical) = decimal_lexical(value) {
        format!("\"{lexical}\"^^xsd:decimal")
    } else {
        format!("\"{}/{}\"^^owl:rational", value.num, value.den)
    }
}

fn numeric_value_name(value: &Rat) -> String {
    format!("__dt__val__{}", numeric_literal(value))
}

/// Value kinds of the decimal tower, by level: integers, decimals,
/// rationals, reals.
fn kind_level(kind: &str, integral: bool) -> u8 {
    if integral {
        return 0;
    }
    match kind {
        "rational" => 2,
        "real" => 3,
        _ => 1,
    }
}

fn kind_base(level: u8) -> &'static str {
    match level {
        0 => "xsd:integer",
        1 => "xsd:decimal",
        2 => "owl:rational",
        _ => "owl:real",
    }
}

/// Cells of the decimal tower: every endpoint is a point, and every open
/// gap between endpoints is split into bands by the value kinds the group
/// distinguishes (integers, decimals, rationals, reals): the band of the
/// lowest present kind, then each present kind minus the one below it.
/// Every non-integer open-gap band has `decimal_band = Some((level, lo, hi))`
/// and is infinite by density of `D\Z`, `Q\D` and `R\Q` in `R`.
fn decimal_cells(members: &[&DRange]) -> Result<Vec<Cell>, &'static str> {
    const OVERFLOW: &str = "a decimal-tower endpoint outside the exact arithmetic";
    let mut cuts: Vec<Rat> = Vec::new();
    let mut levels: BTreeSet<u8> = BTreeSet::new();
    for range in members {
        match range {
            DRange::Named(datatype) => {
                levels.insert(kind_level(datatype.kind, datatype.integral));
                cuts.extend(datatype.min.map(Rat::from_int));
                cuts.extend(datatype.max.map(Rat::from_int));
            }
            DRange::Num(range) => {
                levels.insert(kind_level(range.base_kind, range.integral));
                cuts.extend(range.min.map(|(bound, _)| bound));
                cuts.extend(range.max.map(|(bound, _)| bound));
            }
            _ => {}
        }
    }
    let levels: Vec<u8> = levels.into_iter().collect();
    let mut failed = false;
    cuts.sort_by(|a, b| rat_cmp(a, b).unwrap_or_else(|| { failed = true; std::cmp::Ordering::Equal }));
    if failed {
        return Err(OVERFLOW);
    }
    cuts.dedup();
    let mut cells = Vec::new();
    let gap = |lo: Option<&Rat>, hi: Option<&Rat>, cells: &mut Vec<Cell>| -> Result<(), &'static str> {
        let mut below: Option<u8> = None;
        for &level in &levels {
            if level == 0 {
                let first = match lo { Some(lo) => Some(super::div_floor_rat(lo).and_then(|f| f.checked_add(1)).ok_or(OVERFLOW)?), None => None };
                let last = match hi { Some(hi) => Some(super::div_ceil_rat(hi).and_then(|c| c.checked_sub(1)).ok_or(OVERFLOW)?), None => None };
                if !matches!((first, last), (Some(f), Some(l)) if f > l) {
                    let rep = first.or(last).unwrap_or(0);
                    let size = match (first, last) {
                        (Some(f), Some(l)) => l.abs_diff(f).saturating_add(1),
                        _ => u128::MAX,
                    };
                    let name = integral_cell_name(first, last);
                    if !super::integral_cell_denotes(&name, (first, last)) {
                        return Err(OVERFLOW);
                    }
                    cells.push(Cell { name, rep: Val::Num(Rat::from_int(rep)),
                        decimal_band: None, lang: None, point: first.is_some() && first == last, size });
                }
                below = Some(0);
                continue;
            }
            let mut facets = String::new();
            if let Some(lo) = lo {
                facets.push_str(&format!(" xsd:minExclusive {}", numeric_bound_literal(lo)));
            }
            if let Some(hi) = hi {
                facets.push_str(&format!(" xsd:maxExclusive {}", numeric_bound_literal(hi)));
            }
            let base = kind_base(level);
            let band = if facets.is_empty() { base.to_string() } else { format!("DatatypeRestriction({base}{facets})") };
            let name = match below {
                None if facets.is_empty() => format!("__dt__{}", datatype_concept_key(base)),
                None => format!("__dt__c__{band}"),
                Some(previous) => format!("__dt__c__DataIntersectionOf({band} DataComplementOf({}))", kind_base(previous)),
            };
            let expected_strata = super::strata_through(level)
                & !below.map_or(0, super::strata_through);
            let expected = super::DecimalInterval {
                strata: expected_strata,
                lo: lo.map(|bound| (*bound, false)),
                hi: hi.map(|bound| (*bound, false)),
            };
            if !super::synthesized_name_valid(&name)
                || parsed(&name)
                    .and_then(|range| super::DecimalInterval::from_drange(&range))
                    .as_ref()
                    != Some(&expected)
            {
                return Err(OVERFLOW);
            }
            cells.push(Cell {
                name,
                rep: Val::Num(Rat::from_int(0)),
                decimal_band: Some((level, lo.copied(), hi.copied())),
                lang: None,
                point: false,
                size: u128::MAX,
            });
            below = Some(level);
        }
        Ok(())
    };
    let mut previous: Option<Rat> = None;
    for cut in &cuts {
        gap(previous.as_ref(), Some(cut), &mut cells)?;
        let point_name = numeric_value_name(cut);
        if !super::synthesized_name_valid(&point_name)
            || !matches!(super::classify_name(&point_name), Some(super::DtEntry::Value(_, Val::Num(value))) if value == *cut)
        {
            return Err(OVERFLOW);
        }
        cells.push(Cell { name: point_name, rep: Val::Num(*cut), decimal_band: None, lang: None, point: true, size: 1 });
        previous = Some(*cut);
    }
    gap(previous.as_ref(), None, &mut cells)?;
    Ok(cells)
}

/// Whether the open gap `(lo, hi)` between consecutive cuts lies inside the
/// bounds of `range` (`Some(true)`), outside (`Some(false)`), or straddles an
/// endpoint (`None`).
fn gap_in_num_bounds(lo: Option<&Rat>, hi: Option<&Rat>, range: &NumRange) -> Option<bool> {
    if let Some((b, _)) = &range.min {
        match lo {
            Some(l) if b.le(l)? => {}
            _ => {
                if hi.is_some_and(|h| h.le(b) == Some(true)) {
                    return Some(false);
                }
                return None;
            }
        }
    }
    if let Some((b, _)) = &range.max {
        match hi {
            Some(h) if h.le(b)? => {}
            _ => {
                if lo.is_some_and(|l| b.le(l) == Some(true)) {
                    return Some(false);
                }
                return None;
            }
        }
    }
    Some(true)
}

/// Membership of a whole cell in an atomic range (see `Cell`).
fn cell_member(cell: &Cell, range: &DRange) -> Option<bool> {
    if let Some(atom) = &cell.lang {
        return match range {
            DRange::Top => Some(true),
            DRange::Named(datatype)
                if datatype.part == Partition::Strings && datatype.kind == "PlainLiteral" =>
            {
                Some(true)
            }
            DRange::Named(datatype) if datatype.part != Partition::Strings => Some(false),
            DRange::Num(_) | DRange::Float(_) | DRange::Time(_) => Some(false),
            _ => {
                let (r_lang, _) = string_side(range)?;
                if atom.subset_of(&r_lang) == Some(true) {
                    Some(true)
                } else if atom.disjoint_from(&r_lang) == Some(true) {
                    Some(false)
                } else {
                    None
                }
            }
        };
    }
    match cell.decimal_band {
        None => val_in_range(&cell.rep, range),
        Some((level, lo, hi)) => match range {
            DRange::Top => Some(true),
            DRange::Named(datatype) if datatype.part == Partition::Numeric =>
                Some(kind_level(datatype.kind, datatype.integral) >= level),
            DRange::Num(r) => {
                if kind_level(r.base_kind, r.integral) < level {
                    Some(false)
                } else {
                    gap_in_num_bounds(lo.as_ref(), hi.as_ref(), r)
                }
            }
            DRange::Named(_) | DRange::Float(_) | DRange::Time(_) | DRange::Lang(_) => Some(false),
            _ => None,
        },
    }
}

pub(super) fn ieee_value(part: Partition, bits: u64) -> Val {
    if part == Partition::Float32 { Val::Float32(bits as u32) } else { Val::Float64(bits) }
}

pub(super) fn ieee_lexical(part: Partition, bits: u64) -> String {
    let datatype = if part == Partition::Float32 { "float" } else { "double" };
    let value = if part == Partition::Float32 { f32::from_bits(bits as u32) as f64 } else { f64::from_bits(bits) };
    let text = if value.is_nan() {
        "NaN".to_string()
    } else if value == f64::INFINITY {
        "INF".to_string()
    } else if value == f64::NEG_INFINITY {
        "-INF".to_string()
    } else if part == Partition::Float32 {
        format!("{:e}", f32::from_bits(bits as u32))
    } else {
        format!("{:e}", f64::from_bits(bits))
    };
    format!("\"{text}\"^^xsd:{datatype}")
}

/// Cells of one IEEE width: the rank segments between range endpoints, with
/// both zeros and `NaN` as points of their own.
fn ieee_cells(part: Partition, members: &[&DRange]) -> Result<Vec<Cell>, &'static str> {
    let intervals: Vec<FloatRange> = members.iter().filter_map(|range| match range {
        DRange::Float(range) => Some(range.clone()),
        DRange::Named(datatype) if datatype.part == part => Some(FloatRange::full(part)),
        _ => None,
    }).collect();
    let full = FloatRange::full(part);
    let sign = FloatRange::sign(part) as u128;
    let (start, end) = (full.lo as u128, full.hi as u128 + 1);
    let mut cuts: Vec<u128> = vec![start, end, sign - 1, sign, sign + 1];
    for range in &intervals {
        if range.lo <= range.hi {
            cuts.push(range.lo as u128);
            cuts.push(range.hi as u128 + 1);
        }
    }
    cuts.retain(|&cut| start <= cut && cut <= end);
    cuts.sort_unstable();
    cuts.dedup();
    let mut cells = Vec::new();
    for window in cuts.windows(2) {
        let (from, to) = (window[0], window[1]);
        let first = FloatRange::unrank(from as u64, part);
        if to - from == 1 {
            let name = format!("__dt__val__{}", ieee_lexical(part, first));
            let rep = ieee_value(part, first);
            if !super::synthesized_name_valid(&name)
                || !matches!(super::classify_name(&name), Some(super::DtEntry::Value(_, value)) if value == rep)
            {
                return Err("an IEEE cell that its facet name does not denote exactly");
            }
            cells.push(Cell { name, rep, decimal_band: None, lang: None, point: true, size: 1 });
        } else {
            let last = FloatRange::unrank((to - 1) as u64, part);
            let datatype = if part == Partition::Float32 { "xsd:float" } else { "xsd:double" };
            let name = format!("__dt__c__DatatypeRestriction({datatype} xsd:minInclusive {} xsd:maxInclusive {})",
                ieee_lexical(part, first), ieee_lexical(part, last));
            // The name must denote exactly this segment inside the decided fragment.
            if !super::synthesized_name_valid(&name) {
                return Err("an IEEE cell that its facet name does not denote exactly");
            }
            match parsed(&name) {
                Some(DRange::Float(range)) if range.lo as u128 == from && range.hi as u128 == to - 1 && !range.nan => {}
                _ => return Err("an IEEE cell that its facet name does not denote exactly"),
            }
            cells.push(Cell { name, rep: ieee_value(part, first), decimal_band: None, lang: None, point: false, size: to - from });
        }
    }
    if intervals.iter().any(|range| range.nan) {
        let nan = if part == Partition::Float32 { f32::NAN.to_bits() as u64 } else { f64::NAN.to_bits() };
        let name = format!("__dt__val__{}", ieee_lexical(part, nan));
        let rep = ieee_value(part, nan);
        let nan_matches = match super::classify_name(&name) {
            Some(super::DtEntry::Value(_, Val::Float32(bits))) => part == Partition::Float32 && f32::from_bits(bits).is_nan(),
            Some(super::DtEntry::Value(_, Val::Float64(bits))) => part == Partition::Float64 && f64::from_bits(bits).is_nan(),
            _ => false,
        };
        if !super::synthesized_name_valid(&name) || !nan_matches {
            return Err("an IEEE cell that its facet name does not denote exactly");
        }
        cells.push(Cell { name, rep, decimal_band: None, lang: None, point: true, size: 1 });
    }
    Ok(cells)
}

/// Cells of the dateTime family (docs/DATATYPES.md, "dateTime bounds as
/// ordered cells"). Each axis is cut at every endpoint of the group's
/// ranges on it: a timezoned endpoint is a cell of the 1681 values at that
/// instant (`dateTimeStamp[t, t]`), an untimezoned endpoint is a value; the
/// open gaps between endpoints are infinite cells (the axes are dense). Every
/// range of the group is an interval on each axis whose endpoints are cuts,
/// so it contains every value of a cell or none, and a representative
/// decides the cell. Each name is checked to denote exactly its cell.
fn time_cells(members: &[&DRange]) -> Result<Vec<Cell>, &'static str> {
    const LEXICAL: &str = "a dateTime cell that its facet name does not denote exactly";
    let ranges: Vec<TimeRange> = members.iter().filter_map(|range| time_axes(range)).collect();
    let literal = |p: &TimePoint, zoned: bool| -> Result<String, &'static str> {
        time::lexical(p, zoned).map(|text| format!("\"{text}\"^^xsd:dateTime")).ok_or(LEXICAL)
    };
    let mut cells = Vec::new();
    for zoned in [true, false] {
        let axis_of = |range: &TimeRange| -> Axis { if zoned { range.zoned.clone() } else { range.local.clone() } };
        let mut cuts: Vec<TimePoint> = Vec::new();
        for range in &ranges {
            let axis = axis_of(range);
            if axis.is_empty() {
                continue;
            }
            cuts.extend(axis.min.iter().map(|(p, _)| p.clone()));
            cuts.extend(axis.max.iter().map(|(p, _)| p.clone()));
        }
        cuts.sort();
        cuts.dedup();
        let mut previous: Option<TimePoint> = None;
        let mut bounds: Vec<Option<TimePoint>> = cuts.iter().cloned().map(Some).collect();
        bounds.push(None);
        for cut in bounds {
            // The open gap below `cut`.
            let axis = Axis { present: true, min: previous.clone().map(|p| (p, false)), max: cut.clone().map(|p| (p, false)) };
            if !axis.is_empty() {
                let rep = time::point_between(previous.as_ref(), cut.as_ref()).ok_or(LEXICAL)?;
                let mut facets = String::new();
                if let Some(lo) = &previous {
                    facets.push_str(&format!(" xsd:minExclusive {}", literal(lo, zoned)?));
                }
                if let Some(hi) = &cut {
                    facets.push_str(&format!(" xsd:maxExclusive {}", literal(hi, zoned)?));
                }
                let (name, expected) = if zoned {
                    let name = if facets.is_empty() {
                        format!("__dt__{}", datatype_concept_key("xsd:dateTimeStamp"))
                    } else {
                        format!("__dt__c__DatatypeRestriction(xsd:dateTimeStamp{facets})")
                    };
                    (name, TimeRange { zoned: axis, local: Axis::none() })
                } else {
                    let base = if facets.is_empty() { "xsd:dateTime".to_string() } else { format!("DatatypeRestriction(xsd:dateTime{facets})") };
                    (format!("__dt__c__DataIntersectionOf({base} DataComplementOf(xsd:dateTimeStamp))"),
                        TimeRange { zoned: Axis::none(), local: axis })
                };
                denotes(&name, &expected).then_some(()).ok_or(LEXICAL)?;
                cells.push(Cell { name, rep: Val::DateTime(time::value_at(&rep, zoned)), decimal_band: None, lang: None, point: false, size: u128::MAX });
            }
            let Some(cut) = cut else { break };
            let at = Axis { present: true, min: Some((cut.clone(), true)), max: Some((cut.clone(), true)) };
            let lexical = literal(&cut, zoned)?;
            if zoned {
                let name = format!("__dt__c__DatatypeRestriction(xsd:dateTimeStamp xsd:minInclusive {lexical} xsd:maxInclusive {lexical})");
                denotes(&name, &TimeRange { zoned: at, local: Axis::none() }).then_some(()).ok_or(LEXICAL)?;
                cells.push(Cell { name, rep: Val::DateTime(time::value_at(&cut, true)), decimal_band: None, lang: None, point: false,
                    size: time::VALUES_PER_INSTANT });
            } else {
                let name = format!("__dt__val__{lexical}");
                denotes(&name, &TimeRange { zoned: Axis::none(), local: at }).then_some(()).ok_or(LEXICAL)?;
                cells.push(Cell { name, rep: Val::DateTime(time::value_at(&cut, false)), decimal_band: None, lang: None, point: true, size: 1 });
            }
            previous = Some(cut);
        }
    }
    Ok(cells)
}

/// The name denotes exactly the values of `expected`.
fn denotes(name: &str, expected: &TimeRange) -> bool {
    if !super::synthesized_name_valid(name) {
        return false;
    }
    match super::classify_name(name) {
        Some(super::DtEntry::Range(_, range)) => time_axes(&range)
            .is_some_and(|range| range.subset(expected) && expected.subset(&range)),
        Some(super::DtEntry::Value(_, Val::DateTime(value))) => expected.zoned.is_empty()
            && expected.local.point().is_some_and(|p| time::timeline(&value) == Some((false, p.clone()))),
        _ => false,
    }
}

/// Clauses of the cells of one partition in one group: each cell inside or
/// outside every atomic range of the group, each range of the partition
/// covered by its cells, and distinct cells disjoint.
fn emit_cells(
    cells: &[Cell],
    ranges: &[(&String, &DRange)],
    partition: Partition,
    out: &mut DataVocabulary,
    seen: &mut BTreeSet<String>,
) {
    for cell in cells {
        let fresh = seen.insert(cell.name.clone());
        for (name, range) in ranges {
            if **name == cell.name || !fresh && !in_partition(range, partition) {
                continue;
            }
            match cell_member(cell, range) {
                Some(true) => out.extra.push(clause([cx(&cell.name)], [cx(name)])),
                Some(false) => out.extra.push(clause([cx(&cell.name), cx(name)], [])),
                None => {}
            }
        }
    }
    for (name, range) in ranges {
        if !in_partition(range, partition) {
            continue;
        }
        let heads: Vec<&str> = cells.iter()
            .filter(|cell| cell_member(cell, range) == Some(true))
            .map(|cell| cell.name.as_str())
            .collect();
        if heads == [name.as_str()] {
            continue;
        }
        // A string range that holds every cell and has a large cell of its
        // own needs no cover: a data node with another string range gets a
        // cell from that range's cover, and the cell clauses decide this
        // range on it; a node without one is realized in the large cell,
        // which lies outside every other range and every excluded one.
        if partition == Partition::Strings && heads.len() == cells.len()
            && cells.iter().any(|cell| large(cell) && ranges.iter().all(|(other, range)|
                other == name || !in_partition(range, partition) || cell_member(cell, range) == Some(false)))
        {
            continue;
        }
        out.extra.push(clause([cx(name)], heads.iter().map(|head| cx(head)).collect::<Vec<_>>()));
    }
    for (index, left) in cells.iter().enumerate() {
        for right in &cells[index + 1..] {
            if left.point && right.point {
                continue; // value concepts: separated by the value relations
            }
            out.extra.push(clause([cx(&left.name), cx(&right.name)], []));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(list: &[&str]) -> BTreeSet<String> {
        list.iter().map(|name| name.to_string()).collect()
    }

    #[test]
    fn decimal_lexical_forms() {
        let _test_env = crate::test_env::read();
        assert_eq!(decimal_lexical(&Rat::new(3, 2).unwrap()).as_deref(), Some("1.5"));
        assert_eq!(decimal_lexical(&Rat::new(-1, 8).unwrap()).as_deref(), Some("-0.125"));
        assert_eq!(decimal_lexical(&Rat::from_int(7)).as_deref(), Some("7"));
        assert_eq!(decimal_lexical(&Rat::new(1, 3).unwrap()), None);
    }

    #[test]
    fn intersection_with_complement_has_structure_and_cells() {
        let _test_env = crate::test_env::read();
        let name = "__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer) DataComplementOf(DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"8\"^^xsd:integer)))";
        let vocabulary = expand(&set(&[name]), None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        assert_eq!(vocabulary.complements.len(), 1);
        assert!(vocabulary.boolean.contains(name));
        assert!(vocabulary.names.len() >= 4, "{:?}", vocabulary.names);
    }

    #[test]
    fn helly_cells_split_integers_from_decimals() {
        let _test_env = crate::test_env::read();
        let names = set(&["__dt__integer",
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"1.2\"^^xsd:decimal xsd:maxInclusive \"3\"^^xsd:decimal)",
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"0\"^^xsd:decimal xsd:maxInclusive \"1.8\"^^xsd:decimal)"]);
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        assert!(vocabulary.names.contains("__dt__c__DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minExclusive \"1.2\"^^xsd:decimal xsd:maxExclusive \"1.8\"^^xsd:decimal) DataComplementOf(xsd:integer))"),
            "{:?}", vocabulary.names);
    }

    #[test]
    fn ieee_cells_isolate_shared_endpoints() {
        let _test_env = crate::test_env::read();
        let names = set(&[
            "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"2.0\"^^xsd:float)",
            "__dt__c__DatatypeRestriction(xsd:float xsd:minInclusive \"2.0\"^^xsd:float xsd:maxInclusive \"3.0\"^^xsd:float)"]);
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        assert!(vocabulary.names.contains("__dt__val__\"2e0\"^^xsd:float"), "{:?}", vocabulary.names);
    }

    #[test]
    fn string_languages_are_decided_and_get_cells() {
        let _test_env = crate::test_env::read();
        let pattern = |text: &str| format!("__dt__c__DatatypeRestriction(xsd:string xsd:pattern \"{text}\")");
        let short = "__dt__c__DatatypeRestriction(xsd:string xsd:maxLength \"1\"^^xsd:nonNegativeInteger)".to_string();
        let (ab, bc) = (pattern("a|b|cc"), pattern("b|c"));
        let names: BTreeSet<String> = [ab.clone(), bc.clone(), short.clone(), "__dt__xsd:string".to_string()].into();
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        // Atoms inside some range: {a}, {b}, {c}, {cc}, the other strings of
        // at most one character, and the strings of two or more outside `cc`.
        let cells: Vec<&String> = vocabulary.names.iter().filter(|name| !names.contains(*name)).collect();
        assert_eq!(cells.len(), 6, "{cells:?}");
        for cell in &cells {
            assert!(matches!(parsed(cell), Some(DRange::Lang(_))), "{cell} reads back as a language");
        }
        let sizes: BTreeSet<u128> = cells.iter().map(|cell| super::super::range_size(&parsed(cell).unwrap()).unwrap()).collect();
        assert!(sizes.contains(&1) && sizes.contains(&u128::MAX), "{sizes:?}");
        // `xsd:string` holds every cell and has a large one of its own: no cover.
        let covered: BTreeSet<String> = vocabulary.extra.iter()
            .filter(|clause| clause.head.len() > 1)
            .filter_map(|clause| match &clause.body[..] { [crate::frontend::clauses::Atom::Concept(name, _)] => Some(name.clone()), _ => None })
            .collect();
        assert_eq!(covered, [ab, bc, short].into(), "{:?}", vocabulary.extra);
    }

    #[test]
    fn million_length_string_cells_need_no_witness_allocation() {
        let _test_env = crate::test_env::read();
        let r1 = "__dt__c__DatatypeRestriction(xsd:string xsd:minLength \"1\"^^xsd:integer xsd:maxLength \"1000000\"^^xsd:integer)".to_string();
        let r2 = "__dt__c__DatatypeRestriction(xsd:string xsd:minLength \"1000001\"^^xsd:integer)".to_string();
        let r3 = "__dt__c__DatatypeRestriction(xsd:string xsd:minLength \"500000\"^^xsd:integer xsd:maxLength \"1000000\"^^xsd:integer)".to_string();
        let names: BTreeSet<String> = [r1, r2, r3].into();
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
    }

    #[test]
    fn undecided_facets_and_literals_are_reported() {
        let _test_env = crate::test_env::read();
        let names = set(&["__dt__c__DatatypeRestriction(xsd:token xsd:pattern \"x.*\")",
            "__dt__c__DatatypeRestriction(xsd:dateTime xsd:pattern \"2020.*\")",
            "__dt__val__\"maybe\"^^xsd:boolean",
            "__dt__c__DatatypeRestriction(ex:custom ex:facet \"1\")",
            "__dt__val__\"2020-01-01\"^^xsd:date"]);
        let vocabulary = expand(&names, None);
        let reported: BTreeSet<&str> = vocabulary.undecided.iter().map(|(_, name)| name.as_str()).collect();
        assert_eq!(reported.len(), 3, "{:?}", vocabulary.undecided);
    }

    #[test]
    fn datetime_bounds_are_decided() {
        let _test_env = crate::test_env::read();
        // ore_ont_13077: one untimezoned bound next to xsd:dateTime and values.
        let bound = "__dt__c__DatatypeRestriction(xsd:dateTime xsd:minExclusive \"2004-12-27T06:00:00\"^^xsd:dateTime)";
        let names = set(&["__dt__dateTime", bound, "__dt__val__\"2004-12-27T07:45:00\"^^xsd:dateTime",
            "__dt__val__\"2004-12-27T19:00:00Z\"^^xsd:dateTime"]);
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        assert_eq!(super::super::literal_in_range("\"2004-12-27T07:45:00\"^^xsd:dateTime", bound), Some(true));
        assert_eq!(super::super::literal_in_range("\"2004-12-27T19:00:00Z\"^^xsd:dateTime", bound), Some(false));
        assert_eq!(super::super::literal_in_range("\"2004-12-27T20:00:01Z\"^^xsd:dateTime", bound), Some(true));
    }

    #[test]
    fn overlapping_datetime_bounds_get_cells() {
        let _test_env = crate::test_env::read();
        let names = set(&[
            "__dt__c__DatatypeRestriction(xsd:dateTime xsd:minInclusive \"2020-01-01T00:00:00Z\"^^xsd:dateTime xsd:maxInclusive \"2020-03-01T00:00:00Z\"^^xsd:dateTime)",
            "__dt__c__DatatypeRestriction(xsd:dateTime xsd:minInclusive \"2020-02-01T00:00:00Z\"^^xsd:dateTime)"]);
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        // A timezoned endpoint is the cell of its 1681 values.
        let point = "__dt__c__DatatypeRestriction(xsd:dateTimeStamp xsd:minInclusive \"2020-02-01T00:00:00Z\"^^xsd:dateTime xsd:maxInclusive \"2020-02-01T00:00:00Z\"^^xsd:dateTime)";
        assert!(vocabulary.names.contains(point), "{:?}", vocabulary.names);
        assert_eq!(super::super::data_range_size(point), Some(time::VALUES_PER_INSTANT));
        // An untimezoned gap: the local times strictly between two cuts.
        assert!(vocabulary.names.iter().any(|name| name.contains("DataComplementOf(xsd:dateTimeStamp)")), "{:?}", vocabulary.names);
        // Every cell name denotes its cell (checked in `time_cells`), and
        // the cell relations were emitted.
        assert!(!vocabulary.extra.is_empty());
    }

    #[test]
    fn real_and_rational_facet_intervals_get_exact_cells() {
        let _test_env = crate::test_env::read();
        // STATO/PSDO shape: integer, int <= 5, and owl:real[-1, 1] in one role group.
        let real_unit = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minInclusive \"-1\"^^xsd:integer) DatatypeRestriction(owl:real xsd:maxInclusive \"1\"^^xsd:integer))";
        let int_le5 = "__dt__c__DatatypeRestriction(xsd:int xsd:maxInclusive \"5\"^^xsd:integer)";
        let names = set(&["__dt__integer", int_le5, real_unit]);
        let vocabulary = expand(&names, None);
        assert!(vocabulary.undecided.is_empty(), "{:?}", vocabulary.undecided);
        assert!(vocabulary.decimal_celled_groups.contains(&0));
        let real_band = "__dt__c__DataIntersectionOf(DatatypeRestriction(owl:real xsd:minExclusive \"-1\"^^xsd:decimal xsd:maxExclusive \"1\"^^xsd:decimal) DataComplementOf(xsd:integer))";
        assert!(vocabulary.names.contains(real_band), "{:?}", vocabulary.names);
        assert!(vocabulary.names.contains("__dt__val__\"-1\"^^xsd:integer"));
        assert!(vocabulary.names.contains("__dt__val__\"0\"^^xsd:integer"));
        assert!(vocabulary.names.contains("__dt__val__\"1\"^^xsd:integer"));

        // All four strata together with a non-decimal rational endpoint (1/3).
        let dec_01 = "__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"0\"^^xsd:decimal xsd:maxInclusive \"1\"^^xsd:decimal)";
        let rat_mid = "__dt__c__DatatypeRestriction(owl:rational xsd:minInclusive \"1/3\"^^owl:rational xsd:maxInclusive \"2/3\"^^owl:rational)";
        let real_01 = "__dt__c__DatatypeRestriction(owl:real xsd:minInclusive \"0\"^^xsd:integer xsd:maxInclusive \"1\"^^xsd:integer)";
        let four = set(&["__dt__integer", dec_01, rat_mid, real_01]);
        let voc4 = expand(&four, None);
        assert!(voc4.undecided.is_empty(), "{:?}", voc4.undecided);
        assert!(voc4.names.contains("__dt__val__\"1/3\"^^owl:rational"), "{:?}", voc4.names);
        assert!(voc4.names.iter().any(|n| n.contains("DataComplementOf(xsd:decimal)")), "{:?}", voc4.names);
        assert!(voc4.names.iter().any(|n| n.contains("DataComplementOf(owl:rational)")), "{:?}", voc4.names);
        // 1/3 is excluded from xsd:decimal[0, 1] and included in owl:rational[1/3, 2/3].
        let third = "__dt__val__\"1/3\"^^owl:rational";
        assert!(voc4.extra.iter().any(|c| c.head.is_empty() && c.body.len() == 2
            && c.body.iter().any(|a| matches!(a, crate::frontend::clauses::Atom::Concept(n, _) if n == third))
            && c.body.iter().any(|a| matches!(a, crate::frontend::clauses::Atom::Concept(n, _) if n == dec_01))));
        assert!(voc4.extra.iter().any(|c| matches!(
            (c.body.as_slice(), c.head.as_slice()),
            ([crate::frontend::clauses::Atom::Concept(b, _)], [crate::frontend::clauses::Atom::Concept(h, _)])
                if b == third && h == rat_mid
        )));
    }

    #[test]
    fn decimal_cells_i128_boundaries_roundtrip_or_fail_closed() {
        let _test_env = crate::test_env::read();
        // Cut at `-i128::MAX`: `decimal_cells` synthesizes `<= i128::MIN`, which now parses cleanly.
        let dec_neg_max = format!(
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"{}\"^^xsd:decimal)",
            -i128::MAX
        );
        let voc_ok = expand(&set(&["__dt__integer", &dec_neg_max]), None);
        assert!(voc_ok.undecided.is_empty(), "{:?}", voc_ok.undecided);
        let expected_cell = integral_cell_name(None, Some(i128::MIN));
        assert!(voc_ok.names.contains(&expected_cell), "{:?}", voc_ok.names);
        assert!(super::super::synthesized_name_valid(&expected_cell));

        // Cut at `i128::MIN`: `i128::MIN - 1` overflows -> must fail closed in `undecided`.
        let dec_min = format!(
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:minInclusive \"{}\"^^xsd:decimal)",
            i128::MIN
        );
        let voc_min = expand(&set(&["__dt__integer", &dec_min]), None);
        assert!(!voc_min.undecided.is_empty(), "expected overflow undecided at i128::MIN");

        // Cut at `+i128::MAX`: `i128::MAX + 1` overflows -> must fail closed in `undecided`.
        let dec_max = format!(
            "__dt__c__DatatypeRestriction(xsd:decimal xsd:maxInclusive \"{}\"^^xsd:decimal)",
            i128::MAX
        );
        let voc_max = expand(&set(&["__dt__integer", &dec_max]), None);
        assert!(!voc_max.undecided.is_empty(), "expected overflow undecided at +i128::MAX");
    }
}
