//! Functional-syntax node -> SROIQ AST (`cls`, `role_cls`, `_dt_concept`,
//! `add_axiom`) plus the streaming document walk (`for_each_ontology_child`).
//!
//! Direct port of the corresponding `frontend.py` functions, reworked to
//! stream: each child of the top-level `Ontology(...)` node is parsed, handed
//! to the caller, and dropped, so the whole-document AST is never resident
//! (it used to be built in full AND deep-cloned for the rbox/declared scans,
//! which dominated peak memory on 500 MB ontologies).

use std::collections::BTreeMap;

use smallvec::SmallVec;

use super::iri::IriRegistry;
use super::sexpr::{Node, Parser};
use super::syntax::{data_all, data_at_least, data_at_most, data_some, mk_and, mk_or, Axiom, Concept, Ontology, Role, RuleAtom, RuleTerm, RuleDataTerm};

/// Out-of-fragment marker (port of `OutOfFragment`).
#[derive(Debug)]
pub struct OutOfFragment(pub String);

/// Operand `i` of a constructor or axiom. The streaming walker checks every
/// operand count first ([`check_operands`]); this keeps a node built some
/// other way from indexing past its operands.
fn arg<T>(args: &[T], i: usize) -> Result<&T, OutOfFragment> {
    args.get(i)
        .ok_or_else(|| OutOfFragment(format!("parse error: missing operand {}", i + 1)))
}

/// Operand `i` of an axiom's annotation-free operand list.
fn op<'n, 'a>(args: &[&'n Node<'a>], i: usize) -> Result<&'n Node<'a>, OutOfFragment> {
    arg(args, i).copied()
}

/// Which operands of a constructor or axiom must be single tokens (named
/// entities, anonymous individuals, numbers or literals) rather than nested
/// expressions.
#[derive(Clone, Copy)]
enum Atoms {
    /// No constraint.
    Any,
    /// Every operand.
    All,
    /// The operands with these indices.
    At(&'static [usize]),
    /// Every operand except the last (`DataSomeValuesFrom(p1 .. pn D)`).
    AllButLast,
}

/// Operand counts of the OWL 2 functional syntax (FSS sections 6 to 11, and
/// the DL-safe SWRL atoms): `(min, max, atoms)` for a head, `None` for a
/// head this check does not know. Axiom annotations are not operands, and a
/// literal split by the tokenizer into `"lex"` and `^^dt` / `@lang` counts
/// once.
fn operand_spec(head: &str) -> Option<(usize, usize, Atoms)> {
    const N: usize = usize::MAX;
    Some(match head {
        // Class expressions (FSS 8.1 to 8.5).
        "ObjectIntersectionOf" | "ObjectUnionOf" => (2, N, Atoms::Any),
        "ObjectComplementOf" => (1, 1, Atoms::Any),
        "ObjectOneOf" => (1, N, Atoms::All),
        "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" => (2, 2, Atoms::Any),
        "ObjectHasValue" => (2, 2, Atoms::At(&[1])),
        "ObjectHasSelf" => (1, 1, Atoms::Any),
        "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" => {
            (2, 3, Atoms::At(&[0]))
        }
        "DataSomeValuesFrom" | "DataAllValuesFrom" => (2, N, Atoms::AllButLast),
        "DataHasValue" => (2, 2, Atoms::All),
        "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
            (2, 3, Atoms::At(&[0, 1]))
        }
        // Property expressions (FSS 6.1): only a named property is inverted.
        "ObjectInverseOf" => (1, 1, Atoms::All),
        "ObjectPropertyChain" => (2, N, Atoms::Any),
        // Data ranges (FSS 7).
        "DataIntersectionOf" | "DataUnionOf" => (2, N, Atoms::Any),
        "DataComplementOf" => (1, 1, Atoms::Any),
        "DataOneOf" => (1, N, Atoms::All),
        "DatatypeRestriction" => (3, N, Atoms::All),
        // Class axioms (FSS 9.1).
        "SubClassOf" => (2, 2, Atoms::Any),
        "EquivalentClasses" | "DisjointClasses" => (2, N, Atoms::Any),
        "DisjointUnion" => (3, N, Atoms::At(&[0])),
        // Object property axioms (FSS 9.2).
        "SubObjectPropertyOf" | "InverseObjectProperties" => (2, 2, Atoms::Any),
        "EquivalentObjectProperties" | "DisjointObjectProperties" => (2, N, Atoms::Any),
        "ObjectPropertyDomain" | "ObjectPropertyRange" => (2, 2, Atoms::Any),
        "FunctionalObjectProperty"
        | "InverseFunctionalObjectProperty"
        | "ReflexiveObjectProperty"
        | "IrreflexiveObjectProperty"
        | "SymmetricObjectProperty"
        | "AsymmetricObjectProperty"
        | "TransitiveObjectProperty" => (1, 1, Atoms::Any),
        // Data property axioms (FSS 9.3) and datatype definitions (9.4).
        "SubDataPropertyOf" => (2, 2, Atoms::All),
        "EquivalentDataProperties" | "DisjointDataProperties" => (2, N, Atoms::All),
        "DataPropertyDomain" | "DataPropertyRange" => (2, 2, Atoms::At(&[0])),
        "FunctionalDataProperty" => (1, 1, Atoms::All),
        "DatatypeDefinition" => (2, 2, Atoms::At(&[0])),
        // Keys (FSS 9.5): a class expression and two property lists.
        "HasKey" => (3, 3, Atoms::Any),
        // Assertions (FSS 9.6).
        "SameIndividual" | "DifferentIndividuals" => (2, N, Atoms::All),
        "ClassAssertion" => (2, 2, Atoms::At(&[1])),
        "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion" => {
            (3, 3, Atoms::At(&[1, 2]))
        }
        "DataPropertyAssertion" | "NegativeDataPropertyAssertion" => (3, 3, Atoms::All),
        // Declarations (FSS 5.8) and annotation axioms (FSS 10).
        "Declaration" => (1, 1, Atoms::Any),
        "Class" | "Datatype" | "ObjectProperty" | "DataProperty" | "AnnotationProperty"
        | "NamedIndividual" => (1, 1, Atoms::All),
        "AnnotationAssertion" => (3, 3, Atoms::At(&[0])),
        "SubAnnotationPropertyOf" | "AnnotationPropertyDomain" | "AnnotationPropertyRange" => {
            (2, 2, Atoms::All)
        }
        // DL-safe SWRL rules.
        "DLSafeRule" => (2, 2, Atoms::Any),
        "Variable" => (1, 1, Atoms::All),
        "ClassAtom" | "SameIndividualAtom" | "DifferentIndividualsAtom" => (2, 2, Atoms::Any),
        "ObjectPropertyAtom" | "DataPropertyAtom" => (3, 3, Atoms::Any),
        "DataRangeAtom" => (2, 2, Atoms::Any),
        "BuiltInAtom" => (1, N, Atoms::At(&[0])),
        _ => return None,
    })
}

/// Check the operand counts of `node` and of every expression inside it
/// against [`operand_spec`]: `SubClassOf()`, `ObjectIntersectionOf(B)`,
/// `EquivalentClasses(C)` or `ObjectInverseOf(ObjectInverseOf(r))` are
/// errors, never a panic or a silently different axiom. Annotations are not
/// checked inside: they carry no logical content.
pub(crate) fn check_operands(node: &Node) -> Result<(), OutOfFragment> {
    let Node::List(head, args) = node else {
        return Ok(());
    };
    if *head == "Annotation" {
        return Ok(());
    }
    let operands = strip_annotations(args);
    if let Some((min, max, atoms)) = operand_spec(head) {
        // Logical operands: a literal and its `^^ dt` / `@lang` suffix are one.
        let mut glued: SmallVec<[&Node; 4]> = SmallVec::new();
        let mut i = 0;
        while i < operands.len() {
            glued.push(operands[i]);
            i += literal_operand_span(&operands, i);
        }
        let n = glued.len();
        if n < min || n > max {
            let expected = match (min, max) {
                (min, max) if min == max => format!("{min}"),
                (min, usize::MAX) => format!("at least {min}"),
                (min, max) => format!("{min} to {max}"),
            };
            return Err(OutOfFragment(format!(
                "parse error: {head} takes {expected} operand(s), found {n}"
            )));
        }
        let atom_required = |k: usize| match atoms {
            Atoms::Any => false,
            Atoms::All => true,
            Atoms::At(at) => at.contains(&k),
            Atoms::AllButLast => k + 1 < n,
        };
        for (k, operand) in glued.iter().enumerate() {
            if atom_required(k) && !matches!(operand, Node::Atom(_)) {
                return Err(OutOfFragment(format!(
                    "parse error: operand {} of {head} must be a name or a literal, found {}",
                    k + 1,
                    operand.head().unwrap_or("")
                )));
            }
        }
    }
    for operand in operands {
        check_operands(operand)?;
    }
    Ok(())
}

/// Port of `role_str`: a *named* role -> short string.
fn role_str(reg: &mut IriRegistry, node: &Node) -> Result<String, OutOfFragment> {
    match node {
        Node::Atom(s) => Ok(reg.short(s)),
        _ => Err(OutOfFragment(format!(
            "named role expected, got {:?}",
            node
        ))),
    }
}

/// Resolve a chain role using the same converse proxy as `resolve_role`.
/// The registry escapes source names beginning with `__`, so these proxies
/// cannot alias a source role, including a source IRI named `__inv__r`.
/// The returned definition must be installed in both clauses and typed RBox.
pub(super) fn chain_role(
    reg: &mut IriRegistry,
    node: &Node,
) -> Result<(String, Option<(String, String)>), OutOfFragment> {
    match node {
        Node::Atom(_) => Ok((role_str(reg, node)?, None)),
        Node::List("ObjectInverseOf", args) => {
            let [Node::Atom(base)] = args.as_slice() else {
                return Err(OutOfFragment("chain inverse requires exactly one named role".into()));
            };
            let base = reg.short(base);
            let inverse = format!("__inv__{base}");
            Ok((inverse.clone(), Some((base, inverse))))
        }
        _ => Err(OutOfFragment(format!("unsupported chain role: {node:?}"))),
    }
}

/// An object property expression of a property axiom: the named property
/// and whether it is inverted (`ObjectInverseOf(r)` gives `(r, true)`).
fn role_expression(reg: &mut IriRegistry, node: &Node) -> Result<(String, bool), OutOfFragment> {
    match node {
        Node::List("ObjectInverseOf", args) => match args.as_slice() {
            [Node::Atom(base)] => Ok((reg.short(base), true)),
            _ => Err(OutOfFragment("ObjectInverseOf requires exactly one named role".into())),
        },
        _ => Ok((role_str(reg, node)?, false)),
    }
}

/// Role names for the operands of one property axiom (E9). When every
/// operand is inverted the axiom is stated over the base roles (`r⁻ ⊑ s⁻`
/// iff `r ⊑ s`, the same for equivalence and disjointness); otherwise an
/// inverted operand is replaced by its converse proxy `__inv__r` with
/// `InverseRoles(r, __inv__r)`, as for chains.
fn property_axiom_roles(
    reg: &mut IriRegistry,
    nodes: &[&Node],
    o: &mut Ontology,
) -> Result<Vec<String>, OutOfFragment> {
    let mut operands = Vec::new();
    for node in nodes {
        operands.push(role_expression(reg, node)?);
    }
    if operands.iter().all(|(_, inverse)| *inverse) {
        return Ok(operands.into_iter().map(|(role, _)| role).collect());
    }
    Ok(operands
        .into_iter()
        .map(|(role, inverse)| {
            if inverse {
                let proxy = format!("__inv__{role}");
                o.add(Axiom::InverseRoles(role, proxy.clone()));
                proxy
            } else {
                role
            }
        })
        .collect())
}

/// Operand of `ObjectPropertyDomain` / `ObjectPropertyRange` on a named role
/// that the rbox path does not carry: a class expression, or `owl:Nothing`
/// (the rbox records only named classes; `owl:Thing` constrains nothing).
/// The test is syntactic so that it registers no name: the class names of the
/// rbox path keep their registry order. Builtins arrive in one of their two
/// canonical spellings (`builtin_aliases::canonicalize`).
fn complex_domain_operand(reg: &IriRegistry, node: Option<&Node>) -> bool {
    match node {
        Some(Node::List(..)) => true,
        Some(Node::Atom(token)) => {
            super::iri::resolve_equals(token, reg.prefixes(), super::iri::OWL_NOTHING_IRI)
        }
        None => false,
    }
}

/// Port of `role_cls`: role expression for class constructs.
fn role_cls(reg: &mut IriRegistry, node: &Node) -> Result<Role, OutOfFragment> {
    match node {
        Node::Atom(s) => Ok(Role::Name(reg.short(s))),
        // FSS 6.1: only a named object property may occur inside
        // `ObjectInverseOf`. `ObjectInverseOf(ObjectInverseOf(r))` used to
        // read as the inverse of a property named `""`; it is an error now.
        Node::List(head, args) if *head == "ObjectInverseOf" => match args.as_slice() {
            [Node::Atom(name)] => Ok(Role::Inverse(reg.short(name))),
            _ => Err(OutOfFragment(
                "parse error: ObjectInverseOf takes exactly one named object property".into(),
            )),
        },
        Node::List(head, _) => Err(OutOfFragment(format!("role: {}", head))),
    }
}

/// Number of sibling AST atoms consumed by a literal at `args[i]` (including
/// any `^^ dt`, `^^dt`, or `@lang` suffix). Returns `1` when
/// `args[i]` is not a string literal or has no datatype/language suffix.
pub(crate) fn literal_operand_span(args: &[&Node], i: usize) -> usize {
    let Some(first) = args.get(i).and_then(|n| n.as_atom()) else {
        return 1;
    };
    if !first.starts_with('"') {
        return 1;
    }
    match args.get(i + 1).and_then(|n| n.as_atom()) {
        Some("^^") if args.get(i + 2).and_then(|n| n.as_atom()).is_some() => 3,
        Some(next) if (next.starts_with("^^") && next.len() > 2) || next.starts_with('@') => 2,
        _ => 1,
    }
}

/// The tokeniser emits a string literal and its datatype/language suffix as
/// sibling atoms (`"lex"`, `"^^"`, `dt` or `"lex"`, `@lang`). Re-glue them
/// into one canonical literal string (`"lex"^^dt` / `"lex"@lang` / `"lex"`)
/// and return how many atoms were consumed.
pub(crate) fn glue_literal(args: &[&Node], i: usize) -> Option<(String, usize)> {
    let first = args.get(i)?.as_atom()?;
    if !first.starts_with('"') {
        return None;
    }
    if let Some(next) = args.get(i + 1).and_then(|n| n.as_atom()) {
        if next == "^^" {
            if let Some(dt) = args.get(i + 2).and_then(|n| n.as_atom()) {
                return Some((format!("{first}^^{dt}"), 3));
            }
        } else if (next.starts_with("^^") && next.len() > 2) || next.starts_with('@') {
            return Some((format!("{first}{next}"), 2));
        }
    }
    Some((first.to_string(), 1))
}

/// Like [`glue_literal`], resolving any `^^datatype` IRI token against
/// `prefixes` into `<abs_iri>` so distinct spellings of the same datatype
/// (e.g. `xsd:date` vs `<http://www.w3.org/2001/XMLSchema#date>` under
/// `--unknown-datatypes=free`, or user datatypes) unify, while user full IRIs
/// such as `<xsd:integer>` remain verbatim.
pub(crate) fn glue_literal_resolved(
    args: &[&Node],
    i: usize,
    prefixes: &BTreeMap<String, String>,
) -> Option<(String, usize)> {
    let first = args.get(i)?.as_atom()?;
    if !first.starts_with('"') {
        return None;
    }
    let resolve_dt = |dt: &str| match super::iri::resolve_token(dt, prefixes) {
        Some(abs) => format!(
            "{first}^^{}",
            super::datatypes::canonical_literal_datatype_token(abs.as_ref())
        ),
        None => format!("{first}^^{dt}"),
    };
    if let Some(next) = args.get(i + 1).and_then(|n| n.as_atom()) {
        if next == "^^" {
            if let Some(dt) = args.get(i + 2).and_then(|n| n.as_atom()) {
                return Some((resolve_dt(dt), 3));
            }
        } else if let Some(dt) = next.strip_prefix("^^").filter(|s| !s.is_empty()) {
            return Some((resolve_dt(dt), 2));
        } else if next.starts_with('@') {
            return Some((format!("{first}{next}"), 2));
        }
    }
    Some((first.to_string(), 1))
}

/// Canonical text of a data-range node, used to key the abstraction concept
/// for complex ranges (facet restrictions, DataOneOf, …).  Adjacent
/// string-atom + `^^dt`/`@lang` pairs are re-glued into one literal token so
/// distinct typed literals stay distinct.
pub(super) fn serialize_node(n: &Node) -> String {
    match n {
        Node::Atom(s) => (*s).to_string(),
        Node::List(h, args) => {
            let refs: Vec<&Node> = args.iter().collect();
            let mut out = String::from(*h);
            out.push('(');
            let mut i = 0;
            let mut first = true;
            while i < refs.len() {
                if !first {
                    out.push(' ');
                }
                first = false;
                if let Some((lit, used)) = glue_literal(&refs, i) {
                    out.push_str(&lit);
                    i += used;
                } else {
                    out.push_str(&serialize_node(refs[i]));
                    i += 1;
                }
            }
            out.push(')');
            out
        }
    }
}

/// Like [`serialize_node`], resolving every IRI atom and literal datatype
/// token via `prefixes` into `<abs_iri>` so complex data ranges are invariant
/// under prefix spelling.
pub(crate) fn serialize_node_resolved(
    n: &Node,
    prefixes: &BTreeMap<String, String>,
) -> String {
    match n {
        Node::Atom(s) => match super::iri::resolve_token(s, prefixes) {
            Some(abs) => format!("<{abs}>"),
            None => (*s).to_string(),
        },
        Node::List(h, args) => {
            let refs: Vec<&Node> = args.iter().collect();
            let mut out = String::from(*h);
            out.push('(');
            let mut i = 0;
            let mut first = true;
            while i < refs.len() {
                if !first {
                    out.push(' ');
                }
                first = false;
                if let Some((lit, used)) = glue_literal_resolved(&refs, i, prefixes) {
                    out.push_str(&lit);
                    i += used;
                } else {
                    out.push_str(&serialize_node_resolved(refs[i], prefixes));
                    i += 1;
                }
            }
            out.push(')');
            out
        }
    }
}

/// A text that is the same for two class expressions (or data ranges) of the
/// source exactly when they are the same expression: structurally equivalent
/// in the sense of the OWL 2 structural specification, section 2.1. Names are
/// resolved to full IRIs; the operands of `ObjectIntersectionOf`,
/// `ObjectUnionOf`, `ObjectOneOf`, `DataIntersectionOf`, `DataUnionOf`,
/// `DataOneOf` and the facets of a `DatatypeRestriction` form sets, so their
/// order and repeats do not count; a number is compared by value; a
/// cardinality restriction without a filler is the one with `owl:Thing`
/// (`rdfs:Literal`), which is how the OWL API stores it. Everything else is
/// compared as written. NO logical simplification is done: `A` and
/// `ObjectIntersectionOf(A owl:Thing)` are different expressions.
///
/// This decides which operands of `DisjointClasses` and `DisjointUnion` are
/// one operand. Two expressions wrongly given the same text lose a
/// disjointness; two wrongly given different texts invent an empty class.
pub(crate) fn structural_key(n: &Node, prefixes: &BTreeMap<String, String>) -> String {
    match n {
        Node::Atom(s) => match super::iri::resolve_token(s, prefixes) {
            Some(abs) => format!("<{abs}>"),
            None if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) => {
                let digits = s.trim_start_matches('0');
                if digits.is_empty() { "0".to_string() } else { digits.to_string() }
            }
            None => (*s).to_string(),
        },
        Node::List(h, args) => {
            let refs: Vec<&Node> = args.iter().collect();
            let mut items = Vec::with_capacity(refs.len());
            let mut i = 0;
            while i < refs.len() {
                if let Some((literal, used)) = glue_literal_resolved(&refs, i, prefixes) {
                    items.push(literal_key(literal));
                    i += used.max(1);
                } else {
                    items.push(structural_key(refs[i], prefixes));
                    i += 1;
                }
            }
            match *h {
                "ObjectIntersectionOf" | "ObjectUnionOf" | "ObjectOneOf" | "DataIntersectionOf" | "DataUnionOf"
                | "DataOneOf" => {
                    items.sort();
                    items.dedup();
                }
                "DatatypeRestriction" if items.len() % 2 == 1 => {
                    let mut facets: Vec<String> = items[1..].chunks(2).map(|pair| pair.join(" ")).collect();
                    facets.sort();
                    facets.dedup();
                    items.truncate(1);
                    items.extend(facets);
                }
                "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" if items.len() == 2 => {
                    items.push("<http://www.w3.org/2002/07/owl#Thing>".to_string());
                }
                "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" if items.len() == 2 => {
                    items.push("<http://www.w3.org/2000/01/rdf-schema#Literal>".to_string());
                }
                _ => {}
            }
            format!("{h}({})", items.join(" "))
        }
    }
}

/// The one spelling of a literal for [`structural_key`]. OWL 2 structural
/// specification, section 5.7: `"abc"` is an abbreviation of
/// `"abc"^^xsd:string` and `"abc"@tag` of `"abc@tag"^^rdf:PlainLiteral`
/// (`"abc@"^^rdf:PlainLiteral` is `"abc"^^xsd:string`), and the abbreviations
/// "are not reflected in the structural specification": the spellings are ONE
/// literal, so two operands that differ only in them are one operand. Up to
/// 2.1.4 they were two, and `DisjointClasses(B DataHasValue(p "a")
/// DataHasValue(p "a"^^xsd:string))` made "p has value a" empty: an
/// inconsistency KM invented (reviewer finding F2 of the 2.1.5 work).
/// `glued` is a literal as [`glue_literal_resolved`] returns it. Nothing else
/// is made equal: a language tag is kept as written, and two lexical forms
/// of one value (`"1"` and `"01"` as integers) are two literals.
fn literal_key(glued: String) -> String {
    if let Some(quoted) = glued.strip_suffix("^^rdf:PlainLiteral") {
        if let Some(inner) = quoted.strip_prefix('"').and_then(|q| q.strip_suffix('"')) {
            if let Some(at) = inner.rfind('@') {
                let (lexical, tag) = (&inner[..at], &inner[at + 1..]);
                return if tag.is_empty() {
                    format!("\"{lexical}\"^^xsd:string")
                } else {
                    format!("\"{lexical}\"@{tag}")
                };
            }
        }
        return glued;
    }
    // A quoted string with neither `^^datatype` nor `@tag` after it.
    if glued.len() >= 2 && glued.ends_with('"') {
        return format!("{glued}^^xsd:string");
    }
    glued
}

/// The operands of a `DisjointClasses` axiom or of the disjoint part of a
/// `DisjointUnion`, as the pairwise different classes among them and the
/// classes that the axiom makes empty.
///
/// The operands form a set (OWL 2 structural specification; the OWL API
/// stores a set), so an expression written twice is one operand:
/// `DisjointClasses(B D D)` is `DisjointClasses(B D)`. "Twice" is decided on
/// the SOURCE expressions ([`structural_key`]), before [`cls`] simplifies
/// them. Two different source expressions that `cls` turns into the same
/// class `C` (`A` and `ObjectIntersectionOf(A owl:Thing)`, `A` and
/// `ObjectUnionOf(A owl:Nothing)`, `A` and `ObjectIntersectionOf(A A)`) are
/// two operands with the same members; they are disjoint, so `C` is empty.
/// Up to 2.1.4 the repeats were removed after the simplification, and that
/// disjointness was lost on every route and in the check of written
/// structures (reviewer finding F1 of the 2.1.5 work).
fn disjoint_operands(reg: &mut IriRegistry, operands: &[&Node]) -> Result<(Vec<Concept>, Vec<Concept>), OutOfFragment> {
    let mut classes = Vec::with_capacity(operands.len());
    let mut empty = Vec::new();
    let mut written = crate::fxhash::FxHashSet::default();
    let mut seen = crate::fxhash::FxHashSet::default();
    for operand in operands {
        if !written.insert(structural_key(operand, reg.prefixes())) {
            continue;
        }
        let c = cls(reg, operand)?;
        if seen.insert(c.clone()) {
            classes.push(c);
        } else if !empty.contains(&c) {
            empty.push(c);
        }
    }
    Ok((classes, empty))
}

/// The class expression of a source node, for the readers of the source
/// outside this module that take operands as written (`model_check`).
pub(crate) fn class_expression(reg: &mut IriRegistry, node: &Node) -> Result<Concept, OutOfFragment> {
    cls(reg, node)
}

/// Port of `_dt_concept`.  Complex ranges are keyed by their canonical text:
/// the old shared `__dt__opaque` name collapsed *different* facet
/// restrictions to one concept, which can invent subsumptions between their
/// consumers (the same hazard `dt_value_concept` fixed for literals).
/// Distinct ranges as distinct concepts can only lose an unsatisfiability,
/// never invent a subsumption.
fn dt_concept(reg: &IriRegistry, node: &Node) -> Concept {
    match node {
        Node::Atom(s) => Concept::Name(format!(
            "__dt__{}",
            super::datatypes::datatype_concept_key_with_prefixes(s, reg.prefixes())
        )),
        _ => Concept::Name(
            super::datatypes::simplify::simplify_to_concept_name(node, reg.prefixes()),
        ),
    }
}

/// `DataHasValue(p v)` ≡ ∃p.{v}: the filler MUST distinguish the literal value
/// `v`. Sharing one `__dt__val` concept across all values (the old behaviour)
/// collapses e.g. `Chinese ≡ ∃langCode."zh"` and `English ≡ ∃langCode."en"` to
/// the same concept, inventing the unsound subsumption Chinese ≡ English (seen
/// on ore_ont_13132 / 9881). Keying by the *glued* literal (lexical form plus
/// the `^^datatype`/`@lang` suffix the tokeniser splits off) keeps distinct
/// typed values distinct; the datatype-oracle pass then derives the genuine
/// equalities/memberships between them.
fn dt_value_concept(reg: &IriRegistry, args: &[&Node], i: usize) -> Concept {
    match glue_literal_resolved(args, i, reg.prefixes()) {
        Some((v, _)) => Concept::Name(format!("__dt__val__{}", v)),
        None => Concept::Name("__dt__val__opaque".to_string()),
    }
}

/// Port of `cls`.
pub(crate) fn cls(reg: &mut IriRegistry, node: &Node) -> Result<Concept, OutOfFragment> {
    match node {
        Node::Atom(s) => {
            let sh = reg.short(s);
            if sh == "owl:Thing" {
                Ok(Concept::Top)
            } else if sh == "owl:Nothing" {
                Ok(Concept::Bottom)
            } else {
                Ok(Concept::Name(sh))
            }
        }
        Node::List(head, args) => match *head {
            "ObjectIntersectionOf" => {
                let mut cs = Vec::new();
                for a in args {
                    cs.push(cls(reg, a)?);
                }
                Ok(mk_and(cs))
            }
            "ObjectUnionOf" => {
                let mut cs = Vec::new();
                for a in args {
                    cs.push(cls(reg, a)?);
                }
                Ok(mk_or(cs))
            }
            "ObjectComplementOf" => Ok(Concept::Not(Box::new(cls(reg, arg(args, 0)?)?))),
            "ObjectSomeValuesFrom" => Ok(Concept::Exists(
                role_cls(reg, arg(args, 0)?)?,
                Box::new(cls(reg, arg(args, 1)?)?),
            )),
            "ObjectAllValuesFrom" => Ok(Concept::Forall(
                role_cls(reg, arg(args, 0)?)?,
                Box::new(cls(reg, arg(args, 1)?)?),
            )),
            "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" => {
                let n = parse_cardinality_bound(head, args)?;
                let r = role_cls(reg, arg(args, 1)?)?;
                let filler = if args.len() > 2 {
                    cls(reg, arg(args, 2)?)?
                } else {
                    Concept::Top
                };
                match *head {
                    "ObjectMinCardinality" => Ok(Concept::AtLeast(n, r, Box::new(filler))),
                    "ObjectMaxCardinality" => Ok(Concept::AtMost(n, r, Box::new(filler))),
                    _ => Ok(mk_and([
                        Concept::AtLeast(n, r.clone(), Box::new(filler.clone())),
                        Concept::AtMost(n, r, Box::new(filler)),
                    ])),
                }
            }
            "ObjectOneOf" => {
                let noms: Vec<Concept> = args
                    .iter()
                    .map(|a| Concept::Nominal(reg.short(a.as_atom().unwrap_or(""))))
                    .collect();
                if noms.len() == 1 {
                    Ok(noms.into_iter().next().unwrap())
                } else {
                    Ok(mk_or(noms))
                }
            }
            "ObjectHasValue" => Ok(Concept::Exists(
                role_cls(reg, arg(args, 0)?)?,
                Box::new(Concept::Nominal(reg.short(arg(args, 1)?.as_atom().unwrap_or("")))),
            )),
            "ObjectHasSelf" => Ok(Concept::HasSelf(role_cls(reg, arg(args, 0)?)?)),
            // A provably empty range makes the restriction `⊥`; a provably
            // universal one (`rdfs:Literal`, every value a data property can
            // take, OWL 2 Structural Specification 4.1, or an equivalent
            // boolean combination) makes it "p has some value", i.e. the
            // unqualified `DataMinCardinality(1 p)`, so the two spellings
            // share one exact encoding. The `__dt__Literal` label it used to
            // carry added nothing a model could falsify, and keeping it made
            // the native completion bridge defer to much slower calculi.
            "DataSomeValuesFrom" => Ok(data_some(
                Role::Name(reg.short(arg(args, 0)?.as_atom().unwrap_or(""))),
                dt_concept(reg, arg(args, 1)?),
            )),
            "DataAllValuesFrom" => Ok(data_all(
                Role::Name(reg.short(arg(args, 0)?.as_atom().unwrap_or(""))),
                dt_concept(reg, arg(args, 1)?),
            )),
            "DataHasValue" => {
                let refs: Vec<&Node> = args.iter().collect();
                Ok(Concept::Exists(
                    Role::Name(reg.short(arg(args, 0)?.as_atom().unwrap_or(""))),
                    Box::new(dt_value_concept(reg, &refs, 1)),
                ))
            }
            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                let n = parse_cardinality_bound(head, args)?;
                let r = Role::Name(reg.short(arg(args, 1)?.as_atom().unwrap_or("")));
                // Unqualified data cardinalities count ALL successors: the old
                // `__dt__val` filler only counted nodes carrying that one
                // concept, so e.g. `≤1 p` never clashed with two DataHasValue
                // successors (their classes are `__dt__val__<v>`, not
                // `__dt__val`).  `⊤` is the correct unqualified filler.
                let filler = if args.len() > 2 {
                    dt_concept(reg, arg(args, 2)?)
                } else {
                    Concept::Top
                };
                // An empty qualifying range makes min `⊥` (n >= 1) and max
                // `⊤`; a universal one is the unqualified filler `⊤`.
                match *head {
                    "DataMinCardinality" => Ok(data_at_least(n, r, filler)),
                    "DataMaxCardinality" => Ok(data_at_most(n, r, filler)),
                    _ => Ok(mk_and([
                        data_at_least(n, r.clone(), filler.clone()),
                        data_at_most(n, r, filler),
                    ])),
                }
            }
            other if other.starts_with("Data") => Err(OutOfFragment(format!(
                "datatype reasoning not supported: {}",
                other
            ))),
            other => Err(OutOfFragment(format!(
                "unsupported class construct: {}",
                other
            ))),
        },
    }
}

/// Parse a cardinality argument as `i64`.  Non-negative integers exceeding
/// `i64::MAX` are refused cleanly naming the construct, its size, and the
/// symbolic/memory budget.
fn parse_cardinality_bound(head: &str, args: &[Node<'_>]) -> Result<i64, OutOfFragment> {
    let raw = arg(args, 0)?
        .as_atom()
        .ok_or_else(|| OutOfFragment(format!("bad cardinality: {:?}", args.first())))?;
    match raw.parse::<i64>() {
        Ok(n) => Ok(n),
        Err(_) if !raw.is_empty() && raw.bytes().all(|b| b.is_ascii_digit()) => {
            let budget_bytes = crate::mem::expansion_memory_budget_bytes();
            let budget_mib = crate::mem::bytes_to_mib_ceil(budget_bytes);
            Err(OutOfFragment(format!(
                "{head} cardinality {raw} exceeds the symbolic cardinality limit of {} and memory budget of {budget_mib} MiB ({budget_bytes} bytes)",
                u32::MAX,
            )))
        }
        Err(_) => Err(OutOfFragment(format!(
            "bad cardinality: {:?}",
            args.first()
        ))),
    }
}

/// The logical operands of an axiom node, with `Annotation(...)` arguments
/// removed. Almost every axiom has at most four operands, so the filtered
/// view lives on the stack: this runs once per source axiom in the parser and
/// once more in the ABox observer, and used to be two heap vectors per axiom.
pub(crate) fn strip_annotations<'a, 'n>(args: &'n [Node<'a>]) -> SmallVec<[&'n Node<'a>; 4]> {
    args.iter()
        .filter(|a| a.head() != Some("Annotation"))
        .collect()
}

/// A SWRL rule term: `Variable(<iri>)` ⟶ a rule variable; a bare individual atom
/// ⟶ a named individual. Anything else (a nested expression) is unrepresentable.
/// Whether a body atom other than an `owl:Thing` class atom mentions the
/// object variable `v`.
fn rule_atom_binds(atom: &RuleAtom, v: &str) -> bool {
    let is = |term: &RuleTerm| matches!(term, RuleTerm::Var(name) if name == v);
    match atom {
        RuleAtom::Class(Concept::Top, _) => false,
        RuleAtom::Class(_, t) | RuleAtom::Data(_, t, _) => is(t),
        RuleAtom::Role(_, a, b) | RuleAtom::Same(a, b) | RuleAtom::Diff(a, b) => is(a) || is(b),
        RuleAtom::Builtin(..) | RuleAtom::DataRange(..) => false,
    }
}

/// Whether a rule atom (including an `owl:Thing` class atom) mentions the
/// object variable `v`.
fn rule_atom_mentions_object_var(atom: &RuleAtom, v: &str) -> bool {
    let is = |term: &RuleTerm| matches!(term, RuleTerm::Var(name) if name == v);
    match atom {
        RuleAtom::Class(_, t) | RuleAtom::Data(_, t, _) => is(t),
        RuleAtom::Role(_, a, b) | RuleAtom::Same(a, b) | RuleAtom::Diff(a, b) => is(a) || is(b),
        RuleAtom::Builtin(..) | RuleAtom::DataRange(..) => false,
    }
}

/// Append every distinct object variable occurring in `atom` to `out`.
fn collect_rule_object_vars(atom: &RuleAtom, out: &mut Vec<String>) {
    let mut push = |term: &RuleTerm| {
        if let RuleTerm::Var(name) = term {
            if !out.iter().any(|existing| existing == name) {
                out.push(name.clone());
            }
        }
    };
    match atom {
        RuleAtom::Class(_, t) | RuleAtom::Data(_, t, _) => push(t),
        RuleAtom::Role(_, a, b) | RuleAtom::Same(a, b) | RuleAtom::Diff(a, b) => {
            push(a);
            push(b);
        }
        RuleAtom::Builtin(..) | RuleAtom::DataRange(..) => {}
    }
}

fn parse_rule_term(reg: &mut IriRegistry, node: &Node) -> Option<RuleTerm> {
    match node {
        Node::List(h, a) if *h == "Variable" && a.len() == 1 => {
            Some(RuleTerm::Var(reg.short(a.first()?.as_atom()?)))
        }
        Node::Atom(s) if !s.starts_with('"') => Some(RuleTerm::Ind(reg.short(s))),
        _ => None,
    }
}

fn parse_rule_data_terms(reg: &mut IriRegistry, args: &[Node<'_>]) -> Option<Vec<RuleDataTerm>> {
    let refs: Vec<_> = args.iter().collect();
    let mut result = Vec::new();
    let mut i = 0;
    while i < refs.len() {
        if let Some((literal, used)) = glue_literal_resolved(&refs, i, reg.prefixes()) {
            result.push(RuleDataTerm::Literal(literal));
            i += used;
            continue;
        }
        result.push(match refs[i] {
            Node::List("Variable", values) if values.len() == 1 =>
                RuleDataTerm::Var(reg.short(values[0].as_atom()?)),
            Node::Atom(value) if !value.starts_with("^^") && !value.starts_with('@') =>
                RuleDataTerm::Iri((*value).to_string()),
            _ => return None,
        });
        i += 1;
    }
    Some(result)
}

/// Parse a `Body(...)` / `Head(...)` node into rule atoms. Returns `None` if any
/// atom is unknown or malformed. Concrete-domain atoms are retained separately
/// as `DataRule` obligations rather than passed to the object-only worker.
pub(crate) fn parse_rule_atoms(reg: &mut IriRegistry, node: &Node) -> Option<Vec<RuleAtom>> {
    let args = match node {
        Node::List(_, a) => a,
        _ => return None,
    };
    let mut out = Vec::new();
    for atom in args.iter().filter(|a| a.head() != Some("Annotation")) {
        // Result observers are not logical head constraints. Keep the body
        // and every logical conjunct; unknown built-ins remain unsupported.
        if node.head() == Some("Head") && super::rule_certificate::observer_atom(atom) {
            continue;
        }
        let (h, aa) = match atom {
            Node::List(h, aa) => (*h, aa),
            _ => return None,
        };
        match h {
            "ClassAtom" => out.push(RuleAtom::Class(
                cls(reg, aa.first()?).ok()?,
                parse_rule_term(reg, aa.get(1)?)?,
            )),
            // `ObjectInverseOf(r)(x, y)` is `r(y, x)`.
            "ObjectPropertyAtom" => {
                let (role, inverse) = role_expression(reg, aa.first()?).ok()?;
                let (x, y) = (parse_rule_term(reg, aa.get(1)?)?, parse_rule_term(reg, aa.get(2)?)?);
                out.push(if inverse { RuleAtom::Role(role, y, x) } else { RuleAtom::Role(role, x, y) });
            }
            "DifferentIndividualsAtom" => out.push(RuleAtom::Diff(
                parse_rule_term(reg, aa.first()?)?,
                parse_rule_term(reg, aa.get(1)?)?,
            )),
            "SameIndividualAtom" => out.push(RuleAtom::Same(
                parse_rule_term(reg, aa.first()?)?,
                parse_rule_term(reg, aa.get(1)?)?,
            )),
            "DataPropertyAtom" if aa.len() >= 3 => {
                let values = parse_rule_data_terms(reg, &aa[2..])?;
                let [value] = values.as_slice() else { return None };
                out.push(RuleAtom::Data(role_str(reg, &aa[0]).ok()?,
                    parse_rule_term(reg, &aa[1])?, value.clone()));
            }
            "BuiltInAtom" if !aa.is_empty() => {
                let raw = aa[0].as_atom()?;
                let resolved = match super::iri::resolve_token(raw, reg.prefixes()) {
                    Some(abs) => format!("<{abs}>"),
                    None => raw.to_string(),
                };
                out.push(RuleAtom::Builtin(resolved, parse_rule_data_terms(reg, &aa[1..])?));
            }
            "DataRangeAtom" if aa.len() >= 2 => {
                let values = parse_rule_data_terms(reg, &aa[1..])?;
                let [value] = values.as_slice() else { return None };
                out.push(RuleAtom::DataRange(
                    serialize_node_resolved(&aa[0], reg.prefixes()),
                    value.clone(),
                ));
            }
            _ => return None,
        }
    }
    Some(out)
}

/// Port of `add_axiom`.
fn add_axiom(reg: &mut IriRegistry, o: &mut Ontology, node: &Node) -> Result<(), OutOfFragment> {
    let (head, args) = match node {
        Node::List(h, a) => (*h, a),
        Node::Atom(_) => return Ok(()),
    };
    let args = strip_annotations(args);
    match head {
        "SubClassOf" => {
            o.add(Axiom::SubClassOf(cls(reg, op(&args, 0)?)?, cls(reg, op(&args, 1)?)?));
        }
        "EquivalentClasses" => {
            let mut cs = Vec::new();
            for a in &args {
                cs.push(cls(reg, a)?);
            }
            for k in 0..cs.len().saturating_sub(1) {
                o.add(Axiom::EquivalentClasses(cs[k].clone(), cs[k + 1].clone()));
            }
        }
        "DisjointClasses" => {
            // The operands form a set ([`disjoint_operands`]). A set with one
            // member left (`DisjointClasses(A A)`) follows the OWL API, whose
            // `OWLDataFactoryImpl.getOWLDisjointClassesAxiom` (4.5.29) adds
            // `owl:Thing` to it, so `A` is unsatisfiable, as in Protégé
            // and HermiT (docs/V1.7.0-LENIENT-INPUT.md, section 2.7).
            let (mut cs, empty) = disjoint_operands(reg, &args)?;
            if cs.len() == 1 && empty.is_empty() {
                cs.push(Concept::Top);
            }
            for k in 0..cs.len() {
                for l in (k + 1)..cs.len() {
                    o.add(Axiom::DisjointClasses(cs[k].clone(), cs[l].clone()));
                }
            }
            for c in empty {
                o.add(Axiom::DisjointClasses(c, Concept::Top));
            }
        }
        "DisjointUnion" if args.len() >= 2 => {
            // DisjointUnion(A C1 ... Cn) ≡ EquivalentClasses(A, C1 ⊔ ... ⊔ Cn)
            // + pairwise DisjointClasses(Ci, Cj). Previously fell into the
            // silent catch-all arm below, so the whole axiom produced NO
            // clause: B ⊑ A / C ⊑ A, the covering A ⊑ B ⊔ C, and the B/C
            // disjointness were all lost (both an incompleteness and a missed
            // unsatisfiability). Desugared here into the two axiom kinds the
            // clausifier already handles.
            let a = cls(reg, op(&args, 0)?)?;
            // The disjoint operands form a set, as in DisjointClasses.
            let (cs, empty) = disjoint_operands(reg, &args[1..])?;
            o.add(Axiom::EquivalentClasses(a, mk_or(cs.iter().cloned())));
            for k in 0..cs.len() {
                for l in (k + 1)..cs.len() {
                    o.add(Axiom::DisjointClasses(cs[k].clone(), cs[l].clone()));
                }
            }
            for c in empty {
                o.add(Axiom::DisjointClasses(c, Concept::Top));
            }
        }
        "SubObjectPropertyOf" => {
            let sub = op(&args, 0)?;
            if let Node::List(h, chain_args) = sub {
                if *h == "ObjectPropertyChain" {
                    let mut chain = Vec::new();
                    for r in chain_args {
                        let (role, inverse) = chain_role(reg, r)?;
                        if let Some((base, proxy)) = inverse {
                            o.add(Axiom::InverseRoles(base, proxy));
                        }
                        chain.push(role);
                    }
                    if chain.len() < 2 {
                        return Err(OutOfFragment(
                            "ObjectPropertyChain requires at least two roles".to_string(),
                        ));
                    }
                    let (sup, inverse) = chain_role(reg, op(&args, 1)?)?;
                    if let Some((base, proxy)) = inverse {
                        o.add(Axiom::InverseRoles(base, proxy));
                    }
                    o.add(Axiom::RoleChain(chain, sup));
                    return Ok(());
                }
            }
            let roles = property_axiom_roles(reg, &[sub, op(&args, 1)?], o)?;
            o.add(Axiom::RoleInclusion(roles[0].clone(), roles[1].clone()));
        }
        "EquivalentObjectProperties" => {
            // R1 ≡ ... ≡ Rn  ⟹  bidirectional chain Rk ⊑ Rk+1 and Rk+1 ⊑ Rk
            // (linear in n, same transitive closure as pairwise), with inverted
            // operands as in SubObjectPropertyOf.
            let operands: Vec<&Node> = args.iter().copied().collect();
            let rs = property_axiom_roles(reg, &operands, o)?;
            for k in 0..rs.len().saturating_sub(1) {
                if rs[k] != rs[k + 1] {
                    o.add(Axiom::RoleInclusion(rs[k].clone(), rs[k + 1].clone()));
                    o.add(Axiom::RoleInclusion(rs[k + 1].clone(), rs[k].clone()));
                }
            }
        }
        "InverseObjectProperties" => {
            // `InverseObjectProperties(P Q)` is `P ≡ Q⁻`: with exactly one
            // operand inverted it equates the two base roles.
            let (left, left_inverse) = role_expression(reg, op(&args, 0)?)?;
            let (right, right_inverse) = role_expression(reg, op(&args, 1)?)?;
            if left_inverse == right_inverse {
                o.add(Axiom::InverseRoles(left, right));
            } else {
                o.add(Axiom::RoleInclusion(left.clone(), right.clone()));
                o.add(Axiom::RoleInclusion(right, left));
            }
        }
        // A characteristic of `r⁻` is the same characteristic of `r`, except
        // that functionality and inverse functionality swap (E9).
        "TransitiveObjectProperty" => o.add(Axiom::TransitiveRole(role_expression(reg, op(&args, 0)?)?.0)),
        "SymmetricObjectProperty" => o.add(Axiom::SymmetricRole(role_expression(reg, op(&args, 0)?)?.0)),
        "ReflexiveObjectProperty" => o.add(Axiom::ReflexiveRole(role_expression(reg, op(&args, 0)?)?.0)),
        "FunctionalObjectProperty" => match role_expression(reg, op(&args, 0)?)? {
            (role, false) => o.add(Axiom::FunctionalRole(role)),
            (role, true) => o.add(Axiom::InverseFunctionalRole(role)),
        },
        "InverseFunctionalObjectProperty" => match role_expression(reg, op(&args, 0)?)? {
            (role, false) => o.add(Axiom::InverseFunctionalRole(role)),
            (role, true) => o.add(Axiom::FunctionalRole(role)),
        },
        "AsymmetricObjectProperty" => o.add(Axiom::AsymmetricRole(role_expression(reg, op(&args, 0)?)?.0)),
        "IrreflexiveObjectProperty" => o.add(Axiom::IrreflexiveRole(role_expression(reg, op(&args, 0)?)?.0)),
        "ClassAssertion" => {
            o.add(Axiom::ConceptAssertion(
                cls(reg, op(&args, 0)?)?,
                reg.short(op(&args, 1)?.as_atom().unwrap_or("")),
            ));
        }
        // OWL 2 Direct Semantics: `DataPropertyAssertion(p a v)` holds iff
        // `a` is an instance of `DataHasValue(p v)` (Lean
        // `DatatypeValueEmbedding.has_value_iff`). Carry it as that class
        // assertion, built exactly like a TBox `DataHasValue`. Only a named
        // property, a named individual and one glued literal are converted;
        // anything else stays dropped and keeps the coverage diagnostic.
        "DataPropertyAssertion"
            if data_assertion_as_class_enabled()
                && args.len() >= 3
                && matches!(op(&args, 0)?, Node::Atom(_))
                && matches!(op(&args, 1)?, Node::Atom(_)) =>
        {
            let refs: Vec<&Node> = std::iter::once(op(&args, 0)?).chain(args[2..].iter().copied()).collect();
            if let Some((literal, used)) = glue_literal_resolved(&refs, 1, reg.prefixes()) {
                if refs.len() == 1 + used {
                    let role = Role::Name(reg.short(op(&args, 0)?.as_atom().unwrap_or("")));
                    let value = dt_value_concept(reg, &refs, 1);
                    let individual = reg.short(op(&args, 1)?.as_atom().unwrap_or(""));
                    o.defer_data_assertion_as_class(
                        Axiom::ConceptAssertion(Concept::Exists(role, Box::new(value)), individual),
                        literal,
                    );
                }
            }
        }
        "ObjectPropertyAssertion" => {
            let (role, inverse) = match op(&args, 0)? {
                Node::Atom(_) => (role_str(reg, op(&args, 0)?)?, false),
                Node::List("ObjectInverseOf", inner) => match inner.as_slice() {
                    [Node::Atom(name)] => (reg.short(name), true),
                    _ => return Err(OutOfFragment("inverse assertion requires one named role".into())),
                },
                _ => return Err(OutOfFragment("unsupported assertion role expression".into())),
            };
            let a = reg.short(op(&args, 1)?.as_atom().unwrap_or(""));
            let b = reg.short(op(&args, 2)?.as_atom().unwrap_or(""));
            o.add(if inverse { Axiom::RoleAssertion(role, b, a) }
                else { Axiom::RoleAssertion(role, a, b) });
        }
        "NegativeObjectPropertyAssertion" if args.len() >= 3 => {
            // ¬R(a,b): previously hit the silent catch-all, so an ontology
            // asserting both R(a,b) and ¬R(a,b) was reported consistent with a
            // full taxonomy. Record it for the ABox-inconsistency precheck
            // (the clause pipeline still drops it — sound for subsumption).
            // The inverse spelling ¬R⁻(a,b) is ¬R(b,a).
            let a = reg.short(op(&args, 1)?.as_atom().unwrap_or(""));
            let b = reg.short(op(&args, 2)?.as_atom().unwrap_or(""));
            match op(&args, 0)? {
                Node::Atom(s) => {
                    let r = reg.short(s);
                    o.add(Axiom::NegativeRoleAssertion(r, a, b));
                }
                Node::List(h, ia) if *h == "ObjectInverseOf" => {
                    if let Some(s) = ia.first().and_then(|x| x.as_atom()) {
                        let r = reg.short(s);
                        o.add(Axiom::NegativeRoleAssertion(r, b, a));
                    }
                }
                _ => {}
            }
        }
        "SameIndividual" => {
            let ids: Vec<String> = args
                .iter()
                .map(|a| reg.short(a.as_atom().unwrap_or("")))
                .collect();
            for k in 0..ids.len().saturating_sub(1) {
                o.add(Axiom::SameIndividual(ids[k].clone(), ids[k + 1].clone()));
            }
        }
        "DifferentIndividuals" => {
            // A set of individuals: `DifferentIndividuals(a a b)` does not
            // make `a` different from itself.
            let mut ids: Vec<String> = Vec::with_capacity(args.len());
            let mut seen = crate::fxhash::FxHashSet::default();
            for a in &args {
                let id = reg.short(a.as_atom().unwrap_or(""));
                if seen.insert(id.clone()) {
                    ids.push(id);
                }
            }
            if ids.len() < 2 {
                o.note_vacuous_abox_axiom("DifferentIndividuals");
            }
            for k in 0..ids.len() {
                for l in (k + 1)..ids.len() {
                    o.add(Axiom::DifferentIndividuals(ids[k].clone(), ids[l].clone()));
                }
            }
        }
        "DLSafeRule" => {
            // DLSafeRule(Body(...) Head(...)). DL-safe: variables range only over
            // named individuals. Concrete-domain obligations are retained in
            // their own partition until an exact lowering handles them. The
            // object-worker admission still refuses uncovered source rules.
            let body = args.iter().find(|a| a.head() == Some("Body"));
            let head_n = args.iter().find(|a| a.head() == Some("Head"));
            if let (Some(b), Some(hd)) = (body, head_n) {
                if let (Some(mut bvec), Some(mut hvec)) =
                    (parse_rule_atoms(reg, b), parse_rule_atoms(reg, hd))
                {
                    // `owl:Nothing` and `owl:Thing` class atoms. A head atom over `owl:Nothing` makes the head false, the
                    // usual way to write a constraint (RO: two non-simple
                    // properties are disjoint). A head atom over `owl:Thing`
                    // always holds and is dropped beside other head atoms.
                    // A body atom over `owl:Thing` is dropped when another
                    // body atom binds its term (or the term is an individual).
                    // (Rules that say nothing are rare and stay as written, so
                    // that the count of source rules and parsed rules agrees.)
                    let mut false_head = false;
                    let mut dropped_head_vars: Vec<String> = Vec::new();
                    if hvec.iter().any(|a| matches!(a, RuleAtom::Class(Concept::Bottom, _))) {
                        for atom in &hvec {
                            collect_rule_object_vars(atom, &mut dropped_head_vars);
                        }
                        hvec.clear();
                        false_head = true;
                    } else if hvec.iter().any(|a| !matches!(a, RuleAtom::Class(Concept::Top, _))) {
                        for atom in &hvec {
                            if matches!(atom, RuleAtom::Class(Concept::Top, _)) {
                                collect_rule_object_vars(atom, &mut dropped_head_vars);
                            }
                        }
                        hvec.retain(|a| !matches!(a, RuleAtom::Class(Concept::Top, _)));
                    }
                    // Preserve the DL-safe universal domain `N_I(O)` of any
                    // head-only object variable that was removed above: when
                    // `N_I(O)` is empty, `∀y ∈ N_I(O). ⊥` is vacuously true,
                    // not an unconditional ground contradiction.
                    for var in dropped_head_vars {
                        if !bvec
                            .iter()
                            .chain(&hvec)
                            .any(|atom| rule_atom_mentions_object_var(atom, &var))
                        {
                            bvec.push(RuleAtom::Class(Concept::Top, RuleTerm::Var(var)));
                        }
                    }
                    for index in (0..bvec.len()).rev() {
                        let RuleAtom::Class(Concept::Top, term) = &bvec[index] else { continue };
                        let bound = match term {
                            RuleTerm::Ind(_) => true,
                            RuleTerm::Var(v) => bvec.iter().enumerate().any(|(other, atom)| {
                                other != index && rule_atom_binds(atom, v)
                            }),
                        };
                        if bound {
                            bvec.remove(index);
                        }
                    }
                    // An explicit empty head is false, unlike a nonempty
                    // SQWRL-only head whose observers project to no constraint.
                    if !hvec.is_empty()
                        || false_head
                        || matches!(hd, Node::List("Head", atoms) if atoms.is_empty())
                    {
                        if bvec.iter().chain(&hvec).any(|a| matches!(a,
                            RuleAtom::Data(..) | RuleAtom::Builtin(..) | RuleAtom::DataRange(..))) {
                            o.add(Axiom::DataRule(bvec, hvec));
                        } else {
                            o.add(Axiom::Rule(bvec, hvec));
                        }
                    }
                    // A nonempty head of SQWRL observers only constrains
                    // nothing; it is a query, not an axiom with content.
                    return Ok(());
                }
            }
            // A rule whose atoms cannot be represented is not encoded.
            o.drop_source_axiom("DLSafeRule");
        }
        "DataPropertyDomain" => {
            // domain(p) = C ≡ ∃p.⊤ ⊑ C
            o.add(Axiom::SubClassOf(
                Concept::Exists(
                    Role::Name(reg.short(op(&args, 0)?.as_atom().unwrap_or(""))),
                    Box::new(Concept::Top),
                ),
                cls(reg, op(&args, 1)?)?,
            ));
        }
        "ObjectPropertyDomain"
            if matches!(args.first(), Some(Node::Atom(_)))
                && complex_domain_operand(reg, args.get(1).copied()) =>
        {
            // domain(R) = C ≡ ∃R.⊤ ⊑ C. The simple (named-class) case stays on
            // the rbox path (byte-identical routing/clauses); only a COMPLEX
            // domain class on a NAMED role — previously dropped as
            // `complex-domain`, a real incompleteness (ore_ont_4827's
            // `domain(hasCase) = Adjective ⊔ ...`) — is clausified here through
            // the normal subclass encoding. `owl:Nothing` takes this path too:
            // the rbox path has no record for it, so `domain(R) = ⊥` used to
            // produce no clause and `∃R.⊤` stayed satisfiable.
            o.add(Axiom::SubClassOf(
                Concept::Exists(role_cls(reg, op(&args, 0)?)?, Box::new(Concept::Top)),
                cls(reg, op(&args, 1)?)?,
            ));
        }
        "ObjectPropertyRange"
            if matches!(args.first(), Some(Node::Atom(_)))
                && complex_domain_operand(reg, args.get(1).copied()) =>
        {
            // range(R) = C ≡ ⊤ ⊑ ∀R.C; complex-range case on a named role only,
            // and `owl:Nothing` (see the domain arm above).
            o.add(Axiom::SubClassOf(
                Concept::Top,
                Concept::Forall(role_cls(reg, op(&args, 0)?)?, Box::new(cls(reg, op(&args, 1)?)?)),
            ));
        }
        "ObjectPropertyDomain"
            if matches!(args.first(), Some(Node::List("ObjectInverseOf", _))) =>
        {
            // domain(R⁻) = C ≡ range(R) = C ≡ ⊤ ⊑ ∀R.C. Previously this fell
            // into the silent no-op arm below (the rbox pass only records a
            // `Fenced("inverse-role")`), so the axiom produced NO clause
            // anywhere — a real incompleteness (e.g. a missed unsatisfiability
            // when combined with ∃R.C ⊑ ⊥ and A ⊑ ∃R.⊤). Desugar to the
            // exactly equivalent direct-role range form, which the standard
            // subclass encoding captures; the rbox fence record stays, keeping
            // the EL fast path and the HT arms conservatively off.
            let inner = match args.first() {
                Some(Node::List(_, ia)) => ia.first().and_then(|x| x.as_atom()),
                _ => None,
            };
            if let Some(rname) = inner {
                let r = reg.short(rname);
                o.add(Axiom::SubClassOf(
                    Concept::Top,
                    Concept::Forall(Role::Name(r), Box::new(cls(reg, op(&args, 1)?)?)),
                ));
            }
        }
        "ObjectPropertyRange" if matches!(args.first(), Some(Node::List("ObjectInverseOf", _))) => {
            // range(R⁻) = C ≡ domain(R) = C ≡ ∃R.⊤ ⊑ C. Same silent-drop
            // history as the domain(R⁻) arm above; desugared to the exactly
            // equivalent direct-role domain form.
            let inner = match args.first() {
                Some(Node::List(_, ia)) => ia.first().and_then(|x| x.as_atom()),
                _ => None,
            };
            if let Some(rname) = inner {
                let r = reg.short(rname);
                o.add(Axiom::SubClassOf(
                    Concept::Exists(Role::Name(r), Box::new(Concept::Top)),
                    cls(reg, op(&args, 1)?)?,
                ));
            }
        }
        "Import" => {
            return Err(OutOfFragment(
                "owl:imports is not resolved; provide a self-contained ontology".into(),
            ));
        }
        "DisjointObjectProperties" => {
            // An inverted operand used to become the empty role name.
            let operands: Vec<&Node> = args.iter().copied().collect();
            let mut roles = property_axiom_roles(reg, &operands, o)?;
            // A set of properties: a repeated operand is not disjoint from itself.
            let mut seen = crate::fxhash::FxHashSet::default();
            roles.retain(|r| seen.insert(r.clone()));
            for left in 0..roles.len() {
                for right in (left + 1)..roles.len() {
                    o.add(Axiom::DisjointRoles(
                        roles[left].clone(),
                        roles[right].clone(),
                    ));
                }
            }
        }
        "Declaration"
        | "Prefix"
        | "Annotation"
        | "AnnotationAssertion"
        | "ObjectPropertyDomain"
        | "ObjectPropertyRange" => {
            // not part of the SROIQ core we validate here
        }
        // Data property axioms: data properties are abstracted as roles whose
        // fillers are data-node concepts (`__dt__…`), so the standard role
        // machinery captures their OWL semantics.  These were previously
        // dropped wholesale — a real incompleteness: ore_ont_6999's
        // `Distortion_Type_Affine ⊑ =2 affc2` with `Functional(affc2)` is
        // unsatisfiable, which the dropped functionality silently missed.
        "FunctionalDataProperty" => {
            o.add(Axiom::FunctionalRole(
                reg.short(op(&args, 0)?.as_atom().unwrap_or("")),
            ));
        }
        "SubDataPropertyOf" => {
            o.add(Axiom::RoleInclusion(
                reg.short(op(&args, 0)?.as_atom().unwrap_or("")),
                reg.short(op(&args, 1)?.as_atom().unwrap_or("")),
            ));
        }
        "EquivalentDataProperties" => {
            let ps: Vec<String> = args
                .iter()
                .map(|a| reg.short(a.as_atom().unwrap_or("")))
                .collect();
            for k in 0..ps.len().saturating_sub(1) {
                if ps[k] != ps[k + 1] {
                    o.add(Axiom::RoleInclusion(ps[k].clone(), ps[k + 1].clone()));
                    o.add(Axiom::RoleInclusion(ps[k + 1].clone(), ps[k].clone()));
                }
            }
        }
        "DisjointDataProperties" => {
            let mut ps: Vec<String> = Vec::with_capacity(args.len());
            let mut seen = crate::fxhash::FxHashSet::default();
            for a in &args {
                let p = reg.short(a.as_atom().unwrap_or(""));
                if seen.insert(p.clone()) {
                    ps.push(p);
                }
            }
            for i in 0..ps.len() {
                for j in (i + 1)..ps.len() {
                    o.add(Axiom::DisjointRoles(ps[i].clone(), ps[j].clone()));
                }
            }
        }
        "DataPropertyRange" => {
            // range(p) = D ≡ ⊤ ⊑ ∀p.D over the range's abstraction concept.
            // (data_range.rs separately derives the empty-range constraints;
            // DataPropertyDomain already has its own arm above.)
            // A universal range constrains nothing; an empty one gives
            // `⊤ ⊑ ∀p.⊥`, i.e. p has no value anywhere.
            let range = data_all(
                Role::Name(reg.short(op(&args, 0)?.as_atom().unwrap_or(""))),
                dt_concept(reg, op(&args, 1)?),
            );
            if range != Concept::Top {
                o.add(Axiom::SubClassOf(Concept::Top, range));
            }
        }
        "DatatypeDefinition" => {
            o.add(Axiom::EquivalentClasses(
                dt_concept(reg, op(&args, 0)?),
                dt_concept(reg, op(&args, 1)?),
            ));
        }
        other if other.starts_with("Data") || other == "HasKey" => {
            // Remaining datatype axioms and keys are not encoded. Dropping one
            // never invents a consequence but can lose an inconsistency, and an
            // inconsistent ontology entails every subsumption, so the drop is
            // counted and published with a consistent answer. Data-property
            // assertions (positive ones not converted, and negative ones) are
            // counted by their own carry path (`uncarried_data_assertions`).
            if !matches!(other, "DataPropertyAssertion" | "NegativeDataPropertyAssertion") {
                o.drop_source_axiom(other);
            }
        }
        // Annotation-property axioms constrain no logical entailment.
        "SubAnnotationPropertyOf" | "AnnotationPropertyDomain" | "AnnotationPropertyRange" => {}
        // OWL 2 Direct Semantics: `NegativeDataPropertyAssertion(p a v)` holds
        // iff `a` is an instance of `¬DataHasValue(p v)`. Carried as that
        // class assertion under the same conditions as the positive form, with
        // its own literal: it observes the identity of `v`, so it blocks the
        // literal-profile abstraction.
        "NegativeDataPropertyAssertion"
            if data_assertion_as_class_enabled()
                && args.len() >= 3
                && matches!(op(&args, 0)?, Node::Atom(_))
                && matches!(op(&args, 1)?, Node::Atom(_)) =>
        {
            let refs: Vec<&Node> = std::iter::once(op(&args, 0)?).chain(args[2..].iter().copied()).collect();
            if let Some((_, used)) = glue_literal_resolved(&refs, 1, reg.prefixes()) {
                if refs.len() == 1 + used {
                    let role = Role::Name(reg.short(op(&args, 0)?.as_atom().unwrap_or("")));
                    let value = dt_value_concept(reg, &refs, 1);
                    let individual = reg.short(op(&args, 1)?.as_atom().unwrap_or(""));
                    o.add_negative_data_assertion(Axiom::ConceptAssertion(
                        Concept::Not(Box::new(Concept::Exists(role, Box::new(value)))),
                        individual,
                    ));
                }
            }
        }
        // Counted by the data-assertion carry path (`uncarried_data_assertions`).
        "NegativeDataPropertyAssertion" => {}
        other => {
            // Any other axiom kind is not represented: count it.
            o.drop_source_axiom(other);
        }
    }
    Ok(())
}

/// Stream the children of every top-level `Ontology(...)` node: each child is
/// parsed, handed to `f`, and dropped, so peak memory is one axiom subtree
/// instead of the whole document AST. Non-`Ontology` top-level nodes
/// (`Prefix(...)` etc.) are parsed with the same strictness and discarded.
///
/// (A valid OFN document has exactly one `Ontology(...)` node; like the old
/// whole-tree parser this walks all of them.)
pub fn for_each_ontology_child<'a, F>(text: &'a str, mut f: F) -> Result<(), OutOfFragment>
where
    F: FnMut(&Node<'a>) -> Result<(), OutOfFragment>,
{
    let perr = |e: String| OutOfFragment(format!("parse error: {}", e));
    let mut p = Parser::new(text);
    while p.peek().is_some() {
        let t = p.next_tok().unwrap();
        if t == "(" {
            return Err(perr("unexpected (".to_string()));
        }
        if p.peek() == Some("(") {
            p.next_tok(); // consume '('
            let streamed = t == "Ontology";
            while p.peek() != Some(")") {
                if p.peek().is_none() {
                    return Err(perr("unexpected end of input".to_string()));
                }
                let node = p.parse().map_err(perr)?;
                if streamed {
                    check_operands(&node)?;
                    f(&node)?;
                }
            }
            p.next_tok(); // consume ')'
        }
        // bare atom at top level: ignored (matches the old parser, which built
        // a Node::Atom and skipped it)
    }
    Ok(())
}

/// Port of `parse_ontology`'s axiom pass: build the SROIQ `Ontology` by
/// streaming over the document.
pub fn parse_axioms(reg: &mut IriRegistry, text: &str) -> Result<Ontology, OutOfFragment> {
    parse_axioms_observed(reg, text, |_| {})
}

/// Build the SROIQ ontology while exposing each zero-copy source node to a
/// read-only observer in the same streaming pass.  The routing profiler uses
/// this hook to finish its source-only feature vector *before* normalisation;
/// no document AST, token vector, or third parse is introduced.
pub fn parse_axioms_observed<'a, F>(
    reg: &mut IriRegistry,
    text: &'a str,
    mut observe: F,
) -> Result<Ontology, OutOfFragment>
where
    F: FnMut(&Node<'a>),
{
    parse_axioms_observed_filtered(reg, text, |node| {
        observe(node);
        true
    })
}

/// Build the ontology while allowing a source-certified caller to omit an
/// axiom from the rich syntax representation. The callback still sees every
/// source node and decides only whether [`add_axiom`] should materialise it.
/// Callers must reparse without filtering unless their completed source
/// certificate proves the omission semantics-preserving.
pub fn parse_axioms_observed_filtered<'a, F>(
    reg: &mut IriRegistry,
    text: &'a str,
    observe_and_retain: F,
) -> Result<Ontology, OutOfFragment>
where
    F: FnMut(&Node<'a>) -> bool,
{
    let mut o = Ontology::new();
    parse_axioms_filtered_into(reg, text, &mut o, observe_and_retain)?;
    Ok(o)
}

/// Append selected source axioms to an existing ontology in one streaming
/// pass. This is used when a speculative source-certified omission fails: the
/// first pass has already materialised the retained partition, so recovery
/// only needs to add the omitted partition. Keeping the same IRI registry and
/// [`Ontology::add`] duplicate suppression gives the same syntax object as a
/// complete recovery parse without rebuilding the retained axioms.
pub fn parse_axioms_filtered_into<'a, F>(
    reg: &mut IriRegistry,
    text: &'a str,
    ontology: &mut Ontology,
    mut retain: F,
) -> Result<(), OutOfFragment>
where
    F: FnMut(&Node<'a>) -> bool,
{
    reg.load_prefixes_from_source(text);
    for_each_ontology_child(text, |node| {
        if retain(node) {
            add_axiom(reg, ontology, node)?;
        }
        Ok(())
    })?;
    // Keys distinguish values across subjects and rules can compare them,
    // which the literal-profile abstraction does not preserve; the parser
    // may drop both, so screen the source (only when the conversion is
    // requested).
    if data_assertion_as_class_enabled()
        && super::sexpr::has_any_keyword_call(text, &["HasKey", "DLSafeRule"])
    {
        ontology.block_literal_abstraction();
    }
    ontology.commit_data_assertions_as_class(data_assertion_literal_cap());
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        let projected_short = ontology.take_projected_data_assertions();
        if !projected_short.is_empty() {
            let mut projected_full: Vec<(String, String, String)> = projected_short
                .into_iter()
                .map(|(ind, prop, lit)| (reg.full_iri(&ind), reg.full_iri(&prop), lit))
                .collect();
            projected_full.sort();
            projected_full.dedup();
            crate::orchestrate::model_export::append_projected_data_assertions(&projected_full);
            ontology.set_projected_data_assertions(projected_full);
        }
    }
    add_bottom_property_axioms(reg, ontology);
    Ok(())
}

/// `owl:bottomDataProperty` and `owl:bottomObjectProperty` relate nothing
/// (OWL 2 Direct Semantics, Table 4), but the parser maps each to an ordinary
/// role name. When the source uses either builtin, compute the backward
/// closure of empty roles through `RoleInclusion` and `InverseRoles` and add
/// `∃r.⊤ ⊑ ⊥` (plus `∃r⁻.⊤ ⊑ ⊥` for object roles) for every entailed empty
/// role. If any empty object role is also asserted reflexive or instantiated
/// by a role assertion, emit `⊤ ⊑ ⊥`. Sources that mention neither builtin are
/// unchanged.
fn add_bottom_property_axioms(reg: &IriRegistry, ontology: &mut Ontology) {
    use std::collections::{BTreeMap, BTreeSet};

    let empty = |role: Role| {
        Axiom::SubClassOf(
            Concept::Exists(role, Box::new(Concept::Top)),
            Concept::Bottom,
        )
    };
    let bot_data = reg.assigned_abs(super::iri::OWL_BOTTOM_DATA_PROPERTY_IRI);
    let bot_obj = reg.assigned_abs(super::iri::OWL_BOTTOM_OBJECT_PROPERTY_IRI);
    if bot_data.is_none() && bot_obj.is_none() {
        return;
    }

    let mut rev_sub: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut inv_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut reflexive: BTreeSet<String> = BTreeSet::new();
    let mut asserted_roles: BTreeSet<String> = BTreeSet::new();
    for ax in ontology.rbox() {
        match ax {
            Axiom::RoleInclusion(sub, sup) => {
                rev_sub.entry(sup.clone()).or_default().push(sub.clone());
            }
            Axiom::InverseRoles(a, b) => {
                inv_adj.entry(a.clone()).or_default().push(b.clone());
                inv_adj.entry(b.clone()).or_default().push(a.clone());
            }
            Axiom::ReflexiveRole(r) => {
                reflexive.insert(r.clone());
            }
            _ => {}
        }
    }
    for ax in ontology.abox() {
        if let Axiom::RoleAssertion(r, _, _) = ax {
            asserted_roles.insert(r.clone());
        }
    }

    let mut added_axioms: Vec<Axiom> = Vec::new();
    let mut inconsistent = false;

    if let Some(name) = bot_data {
        let mut empty_data: BTreeSet<String> = BTreeSet::new();
        empty_data.insert(name.to_string());
        let mut work = vec![name.to_string()];
        while let Some(cur) = work.pop() {
            if let Some(subs) = rev_sub.get(&cur) {
                for sub in subs {
                    if empty_data.insert(sub.clone()) {
                        work.push(sub.clone());
                    }
                }
            }
        }
        for r in empty_data {
            added_axioms.push(empty(Role::Name(r)));
        }
    }

    if let Some(name) = bot_obj {
        let mut empty_obj: BTreeSet<String> = BTreeSet::new();
        empty_obj.insert(name.to_string());
        let mut work = vec![name.to_string()];
        while let Some(cur) = work.pop() {
            if let Some(subs) = rev_sub.get(&cur) {
                for sub in subs {
                    if empty_obj.insert(sub.clone()) {
                        work.push(sub.clone());
                    }
                }
            }
            if let Some(invs) = inv_adj.get(&cur) {
                for inv in invs {
                    if empty_obj.insert(inv.clone()) {
                        work.push(inv.clone());
                    }
                }
            }
        }
        for r in &empty_obj {
            if reflexive.contains(r) || asserted_roles.contains(r) {
                inconsistent = true;
            }
            added_axioms.push(empty(Role::Name(r.clone())));
            added_axioms.push(empty(Role::Inverse(r.clone())));
        }
    }

    for ax in added_axioms {
        ontology.add(ax);
    }
    if inconsistent {
        ontology.add(Axiom::SubClassOf(Concept::Top, Concept::Bottom));
    }
}

/// Positive data-property assertions are carried as `DataHasValue` class
/// assertions only on request (`KM_DATA_ASSERTION_AS_CLASS`), which the
/// orchestrator sets inside the bounded native-bridge attempt. Every other
/// frontend pass leaves them unsupported, exactly as before.
fn data_assertion_as_class_enabled() -> bool {
    #[cfg(test)]
    if let Some(enabled) = TEST_DATA_ASSERTION_AS_CLASS.with(|flag| flag.get()) {
        return enabled;
    }
    std::env::var_os("KM_DATA_ASSERTION_AS_CLASS").is_some_and(|value| value != "0")
}

#[cfg(test)]
thread_local! {
    /// Test-only, thread-local stand-in for `KM_DATA_ASSERTION_AS_CLASS`, so
    /// tests do not mutate the environment seen by concurrent tests.
    static TEST_DATA_ASSERTION_AS_CLASS: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Largest number of distinct literals the conversion may introduce
/// (`KM_DATA_ASSERTION_LITERAL_CAP`, default 512). The datatype relation
/// clauses are pairwise in the value vocabulary.
fn data_assertion_literal_cap() -> usize {
    std::env::var("KM_DATA_ASSERTION_LITERAL_CAP")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(512)
}

/// Source-level ABox axiom screen. This is used only to avoid constructing a
/// representation that a later complete source certificate may discard. It
/// is not itself a semantic admission test.
pub fn is_abox_axiom_node(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::List(
            "ClassAssertion"
                | "ObjectPropertyAssertion"
                | "NegativeObjectPropertyAssertion"
                | "DataPropertyAssertion"
                | "NegativeDataPropertyAssertion"
                | "SameIndividual"
                | "DifferentIndividuals",
            _
        )
    )
}

/// If `node` is `Declaration(annotation* Class(<name>))`, return the raw class token.
/// (Port of the match inside `declared_classes`; the `reg.short` call is
/// deferred to the caller so the registry call order — all rbox shorts, then
/// all declared shorts — matches the old two-sweep code exactly.)
pub fn declared_class_node<'a>(node: &Node<'a>) -> Option<&'a str> {
    if let Node::List(h, args) = node {
        if *h == "Declaration" {
            // Annotations come before the entity.
            let entity = args.iter().find(|arg| arg.head() != Some("Annotation"));
            if let Some(Node::List("Class", cargs)) = entity {
                return cargs.first().and_then(Node::as_atom);
            }
        }
    }
    None
}

#[cfg(test)]
mod axiom_drop_regression_tests {
    use super::*;
    use crate::frontend::syntax::{mk_or, Axiom, Concept, Role};

    fn axioms(txt: &str) -> Vec<Axiom> {
        let mut reg = IriRegistry::new();
        let o = parse_axioms(&mut reg, txt).expect("parse");
        o.tbox().chain(o.rbox()).chain(o.abox()).cloned().collect()
    }

    fn parse_with_data_assertion_conversion(enabled: bool, text: &str) -> Ontology {
        TEST_DATA_ASSERTION_AS_CLASS.with(|flag| flag.set(Some(enabled)));
        let ontology = parse_axioms(&mut IriRegistry::new(), text).expect("parse");
        TEST_DATA_ASSERTION_AS_CLASS.with(|flag| flag.set(None));
        ontology
    }

    #[test]
    fn data_assertions_stay_unconverted_unless_requested() {
        let _test_env = crate::test_env::read();
        let text = "Ontology(DataPropertyAssertion(<p> <a> \"1\"^^xsd:integer))";
        let ontology = parse_with_data_assertion_conversion(false, text);
        assert_eq!(ontology.data_assertions_as_class(), 0);
        assert_eq!(ontology.abox().count(), 0);
    }

    #[test]
    fn literal_existential_is_the_unqualified_min_cardinality() {
        let _test_env = crate::test_env::read();
        for literal in ["rdfs:Literal", "<http://www.w3.org/2000/01/rdf-schema#Literal>"] {
            let mut registry = IriRegistry::new();
            let text = format!(
                "Ontology(SubClassOf(<A> DataSomeValuesFrom(<p> {literal})) \
                 SubClassOf(<B> DataMinCardinality(1 <p>)))"
            );
            let ontology = parse_axioms(&mut registry, &text).unwrap();
            let sups: Vec<&Concept> = ontology.tbox().map(|axiom| match axiom {
                Axiom::SubClassOf(_, sup) => sup,
                other => panic!("unexpected axiom {other:?}"),
            }).collect();
            assert_eq!(sups.len(), 2);
            assert_eq!(sups[0], sups[1], "{literal}");
            assert_eq!(sups[0], &Concept::AtLeast(1, Role::Name("p".into()), Box::new(Concept::Top)));
        }
        // Other data ranges keep their datatype filler.
        let mut registry = IriRegistry::new();
        let ontology = parse_axioms(&mut registry,
            "Ontology(SubClassOf(<A> DataSomeValuesFrom(<p> xsd:integer)))").unwrap();
        assert!(matches!(ontology.tbox().next(),
            Some(Axiom::SubClassOf(_, Concept::Exists(_, filler))) if **filler == Concept::Name("__dt__integer".into())));
    }

    #[test]
    fn empty_and_universal_data_ranges_simplify_their_restrictions() {
        let _test_env = crate::test_env::read();
        let sup = |body: &str| {
            let mut registry = IriRegistry::new();
            let ontology = parse_axioms(&mut registry, &format!("Ontology(SubClassOf(<A> {body}))")).unwrap();
            let sup = match ontology.tbox().next() {
                Some(Axiom::SubClassOf(_, sup)) => sup.clone(),
                other => panic!("unexpected axiom {other:?}"),
            };
            sup
        };
        let p = || Role::Name("p".into());
        let has = Concept::AtLeast(1, p(), Box::new(Concept::Top));
        for empty in ["DataComplementOf(rdfs:Literal)", "DataIntersectionOf(xsd:integer xsd:string)"] {
            assert_eq!(sup(&format!("DataSomeValuesFrom(<p> {empty})")), Concept::Bottom, "{empty}");
            assert_eq!(sup(&format!("DataAllValuesFrom(<p> {empty})")),
                Concept::Forall(p(), Box::new(Concept::Bottom)), "{empty}");
            assert_eq!(sup(&format!("DataMinCardinality(2 <p> {empty})")), Concept::Bottom, "{empty}");
            assert_eq!(sup(&format!("DataMinCardinality(0 <p> {empty})")), Concept::Top, "{empty}");
            assert_eq!(sup(&format!("DataMaxCardinality(0 <p> {empty})")), Concept::Top, "{empty}");
            assert_eq!(sup(&format!("DataExactCardinality(1 <p> {empty})")), Concept::Bottom, "{empty}");
        }
        for universal in ["rdfs:Literal", "DataUnionOf(xsd:integer DataComplementOf(xsd:integer))"] {
            assert_eq!(sup(&format!("DataSomeValuesFrom(<p> {universal})")), has, "{universal}");
            assert_eq!(sup(&format!("DataAllValuesFrom(<p> {universal})")), Concept::Top, "{universal}");
            assert_eq!(sup(&format!("DataMaxCardinality(1 <p> {universal})")), sup("DataMaxCardinality(1 <p>)"));
            assert_eq!(sup(&format!("DataExactCardinality(1 <p> {universal})")), sup("DataExactCardinality(1 <p>)"));
        }
        // A universal range axiom constrains nothing; an empty one forbids values.
        let mut registry = IriRegistry::new();
        let ontology = parse_axioms(&mut registry,
            "Ontology(DataPropertyRange(<p> rdfs:Literal) DataPropertyRange(<q> DataComplementOf(rdfs:Literal)))").unwrap();
        let axioms: Vec<_> = ontology.tbox().cloned().collect();
        assert_eq!(axioms, vec![Axiom::SubClassOf(Concept::Top,
            Concept::Forall(Role::Name("q".into()), Box::new(Concept::Bottom)))]);
    }

    #[test]
    fn bottom_data_property_has_no_values() {
        let _test_env = crate::test_env::read();
        let mut registry = IriRegistry::new();
        let ontology = parse_axioms(&mut registry,
            "Ontology(SubDataPropertyOf(<p> owl:bottomDataProperty))").unwrap();
        let name = registry.assigned("owl:bottomDataProperty").unwrap().to_string();
        assert!(ontology.tbox().any(|axiom| *axiom == Axiom::SubClassOf(
            Concept::Exists(Role::Name(name.clone()), Box::new(Concept::Top)), Concept::Bottom)));
        let mut registry = IriRegistry::new();
        let ontology = parse_axioms(&mut registry, "Ontology(SubClassOf(<A> DataMinCardinality(1 <p>)))").unwrap();
        assert_eq!(ontology.tbox().count(), 1);
    }

    /// Reviewer finding F2 (2.1.5): the abbreviated and the full spelling of a
    /// literal are one literal; nothing else about a literal is made equal.
    #[test]
    fn a_literal_in_two_spellings_is_one_expression() {
        let _test_env = crate::test_env::read();
        let prefixes = crate::frontend::iri::parse_prefixes("Prefix(:=<urn:t:>)\nOntology()").unwrap();
        let key = |text: &str| {
            let mut parser = crate::frontend::sexpr::Parser::new(text);
            structural_key(&parser.parse().unwrap(), &prefixes)
        };
        for (first, second) in [
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"^^xsd:string)"),
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"^^<http://www.w3.org/2001/XMLSchema#string>)"),
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a@\"^^rdf:PlainLiteral)"),
            ("DataHasValue(:p \"a\"@en)", "DataHasValue(:p \"a@en\"^^rdf:PlainLiteral)"),
            ("DataHasValue(:p \"x@y\"@en)", "DataHasValue(:p \"x@y@en\"^^rdf:PlainLiteral)"),
            ("DataHasValue(:p \"a \\\" b\")", "DataHasValue(:p \"a \\\" b\"^^xsd:string)"),
            ("DataSomeValuesFrom(:p DataOneOf(\"a\" \"b\"))", "DataSomeValuesFrom(:p DataOneOf(\"b\"^^xsd:string \"a\"))"),
            ("DataSomeValuesFrom(:p DataOneOf(\"a\"))", "DataSomeValuesFrom(:p DataOneOf(\"a\" \"a\"^^xsd:string))"),
        ] {
            assert_eq!(key(first), key(second), "{first} / {second}");
        }
        for (first, second) in [
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"@en)"),
            ("DataHasValue(:p \"a\"@en)", "DataHasValue(:p \"a\"@EN)"),
            ("DataHasValue(:p \"a\"@en)", "DataHasValue(:p \"a@en\")"),
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"^^xsd:token)"),
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"^^<urn:t:string>)"),
            ("DataHasValue(:p \"1\"^^xsd:integer)", "DataHasValue(:p \"01\"^^xsd:integer)"),
            ("DataHasValue(:p \"true\"^^xsd:boolean)", "DataHasValue(:p \"1\"^^xsd:boolean)"),
            ("DataHasValue(:p \"1\"^^xsd:integer)", "DataHasValue(:p \"1\"^^xsd:int)"),
            ("DataHasValue(:p \"a\")", "DataHasValue(:p \"a\"^^rdf:PlainLiteral)"),
        ] {
            assert_ne!(key(first), key(second), "{first} / {second}");
        }
    }

    /// Reviewer finding F1 (2.1.5): repeats among the operands of a disjointness
    /// are decided on the source expressions, not on what they simplify to.
    #[test]
    fn disjoint_operands_are_compared_as_written() {
        let _test_env = crate::test_env::read();
        let axioms = |body: &str| {
            let mut registry = IriRegistry::new();
            let text = format!("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\nPrefix(:=<urn:t:>)\nOntology({body})");
            let ontology = parse_axioms(&mut registry, &text).unwrap();
            let name = |n: &str| Concept::Name(registry.assigned(n).map(str::to_string).unwrap_or_else(|| n.to_string()));
            let (a, b, d) = (name("<urn:t:A>"), name("<urn:t:B>"), name("<urn:t:D>"));
            let all: Vec<Axiom> = ontology.tbox().cloned().collect();
            (all, a, b, d)
        };
        let empty = |all: &[Axiom], c: &Concept| {
            all.iter().any(|ax| matches!(ax, Axiom::DisjointClasses(x, y) if (x == c && *y == Concept::Top) || (y == c && *x == Concept::Top)))
        };
        let disjoint = |all: &[Axiom], c: &Concept, d: &Concept| {
            all.iter().any(|ax| matches!(ax, Axiom::DisjointClasses(x, y) if (x == c && y == d) || (x == d && y == c)))
        };
        // Different expressions with the same members: the class is empty.
        for other in [
            "ObjectIntersectionOf(:A owl:Thing)",
            "ObjectUnionOf(:A owl:Nothing)",
            "ObjectIntersectionOf(:A :A)",
            "ObjectUnionOf(:A :A)",
            "ObjectIntersectionOf(:A ObjectUnionOf(:A owl:Nothing))",
        ] {
            for body in [
                format!("DisjointClasses(:A {other} :B)"),
                format!("DisjointClasses({other} :B :A)"),
                format!("DisjointClasses(:A {other})"),
                format!("DisjointUnion(:D :A {other})"),
                format!("DisjointUnion(:D :B {other} :A)"),
            ] {
                let (all, a, b, _) = axioms(&body);
                assert!(empty(&all, &a), "{body}: {all:?}");
                assert!(!empty(&all, &b), "{body}: {all:?}");
                if body.contains(":B") {
                    assert!(disjoint(&all, &a, &b), "{body}: {all:?}");
                }
            }
        }
        // The same expression again: one operand, as before.
        for body in [
            "DisjointClasses(:B :A :A)",
            "DisjointClasses(:B :A <urn:t:A>)",
            "DisjointClasses(:B ObjectIntersectionOf(:A :D) ObjectIntersectionOf(:D :A))",
            "DisjointClasses(:B ObjectIntersectionOf(:A :D) ObjectIntersectionOf(:D :A :D))",
            "DisjointClasses(:B ObjectUnionOf(:A :D) ObjectUnionOf(:D :A))",
            "DisjointClasses(:B ObjectMinCardinality(1 :r) ObjectMinCardinality(01 :r owl:Thing))",
            "DisjointClasses(:B ObjectSomeValuesFrom(:r ObjectIntersectionOf(:A :D)) ObjectSomeValuesFrom(:r ObjectIntersectionOf(:D :A)))",
            "DisjointUnion(:D :B :A :A)",
        ] {
            let (all, ..) = axioms(body);
            assert!(
                !all.iter().any(|ax| matches!(ax, Axiom::DisjointClasses(x, y) if x == y || *x == Concept::Top || *y == Concept::Top)),
                "{body}: {all:?}"
            );
            assert_eq!(all.iter().filter(|ax| matches!(ax, Axiom::DisjointClasses(..))).count(), 1, "{body}: {all:?}");
        }
        // One operand left: owl:Thing is added (OWL API), unchanged.
        let (all, a, ..) = axioms("DisjointClasses(:A :A)");
        assert!(empty(&all, &a));
        // Not the same expression although the order is the only difference: a chain is a list.
        let (all, ..) = axioms("DisjointClasses(ObjectSomeValuesFrom(:r :A) ObjectSomeValuesFrom(:s :A))");
        assert_eq!(all.len(), 1);
    }

    #[test]
    fn nothing_domain_and_range_make_the_property_empty() {
        let _test_env = crate::test_env::read();
        for nothing in ["owl:Nothing", "<http://www.w3.org/2002/07/owl#Nothing>"] {
            let mut registry = IriRegistry::new();
            let text = format!(
                "Ontology(ObjectPropertyDomain(<e> {nothing}) ObjectPropertyRange(<f> {nothing}) \
                 ObjectPropertyDomain(<g> owl:Thing) ObjectPropertyDomain(<h> <C>))"
            );
            let ontology = parse_axioms(&mut registry, &text).unwrap();
            let axioms: Vec<&Axiom> = ontology.tbox().collect();
            let e = Role::Name(registry.assigned("e").unwrap().to_string());
            let f = Role::Name(registry.assigned("f").unwrap().to_string());
            assert!(axioms.contains(&&Axiom::SubClassOf(
                Concept::Exists(e, Box::new(Concept::Top)), Concept::Bottom)), "{axioms:?}");
            assert!(axioms.contains(&&Axiom::SubClassOf(
                Concept::Top, Concept::Forall(f, Box::new(Concept::Bottom)))), "{axioms:?}");
            // `owl:Thing` and a named class stay on the rbox path.
            assert_eq!(axioms.len(), 2, "{axioms:?}");
        }
    }

    #[test]
    fn bottom_object_property_has_no_fillers() {
        let _test_env = crate::test_env::read();
        let mut registry = IriRegistry::new();
        let ontology = parse_axioms(&mut registry,
            "Ontology(SubObjectPropertyOf(<r> owl:bottomObjectProperty))").unwrap();
        let name = registry.assigned("owl:bottomObjectProperty").unwrap().to_string();
        for role in [Role::Name(name.clone()), Role::Inverse(name.clone())] {
            assert!(ontology.tbox().any(|axiom| *axiom == Axiom::SubClassOf(
                Concept::Exists(role.clone(), Box::new(Concept::Top)), Concept::Bottom)));
        }
        let mut registry = IriRegistry::new();
        let ontology = parse_axioms(&mut registry, "Ontology(SubClassOf(<A> ObjectMinCardinality(1 <r>)))").unwrap();
        assert_eq!(ontology.tbox().count(), 1);
    }

    #[test]
    fn requested_data_assertion_becomes_its_has_value_class_assertion() {
        let _test_env = crate::test_env::read();
        // The existential use of `p` keeps it out of the object-level
        // projection (`value_projection`), which would carry these
        // assertions without class assertions.
        let text = "Ontology(SubClassOf(DataSomeValuesFrom(<p> xsd:integer) <D>) \
                    DataPropertyAssertion(<p> <a> \"1\"^^xsd:integer) \
                    DataPropertyAssertion(<p> <b> \"2\"^^xsd:integer))";
        let ontology = parse_with_data_assertion_conversion(true, text);
        assert_eq!(ontology.data_assertions_as_class(), 2);
        let mut registry = IriRegistry::new();
        let explicit = parse_axioms(&mut registry,
            "Ontology(SubClassOf(DataSomeValuesFrom(<p> xsd:integer) <D>) \
             ClassAssertion(DataHasValue(<p> \"1\"^^xsd:integer) <a>) \
             ClassAssertion(DataHasValue(<p> \"2\"^^xsd:integer) <b>))").unwrap();
        assert_eq!(ontology.abox().collect::<Vec<_>>(), explicit.abox().collect::<Vec<_>>());
    }

    #[test]
    fn repeated_data_assertion_counts_every_source_occurrence() {
        let _test_env = crate::test_env::read();
        // The uncarried count subtracts this from the source occurrence
        // count, so a repeated assertion must not read as dropped (fr217).
        let text = "Ontology(DataPropertyAssertion(<p> <a> \"1\"^^xsd:integer) \
                    DataPropertyAssertion(<p> <a> \"1\"^^xsd:integer))";
        // Value projection (no TBox use of `p`).
        let ontology = parse_with_data_assertion_conversion(true, text);
        assert_eq!(ontology.data_assertions_as_class(), 2);
        // Class-assertion conversion (an existential use of `p`).
        let text = "Ontology(SubClassOf(DataHasValue(<p> \"1\"^^xsd:integer) <D>) \
                    DataPropertyAssertion(<p> <a> \"1\"^^xsd:integer) \
                    DataPropertyAssertion(<p> <a> \"1\"^^xsd:integer))";
        let ontology = parse_with_data_assertion_conversion(true, text);
        assert_eq!(ontology.data_assertions_as_class(), 2);
        assert_eq!(ontology.data_assertion_class_axioms(), 1);
        assert_eq!(ontology.abox().count(), 1);
    }

    #[test]
    fn data_assertion_literal_cap_never_declines() {
        let _test_env = crate::test_env::read();
        let mut ontology = Ontology::new();
        // An existential use of `p` keeps it out of the object-level
        // projection, so the assertions are carried as class assertions.
        ontology.add(Axiom::SubClassOf(
            Concept::Exists(Role::Name("p".into()), Box::new(Concept::Name("__dt__val__1".into()))),
            Concept::Name("D".into()),
        ));
        let assertion = |individual: &str, value: &str| Axiom::ConceptAssertion(
            Concept::Exists(Role::Name("p".into()), Box::new(Concept::Name(format!("__dt__val__{value}")))),
            individual.into(),
        );
        ontology.defer_data_assertion_as_class(assertion("a", "1"), "1".into());
        ontology.defer_data_assertion_as_class(assertion("b", "1"), "1".into());
        ontology.commit_data_assertions_as_class(1);
        assert_eq!(ontology.data_assertions_as_class(), 2);
        // Above the cap every literal keeps its identity (until v1.5.4 the
        // conversion declined here and for every later call).
        ontology.defer_data_assertion_as_class(assertion("c", "2"), "2".into());
        ontology.commit_data_assertions_as_class(1);
        ontology.defer_data_assertion_as_class(assertion("d", "1"), "1".into());
        ontology.commit_data_assertions_as_class(1);
        assert_eq!(ontology.data_assertions_as_class(), 4);
        assert_eq!(ontology.abox().count(), 4);
    }

    #[test]
    fn unconstrained_data_properties_are_projected_away() {
        let _test_env = crate::test_env::read();
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(
            Concept::Exists(Role::Name("p".into()), Box::new(Concept::Top)),
            Concept::Name("D".into()),
        ));
        let assertion = |individual: &str, value: &str| Axiom::ConceptAssertion(
            Concept::Exists(Role::Name("p".into()), Box::new(Concept::Name(format!("__dt__val__{value}")))),
            individual.into(),
        );
        ontology.defer_data_assertion_as_class(assertion("a", "\"1\"^^xsd:integer"), "\"1\"^^xsd:integer".into());
        ontology.commit_data_assertions_as_class(512);
        // Only the domain remains: `a : D`; nothing is uncarried.
        assert_eq!(ontology.data_assertions_as_class(), 1);
        let abox: Vec<String> = ontology.abox().map(|a| format!("{a:?}")).collect();
        assert_eq!(abox, vec![format!("{:?}", Axiom::ConceptAssertion(Concept::Name("D".into()), "a".into()))]);
    }

    #[test]
    fn data_assertions_above_the_cap_are_carried_by_profile() {
        let _test_env = crate::test_env::read();
        let value = |v: &str| Concept::Name(format!("__dt__val__\"{v}\"^^xsd:integer"));
        let assertion = |individual: &str, v: &str| Axiom::ConceptAssertion(
            Concept::Exists(Role::Name("p".into()), Box::new(value(v))), individual.into());
        let literal = |v: &str| format!("\"{v}\"^^xsd:integer");
        let build = |extra: Option<Axiom>| {
            let mut ontology = Ontology::new();
            // The TBox observes the token 1 and the range xsd:integer.
            ontology.add(Axiom::SubClassOf(Concept::Exists(Role::Name("p".into()), Box::new(value("1"))),
                Concept::Name("D".into())));
            ontology.add(Axiom::SubClassOf(Concept::Top,
                Concept::Forall(Role::Name("p".into()), Box::new(Concept::Name("__dt__integer".into())))));
            if let Some(axiom) = extra { ontology.add(axiom); }
            for (individual, v) in [("a", "1"), ("a", "2"), ("b", "3"), ("c", "2"), ("c", "4")] {
                ontology.defer_data_assertion_as_class(assertion(individual, v), literal(v));
            }
            ontology.commit_data_assertions_as_class(2);
            ontology
        };
        // Four literals over a cap of two: 1 keeps its identity (a token),
        // 2, 3 and 4 share the representative 2. Every source assertion is
        // carried; c's two values become one class assertion.
        let ontology = build(None);
        assert_eq!(ontology.data_assertions_as_class(), 5);
        assert_eq!(ontology.data_assertion_class_axioms(), 4);
        let abox: std::collections::BTreeSet<String> = ontology.abox().map(|a| format!("{a:?}")).collect();
        let expected: std::collections::BTreeSet<String> = [("a", "1"), ("a", "2"), ("b", "2"), ("c", "2")]
            .iter().map(|(i, v)| format!("{:?}", assertion(i, v))).collect();
        assert_eq!(abox, expected);
        // Counting on the property blocks the abstraction: every literal
        // keeps its identity (until v1.5.4 the conversion declined).
        let ontology = build(Some(Axiom::FunctionalRole("p".into())));
        assert_eq!(ontology.data_assertions_as_class(), 5);
        assert_eq!(ontology.abox().count(), 5);
    }

    #[test]
    fn positive_inverse_assertion_matches_swapped_named_assertion() {
        let _test_env = crate::test_env::read();
        let mut registry = IriRegistry::new();
        let inverse = parse_axioms(&mut registry,
            "Ontology(ObjectPropertyAssertion(ObjectInverseOf(<r>) <a> <b>))").unwrap();
        let named = parse_axioms(&mut registry,
            "Ontology(ObjectPropertyAssertion(<r> <b> <a>))").unwrap();
        assert_eq!(inverse.abox().collect::<Vec<_>>(), named.abox().collect::<Vec<_>>());
        assert!(parse_axioms(&mut registry,
            "Ontology(ObjectPropertyAssertion(ObjectInverseOf(<r> <s>) <a> <b>))").is_err());
    }

    #[test]
    fn filtered_parser_observes_but_does_not_materialize_abox_nodes() {
        let _test_env = crate::test_env::read();
        let text = "Ontology(SubClassOf(<A> <B>) ClassAssertion(<A> <a>) \
                    ObjectPropertyAssertion(<r> <a> <b>))";
        let mut reg = IriRegistry::new();
        let mut observed_abox = 0;
        let ontology = parse_axioms_observed_filtered(&mut reg, text, |node| {
            if is_abox_axiom_node(node) {
                observed_abox += 1;
                false
            } else {
                true
            }
        })
        .expect("filtered source");
        assert_eq!(observed_abox, 2);
        assert_eq!(ontology.tbox().count(), 1);
        assert_eq!(ontology.abox().count(), 0);
    }

    #[test]
    fn appending_omitted_abox_matches_complete_recovery_parse() {
        let _test_env = crate::test_env::read();
        let text = "Ontology(\
            ClassAssertion(ObjectSomeValuesFrom(<r> <C>) <a>) \
            SubClassOf(<C> <D>) \
            ObjectPropertyAssertion(<s> <a> <b>) \
            SubObjectPropertyOf(<s> <t>) \
            DifferentIndividuals(<a> <b>))";

        let retained = |node: &Node<'_>| !is_abox_axiom_node(node);

        // Historical recovery rebuilt the complete ontology after the filtered
        // pass, while retaining the registry populated by that first pass.
        let mut old_reg = IriRegistry::new();
        let _first = parse_axioms_observed_filtered(&mut old_reg, text, retained)
            .expect("filtered old pass");
        let old = parse_axioms(&mut old_reg, text).expect("complete recovery");

        // Incremental recovery retains the first syntax partition and appends
        // only the source nodes omitted by that pass.
        let mut new_reg = IriRegistry::new();
        let mut new = parse_axioms_observed_filtered(&mut new_reg, text, retained)
            .expect("filtered new pass");
        parse_axioms_filtered_into(&mut new_reg, text, &mut new, is_abox_axiom_node)
            .expect("append ABox");

        let collect = |ontology: &Ontology| {
            ontology
                .tbox()
                .chain(ontology.rbox())
                .chain(ontology.abox())
                .cloned()
                .collect::<Vec<_>>()
        };
        assert_eq!(collect(&new), collect(&old));
    }

    /// Regression: `DisjointUnion` fell into the silent catch-all and produced
    /// no axiom at all (losing B ⊑ A, C ⊑ A, the covering A ⊑ B ⊔ C, and the
    /// B/C disjointness — confirmed end-to-end as both missed subsumptions and
    /// a missed unsatisfiability).
    #[test]
    fn disjoint_union_desugars_to_equivalence_and_disjointness() {
        let _test_env = crate::test_env::read();
        let axs = axioms("Ontology(DisjointUnion(<http://e#A> <http://e#B> <http://e#C>))");
        let union = mk_or([Concept::Name("B".into()), Concept::Name("C".into())]);
        assert!(
            axs.iter()
                .any(|a| *a == Axiom::EquivalentClasses(Concept::Name("A".into()), union.clone())),
            "A ≡ B ⊔ C expected, got {axs:?}"
        );
        assert!(
            axs.iter().any(|a| matches!(
                a,
                Axiom::DisjointClasses(Concept::Name(x), Concept::Name(y))
                    if (x == "B" && y == "C") || (x == "C" && y == "B")
            )),
            "Disjoint(B, C) expected, got {axs:?}"
        );
    }

    /// Regression: domain/range on an INVERSE role produced no clause anywhere
    /// (the rbox pass only records a fence). They are exactly the flipped
    /// direct-role axioms: domain(R⁻)=C ≡ range(R)=C, range(R⁻)=C ≡ domain(R)=C.
    #[test]
    fn inverse_domain_and_range_desugar_to_direct_role_axioms() {
        let _test_env = crate::test_env::read();
        let axs = axioms(
            "Ontology(\
ObjectPropertyDomain(ObjectInverseOf(<http://e#r>) <http://e#C>) \
ObjectPropertyRange(ObjectInverseOf(<http://e#r>) <http://e#D>))",
        );
        assert!(
            axs.iter().any(|a| *a
                == Axiom::SubClassOf(
                    Concept::Top,
                    Concept::Forall(Role::Name("r".into()), Box::new(Concept::Name("C".into()))),
                )),
            "domain(r⁻)=C must become ⊤ ⊑ ∀r.C, got {axs:?}"
        );
        assert!(
            axs.iter().any(|a| *a
                == Axiom::SubClassOf(
                    Concept::Exists(Role::Name("r".into()), Box::new(Concept::Top)),
                    Concept::Name("D".into()),
                )),
            "range(r⁻)=D must become ∃r.⊤ ⊑ D, got {axs:?}"
        );
    }

    /// Regression: `NegativeObjectPropertyAssertion` was silently dropped, so
    /// `R(a,b) ∧ ¬R(a,b)` was reported consistent. The parser must record it
    /// (inverse spelling argument-swapped) for the ABox precheck.
    #[test]
    fn negative_object_property_assertion_is_recorded() {
        let _test_env = crate::test_env::read();
        let axs = axioms(
            "Ontology(\
NegativeObjectPropertyAssertion(<http://e#r> <http://e#a> <http://e#b>) \
NegativeObjectPropertyAssertion(ObjectInverseOf(<http://e#s>) <http://e#a> <http://e#b>))",
        );
        assert!(
            axs.contains(&Axiom::NegativeRoleAssertion(
                "r".into(),
                "a".into(),
                "b".into()
            )),
            "direct spelling recorded, got {axs:?}"
        );
        assert!(
            axs.contains(&Axiom::NegativeRoleAssertion(
                "s".into(),
                "b".into(),
                "a".into()
            )),
            "inverse spelling arrives argument-swapped, got {axs:?}"
        );
    }

    #[test]
    fn user_classes_named_thing_and_nothing_are_not_builtins() {
        let _test_env = crate::test_env::read();
        let axs = axioms(
            "Ontology(\
SubClassOf(<http://example.org#Thing> <http://example.org#B>) \
SubClassOf(<http://example.org#A> <http://example.org#Nothing>))",
        );
        assert!(axs.contains(&Axiom::SubClassOf(
            Concept::Name("km_src_Thing".into()),
            Concept::Name("B".into())
        )));
        assert!(axs.contains(&Axiom::SubClassOf(
            Concept::Name("A".into()),
            Concept::Name("km_src_Nothing".into())
        )));
    }

    #[test]
    fn full_owl_top_and_bottom_iris_remain_builtins() {
        let _test_env = crate::test_env::read();
        let axs = axioms(
            "Ontology(\
SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://example.org#B>) \
SubClassOf(<http://example.org#A> <http://www.w3.org/2002/07/owl#Nothing>))",
        );
        assert!(axs.contains(&Axiom::SubClassOf(Concept::Top, Concept::Name("B".into()))));
        assert!(axs.contains(&Axiom::SubClassOf(
            Concept::Name("A".into()),
            Concept::Bottom
        )));
    }

    #[test]
    fn named_datatypes_keep_namespace_identity() {
        let _test_env = crate::test_env::read();
        let axs = axioms(
            "Ontology(\
DatatypeDefinition(ex:boolean xsd:string) \
DatatypeDefinition(<http://example.org/types#boolean> \
<http://www.w3.org/2001/XMLSchema#boolean>))",
        );
        let prefixed_custom = format!(
            "__dt__{}",
            crate::frontend::datatypes::datatype_concept_key("ex:boolean")
        );
        let full_custom = format!(
            "__dt__{}",
            crate::frontend::datatypes::datatype_concept_key("<http://example.org/types#boolean>")
        );
        assert_ne!(prefixed_custom, "__dt__boolean");
        assert_ne!(full_custom, "__dt__boolean");
        assert_ne!(prefixed_custom, full_custom);
        assert!(axs.contains(&Axiom::EquivalentClasses(
            Concept::Name(prefixed_custom),
            Concept::Name("__dt__string".into())
        )));
        assert!(axs.contains(&Axiom::EquivalentClasses(
            Concept::Name(full_custom),
            Concept::Name("__dt__boolean".into())
        )));
    }
}

#[cfg(test)]
mod rule_tests {
    use super::*;
    use crate::frontend::syntax::{Axiom, RuleAtom, RuleTerm};

    #[test]
    fn empty_rule_head_is_a_constraint_but_observer_head_is_not() {
        let _test_env = crate::test_env::read();
        let empty = parse_axioms(&mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body(ClassAtom(<A> Variable(<x>))) Head()))").unwrap();
        assert!(matches!(empty.rules().next(), Some(Axiom::Rule(body, head))
            if body.len() == 1 && head.is_empty()));
        let observer = parse_axioms(&mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body(ClassAtom(<A> Variable(<x>))) Head(BuiltInAtom(<http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#select> Variable(<x>)))))").unwrap();
        assert_eq!(observer.rules().count(), 0);
        assert_eq!(observer.datatype_rules().count(), 0);
    }

    #[test]
    fn head_only_object_variables_survive_bottom_and_top_head_simplification() {
        let _test_env = crate::test_env::read();
        // A16-5: empty body + owl:Nothing(?y) must retain ?y via owl:Thing(?y) in body.
        let a16_5 = parse_axioms(
            &mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body() Head(ClassAtom(owl:Nothing Variable(<http://e#y>)))))",
        )
        .unwrap();
        let rules: Vec<_> = a16_5.rules().collect();
        assert_eq!(rules.len(), 1);
        assert!(
            matches!(
                rules[0],
                Axiom::Rule(body, head)
                    if head.is_empty()
                        && body.len() == 1
                        && matches!(&body[0], RuleAtom::Class(Concept::Top, RuleTerm::Var(_)))
            ),
            "got {:?}",
            rules[0]
        );

        // Multi-atom head with owl:Nothing(?y) and ClassAtom(:A ?z) preserves both head-only vars.
        let multi = parse_axioms(
            &mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body() Head(ClassAtom(owl:Nothing Variable(<http://e#y>)) ClassAtom(<http://e#A> Variable(<http://e#z>)))))",
        )
        .unwrap();
        let rules: Vec<_> = multi.rules().collect();
        assert!(
            matches!(rules[0], Axiom::Rule(body, head) if head.is_empty() && body.len() == 2),
            "got {:?}",
            rules[0]
        );

        // Body-bound variable is NOT duplicated as owl:Thing(?x).
        let bound = parse_axioms(
            &mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body(ClassAtom(<http://e#A> Variable(<http://e#x>))) Head(ClassAtom(owl:Nothing Variable(<http://e#x>)))))",
        )
        .unwrap();
        let rules: Vec<_> = bound.rules().collect();
        assert!(
            matches!(
                rules[0],
                Axiom::Rule(body, head)
                    if head.is_empty()
                        && body.len() == 1
                        && matches!(&body[0], RuleAtom::Class(Concept::Name(_), RuleTerm::Var(_)))
            ),
            "got {:?}",
            rules[0]
        );

        // Ground owl:Nothing(:a) remains an unconditional empty-body constraint.
        let ground = parse_axioms(
            &mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body() Head(ClassAtom(owl:Nothing <http://e#a>))))",
        )
        .unwrap();
        let rules: Vec<_> = ground.rules().collect();
        assert!(
            matches!(rules[0], Axiom::Rule(body, head) if body.is_empty() && head.is_empty()),
            "got {:?}",
            rules[0]
        );

        // Dropped owl:Thing(?y) beside DataRangeAtom preserves ?y in body.
        let top_with_data = parse_axioms(
            &mut IriRegistry::new(),
            "Ontology(DLSafeRule(Body() Head(ClassAtom(owl:Thing Variable(<http://e#y>)) DataRangeAtom(<http://www.w3.org/2001/XMLSchema#string> \"3\"^^<http://www.w3.org/2001/XMLSchema#integer>))))",
        )
        .unwrap();
        let data_rules: Vec<_> = top_with_data.datatype_rules().collect();
        assert_eq!(data_rules.len(), 1);
        assert!(
            matches!(
                data_rules[0],
                Axiom::DataRule(body, head)
                    if head.len() == 1
                        && body.len() == 1
                        && matches!(&body[0], RuleAtom::Class(Concept::Top, RuleTerm::Var(_)))
            ),
            "got {:?}",
            data_rules[0]
        );
    }

    #[test]
    fn dlsafe_star_rule_parses() {
        let _test_env = crate::test_env::read();
        // the ore_ont_2669 shape: br has two predecessors op1,op2 (not tree-shaped)
        let txt = "Ontology(\
DLSafeRule(Body(\
ClassAtom(<http://e#C> Variable(<http://e#op1>)) \
ClassAtom(<http://e#C> Variable(<http://e#op2>)) \
ClassAtom(<http://e#D> Variable(<http://e#br>)) \
ObjectPropertyAtom(<http://e#isPartOf> Variable(<http://e#op1>) Variable(<http://e#br>)) \
ObjectPropertyAtom(<http://e#isPartOf> Variable(<http://e#op2>) Variable(<http://e#br>)) \
DifferentIndividualsAtom(Variable(<http://e#op1>) Variable(<http://e#op2>)))\
Head(ObjectPropertyAtom(<http://e#inv> Variable(<http://e#op1>) Variable(<http://e#op2>)))))";
        let mut reg = IriRegistry::new();
        let o = parse_axioms(&mut reg, txt).expect("parse");
        let rules: Vec<&Axiom> = o.rules().collect();
        assert_eq!(rules.len(), 1, "exactly one rule parsed");
        match rules[0] {
            Axiom::Rule(body, head) => {
                assert_eq!(body.len(), 6, "5 atoms + 1 diff guard");
                assert_eq!(head.len(), 1);
                assert!(
                    body.iter().any(|a| matches!(a, RuleAtom::Diff(..))),
                    "diff guard kept"
                );
                assert!(matches!(
                    &head[0],
                    RuleAtom::Role(_, RuleTerm::Var(_), RuleTerm::Var(_))
                ));
            }
            _ => panic!("not a rule"),
        }
    }

    #[test]
    fn dlsafe_rule_with_builtin_atom_retains_concrete_obligation() {
        let _test_env = crate::test_env::read();
        let txt = "Ontology(\
DLSafeRule(Body(\
ClassAtom(<http://e#C> Variable(<http://e#x>)) \
BuiltInAtom(<http://e#gt> Variable(<http://e#x>) \"5\"))\
Head(ClassAtom(<http://e#D> Variable(<http://e#x>)))))";
        let mut reg = IriRegistry::new();
        let o = parse_axioms(&mut reg, txt).expect("parse");
        assert_eq!(o.rules().count(), 0, "outside the object-only worker");
        assert_eq!(o.datatype_rules().count(), 1, "complete rule retained");
    }

    #[test]
    fn dlsafe_rule_with_data_atoms_retains_concrete_obligation() {
        let _test_env = crate::test_env::read();
        for data_atom in [
            "DataPropertyAtom(<http://e#p> Variable(<http://e#x>) Variable(<http://e#v>))",
            "DataRangeAtom(<http://www.w3.org/2001/XMLSchema#integer> Variable(<http://e#v>))",
        ] {
            let txt = format!(
                "Ontology(DLSafeRule(Body(\
ClassAtom(<http://e#C> Variable(<http://e#x>)) {data_atom})\
Head(ClassAtom(<http://e#D> Variable(<http://e#x>)))))"
            );
            let mut reg = IriRegistry::new();
            let o = parse_axioms(&mut reg, &txt).expect("parse");
            assert_eq!(o.rules().count(), 0, "not an object-only rule");
            assert_eq!(o.datatype_rules().count(), 1, "{data_atom} retained");
        }
    }

    #[test]
    fn dlsafe_rule_with_same_individual_atom_parses() {
        let _test_env = crate::test_env::read();
        // SameIndividualAtom is inside the fired fragment: the parser keeps it as
        // a RuleAtom::Same (a body guard here) alongside the class/role atoms.
        let txt = "Ontology(\
DLSafeRule(Body(\
ClassAtom(<http://e#C> Variable(<http://e#x>)) \
ObjectPropertyAtom(<http://e#r> Variable(<http://e#x>) Variable(<http://e#y>)) \
SameIndividualAtom(Variable(<http://e#x>) Variable(<http://e#y>)))\
Head(ClassAtom(<http://e#D> Variable(<http://e#x>)))))";
        let mut reg = IriRegistry::new();
        let o = parse_axioms(&mut reg, txt).expect("parse");
        let rules: Vec<&Axiom> = o.rules().collect();
        assert_eq!(rules.len(), 1, "the SameAs rule parses (fired fragment)");
        match rules[0] {
            Axiom::Rule(body, _) => assert!(
                body.iter().any(|a| matches!(a, RuleAtom::Same(..))),
                "SameIndividual guard kept"
            ),
            _ => panic!("not a rule"),
        }
    }

    #[test]
    fn datatype_rule_retains_typed_values_and_arithmetic_operands() {
        let _test_env = crate::test_env::read();
        let text = "Ontology(DLSafeRule(Body(DataPropertyAtom(<age> Variable(<x>) Variable(<v>)) BuiltInAtom(<http://www.w3.org/2003/11/swrlb#add> Variable(<sum>) Variable(<v>) \"1\"^^xsd:integer)) Head(DataPropertyAtom(<nextAge> Variable(<x>) Variable(<sum>)))))";
        let ontology = parse_axioms(&mut IriRegistry::new(), text).unwrap();
        assert_eq!(ontology.rules().count(), 0, "not an object-only rule");
        let rules: Vec<_> = ontology.datatype_rules().collect();
        assert_eq!(rules.len(), 1);
        let Axiom::DataRule(body, head) = rules[0] else { panic!("datatype obligation missing") };
        assert_eq!(body.len(), 2);
        assert!(matches!(&body[0], RuleAtom::Data(p, RuleTerm::Var(x), RuleDataTerm::Var(v)) if p == "age" && x == "x" && v == "v"));
        let RuleAtom::Builtin(name, operands) = &body[1] else { panic!("operator missing") };
        assert_eq!(name, "<http://www.w3.org/2003/11/swrlb#add>");
        assert_eq!(operands.len(), 3, "typed suffix belongs to its literal");
        assert_eq!(operands[2], RuleDataTerm::Literal("\"1\"^^xsd:integer".into()));
        assert!(matches!(&head[0], RuleAtom::Data(p, _, RuleDataTerm::Var(v)) if p == "nextAge" && v == "sum"));
    }

    #[test]
    fn data_rule_literal_is_never_an_object_individual() {
        let _test_env = crate::test_env::read();
        let ontology = parse_axioms(&mut IriRegistry::new(), "Ontology(DLSafeRule(Body(ClassAtom(<A> \"literal\")) Head(ClassAtom(<B> Variable(<x>)))))").unwrap();
        assert_eq!(ontology.rules().count(), 0);
        assert_eq!(ontology.datatype_rules().count(), 0);
    }
}

/// One test per deviation probe of `results/agents/2026-11-12/v162-parse/
/// deviation-probes/` (v1.6.2 task v162-rust-iri). The frontend reads a
/// document as `builtin_aliases::canonicalize` and then this parser; the
/// identity probes go through both, as `ofn_to_clauses` does.
#[cfg(test)]
mod deviation_probe_tests {
    use super::*;
    use crate::frontend::builtin_aliases::canonicalize;
    use std::collections::BTreeSet;

    /// Canonicalize, parse, and return the ontology with the full IRI of
    /// every registry-owned name.
    fn frontend(text: &str) -> (Ontology, IriRegistry, BTreeSet<String>) {
        let canonical = canonicalize(text).expect("canonicalize").into_owned();
        let mut reg = IriRegistry::new();
        let ontology = parse_axioms(&mut reg, &canonical).expect("parse");
        let iris = reg.owned_entries().map(|(_, iri)| iri.to_string()).collect();
        (ontology, reg, iris)
    }

    fn name(reg: &IriRegistry, iri: &str) -> Concept {
        let internal = reg.owned_entries().find(|(_, full)| *full == iri).expect(iri).0;
        Concept::Name(internal.to_string())
    }

    fn rejects(text: &str, needle: &str) {
        let mut reg = IriRegistry::new();
        match parse_axioms(&mut reg, text) {
            Ok(_) => panic!("accepted: {text}"),
            Err(OutOfFragment(message)) => {
                assert!(message.starts_with("parse error"), "{text}: {message}");
                assert!(message.contains(needle), "{text}: {message}");
            }
        }
    }

    /// Probe `1-spellings.ofn` (deviation 1): `ex:A` and `<http://e.org/#A>`
    /// are one entity, as are `ex:B` and its full IRI.
    #[test]
    fn probe_1_two_spellings_are_one_entity() {
        let _test_env = crate::test_env::read();
        let text = "Prefix(ex:=<http://e.org/#>)\nOntology(SubClassOf(ex:A <http://e.org/#B>) SubClassOf(<http://e.org/#A> ex:B))\n";
        let (ontology, reg, iris) = frontend(text);
        assert_eq!(iris, BTreeSet::from(["http://e.org/#A".to_string(), "http://e.org/#B".to_string()]));
        let axioms: Vec<_> = ontology.axioms_iter().cloned().collect();
        assert_eq!(axioms, vec![Axiom::SubClassOf(name(&reg, "http://e.org/#A"), name(&reg, "http://e.org/#B"))]);
    }

    /// Probe `10-ambiguous.ofn` (deviation 2): the full IRI `<ex:A>` is the
    /// IRI `ex:A`, not the expansion `http://e.org/#A` of the abbreviated
    /// `ex:A`. Two entities.
    #[test]
    fn probe_10_full_iri_that_reads_like_an_abbreviation_is_another_entity() {
        let _test_env = crate::test_env::read();
        let text = "Prefix(ex:=<http://e.org/#>)\nOntology(SubClassOf(<ex:A> ex:A))\n";
        let (ontology, reg, iris) = frontend(text);
        assert_eq!(iris, BTreeSet::from(["ex:A".to_string(), "http://e.org/#A".to_string()]));
        let axioms: Vec<_> = ontology.axioms_iter().cloned().collect();
        assert_eq!(axioms, vec![Axiom::SubClassOf(name(&reg, "ex:A"), name(&reg, "http://e.org/#A"))]);
        // The same holds for a standard prefix: `<owl:Thing>` is a class.
        let (ontology, reg, iris) = frontend("Ontology(SubClassOf(<owl:Thing> owl:Thing))");
        assert_eq!(iris, BTreeSet::from(["owl:Thing".to_string()]));
        let axioms: Vec<_> = ontology.axioms_iter().cloned().collect();
        assert_eq!(axioms, vec![Axiom::SubClassOf(name(&reg, "owl:Thing"), Concept::Top)]);
    }

    /// Probe `2-thing.ofn` (deviation 3): builtins are recognised by their
    /// expansion, whatever prefix spells them.
    #[test]
    fn probe_2_builtins_by_expansion() {
        let _test_env = crate::test_env::read();
        let text = "Prefix(o:=<http://www.w3.org/2002/07/owl#>)\nOntology(SubClassOf(<http://e#A> o:Thing) SubClassOf(o:Nothing <http://e#A>))\n";
        let (ontology, reg, iris) = frontend(text);
        assert_eq!(iris, BTreeSet::from(["http://e#A".to_string()]));
        let a = name(&reg, "http://e#A");
        let axioms: Vec<_> = ontology.axioms_iter().cloned().collect();
        assert_eq!(axioms, vec![
            Axiom::SubClassOf(a.clone(), Concept::Top),
            Axiom::SubClassOf(Concept::Bottom, a),
        ]);
        // Datatypes and facets spelled with another prefix for the XSD
        // namespace read as the standard spelling.
        let aliased = "Prefix(x:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(SubClassOf(<http://e#A> DataSomeValuesFrom(<http://e#p> DatatypeRestriction(x:integer x:minInclusive \"1\"^^x:integer))))";
        let standard = "Prefix(x:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(SubClassOf(<http://e#A> DataSomeValuesFrom(<http://e#p> DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer))))";
        assert_eq!(canonicalize(aliased).unwrap(), standard);
        let (left, _, _) = frontend(aliased);
        let (right, _, _) = frontend(standard);
        assert_eq!(left.axioms_iter().cloned().collect::<Vec<_>>(), right.axioms_iter().cloned().collect::<Vec<_>>());
        // Object and data property builtins.
        let roles = "Prefix(o:=<http://www.w3.org/2002/07/owl#>)\nOntology(SubObjectPropertyOf(<http://e#r> o:topObjectProperty) SubDataPropertyOf(o:bottomDataProperty <http://e#d>))";
        let canonical = canonicalize(roles).unwrap();
        assert!(canonical.contains("<http://www.w3.org/2002/07/owl#topObjectProperty>"), "{canonical}");
        assert!(canonical.contains("<http://www.w3.org/2002/07/owl#bottomDataProperty>"), "{canonical}");
    }

    /// Probe `3-double-inverse.ofn` (deviation 4): FSS 6.1 allows only a named
    /// property inside `ObjectInverseOf`; the nested form is an error.
    #[test]
    fn probe_3_double_inverse_is_an_error() {
        let _test_env = crate::test_env::read();
        rejects("Ontology(SubClassOf(<http://e#A> ObjectSomeValuesFrom(ObjectInverseOf(ObjectInverseOf(<http://e#r>)) <http://e#B>)))\n",
            "ObjectInverseOf");
        let mut reg = IriRegistry::new();
        let nested = Node::List("ObjectInverseOf", vec![Node::List("ObjectInverseOf", vec![Node::Atom("<r>")])]);
        assert!(role_cls(&mut reg, &nested).is_err());
    }

    /// Probe `4-nonascii-word.ofn` (deviation 5): a bare word with `à`
    /// parses (it used to panic in the tokenizer).
    #[test]
    fn probe_4_non_ascii_bare_word() {
        let _test_env = crate::test_env::read();
        let text = "Prefix(ex:=<http://e.org/#>)\nOntology(SubClassOf(ex:\u{e0} ex:B))\n";
        let (ontology, reg, iris) = frontend(text);
        assert_eq!(
            iris,
            BTreeSet::from(["http://e.org/#\u{e0}".to_string(), "http://e.org/#B".to_string()])
        );
        let axioms: Vec<_> = ontology.axioms_iter().cloned().collect();
        assert_eq!(
            axioms,
            vec![Axiom::SubClassOf(
                name(&reg, "http://e.org/#\u{e0}"),
                name(&reg, "http://e.org/#B")
            )]
        );
    }

    /// Probe `9-cr-comment.ofn` (deviation 7): a comment ends at CR.
    #[test]
    fn probe_9_cr_ends_a_comment() {
        let _test_env = crate::test_env::read();
        let mut reg = IriRegistry::new();
        let ontology = parse_axioms(&mut reg, "Ontology(# comment\rSubClassOf(<http://e#A> <http://e#B>))\n").unwrap();
        assert_eq!(ontology.axioms_iter().count(), 1);
    }

    /// Probe `8-arity.ofn` (deviation 9): one operand for a constructor or
    /// axiom that takes at least two is an error.
    #[test]
    fn probe_8_wrong_arities_are_errors() {
        let _test_env = crate::test_env::read();
        rejects("Ontology(SubClassOf(<http://e#A> ObjectIntersectionOf(<http://e#B>)))", "ObjectIntersectionOf");
        rejects("Ontology(EquivalentClasses(<http://e#C>))", "EquivalentClasses");
        rejects("Ontology(SubClassOf(<http://e#A> <http://e#B> <http://e#C>))", "SubClassOf");
        rejects("Ontology(DisjointUnion(<http://e#A> <http://e#B>))", "DisjointUnion");
        rejects("Ontology(ClassAssertion(<http://e#A> ObjectOneOf(<http://e#a>)))", "ClassAssertion");
        // Axiom annotations and split literals are not extra operands.
        let mut reg = IriRegistry::new();
        parse_axioms(&mut reg, "Ontology(SubClassOf(Annotation(<http://e#n> \"x\"@en) <http://e#A> <http://e#B>) \
            ClassAssertion(DataHasValue(<http://e#p> \"1\"^^xsd:integer) <http://e#a>) \
            DataPropertyAssertion(<http://e#p> <http://e#a> \"2\"^^xsd:integer))").unwrap();
    }

    /// Probe `14-empty-subclass.ofn` (deviation 8): `SubClassOf()` and every
    /// axiom or constructor without operands is an error, not a panic.
    #[test]
    fn probe_14_missing_operands_are_errors() {
        let _test_env = crate::test_env::read();
        rejects("Ontology(SubClassOf())\n", "SubClassOf takes 2 operand(s), found 0");
        const AXIOMS: &[&str] = &[
            "SubClassOf", "EquivalentClasses", "DisjointClasses", "DisjointUnion",
            "SubObjectPropertyOf", "EquivalentObjectProperties", "DisjointObjectProperties",
            "InverseObjectProperties", "ObjectPropertyDomain", "ObjectPropertyRange",
            "FunctionalObjectProperty", "InverseFunctionalObjectProperty", "ReflexiveObjectProperty",
            "IrreflexiveObjectProperty", "SymmetricObjectProperty", "AsymmetricObjectProperty",
            "TransitiveObjectProperty", "SubDataPropertyOf", "EquivalentDataProperties",
            "DisjointDataProperties", "DataPropertyDomain", "DataPropertyRange",
            "FunctionalDataProperty", "DatatypeDefinition", "HasKey", "SameIndividual",
            "DifferentIndividuals", "ClassAssertion", "ObjectPropertyAssertion",
            "NegativeObjectPropertyAssertion", "DataPropertyAssertion",
            "NegativeDataPropertyAssertion", "Declaration", "AnnotationAssertion",
            "SubAnnotationPropertyOf", "AnnotationPropertyDomain", "AnnotationPropertyRange",
            "DLSafeRule",
        ];
        for head in AXIOMS {
            rejects(&format!("Ontology({head}())"), head);
            // One operand short of the minimum (or of the exact count).
            if !matches!(*head, "Declaration" | "DLSafeRule") {
                let (min, _, _) = operand_spec(head).unwrap();
                let operands = vec!["<http://e#x>"; min - 1].join(" ");
                rejects(&format!("Ontology({head}({operands}))"), head);
            }
        }
        const CONSTRUCTORS: &[&str] = &[
            "ObjectIntersectionOf", "ObjectUnionOf", "ObjectComplementOf", "ObjectOneOf",
            "ObjectSomeValuesFrom", "ObjectAllValuesFrom", "ObjectHasValue", "ObjectHasSelf",
            "ObjectMinCardinality", "ObjectMaxCardinality", "ObjectExactCardinality",
            "DataSomeValuesFrom", "DataAllValuesFrom", "DataHasValue", "DataMinCardinality",
            "DataMaxCardinality", "DataExactCardinality",
        ];
        for head in CONSTRUCTORS {
            rejects(&format!("Ontology(SubClassOf(<http://e#A> {head}()))"), head);
            rejects(&format!("Ontology(ClassAssertion({head}() <http://e#a>))"), head);
        }
        for role in ["ObjectInverseOf()", "ObjectPropertyChain()", "ObjectPropertyChain(<http://e#r>)"] {
            rejects(&format!("Ontology(SubObjectPropertyOf({role} <http://e#s>))"), role.split('(').next().unwrap());
        }
        for range in ["DataIntersectionOf()", "DataUnionOf(xsd:integer)", "DataComplementOf()", "DataOneOf()", "DatatypeRestriction(xsd:integer)"] {
            rejects(&format!("Ontology(DataPropertyRange(<http://e#p> {range}))"), range.split('(').next().unwrap());
        }
        for atom in ["ClassAtom()", "ObjectPropertyAtom(<http://e#r>)", "DataPropertyAtom()", "BuiltInAtom()", "Variable()"] {
            rejects(&format!("Ontology(DLSafeRule(Body({atom}) Head()))"), atom.split('(').next().unwrap());
        }
        // The `cls` entry point does not panic on a node built without the
        // walker (the n-ary constructors read an empty list as their unit).
        let mut reg = IriRegistry::new();
        for head in CONSTRUCTORS {
            let result = cls(&mut reg, &Node::List(head, vec![]));
            if !matches!(*head, "ObjectIntersectionOf" | "ObjectUnionOf" | "ObjectOneOf") {
                assert!(result.is_err(), "{head}");
            }
        }
    }
}
