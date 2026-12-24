//! Exact source rewrite of DL-safe rules over data values into their
//! instances over the asserted data values.
//!
//! When the conditions below hold, every model `I` of the source without the
//! data atoms' rules has a companion `I'` that differs only in the data
//! property extensions: `p` holds in `I'` exactly for the pairs `(a, v)` with
//! `DataPropertyAssertion(q a v)` in the source and `q` a sub-property of `p`
//! (reflexively, transitively). `I'` is again a model, it gives every class
//! the same extension, and in it a data atom `p(?x, ?v)` of a rule body can
//! only be satisfied by an asserted row. A rule with data atoms and built-in
//! atoms is therefore equivalent to the set of its instances over the rows
//! that satisfy the joins and the built-ins, and each instance is an ordinary
//! rule without data atoms.
//!
//! Conditions (all checked here; any failure leaves the source unchanged):
//!
//! * No axiom forces a data value that is not asserted: a data restriction
//!   that can only be satisfied by a value (`DataSomeValuesFrom`,
//!   `DataHasValue`, `DataMinCardinality` n > 0) occurs only where removing
//!   values keeps the axiom true (subclass side, disjointness, rule bodies),
//!   `DataAllValuesFrom`/`DataMaxCardinality` only on the opposite side, and
//!   `DataExactCardinality` nowhere. No rule has a data atom in its head.
//! * Every literal of a joined row can be compared exactly, and every
//!   built-in can be evaluated.
//! * Imports are absent.
//!
//! Individuals. A row names its individual. Two rows that name different
//! individuals can still be about one element. Where the source has no
//! construct that can make two named individuals equal (no `SameIndividual`,
//! functional or inverse-functional object property, at-most or exact object
//! cardinality, nominal, key, or equality in a rule head), every model has a
//! companion in which different names are different elements (copy each
//! element once per name), so joins on names are complete. Otherwise an
//! instance that joins rows of `a` and `b` on one object variable carries the
//! body atom `SameIndividualAtom(a b)`.
//!
//! `KM_NO_DATA_RULE_TABLES` disables the rewrite.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::data_rules::{evaluate_builtin_conjunction, BuiltinEvaluation};
use super::parse::{glue_literal, strip_annotations};
use super::sexpr::{Node, Parser};
use super::syntax::{RuleAtom, RuleDataTerm};

const MAX_INSTANCES: usize = 200_000;
const MAX_STEPS: usize = 50_000_000;
const TOP_DATA_PROPERTY: &str = "http://www.w3.org/2002/07/owl#topDataProperty";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pol {
    Stable,
    /// The extension can only shrink when data values are removed.
    Down,
    /// The extension can only grow when data values are removed.
    Up,
    Mixed,
}

fn join(a: Pol, b: Pol) -> Pol {
    match (a, b) {
        (Pol::Stable, x) | (x, Pol::Stable) => x,
        (x, y) if x == y => x,
        _ => Pol::Mixed,
    }
}

fn flip(p: Pol) -> Pol {
    match p {
        Pol::Down => Pol::Up,
        Pol::Up => Pol::Down,
        other => other,
    }
}

fn is_obj_prop_expr(node: &Node<'_>) -> bool {
    match node {
        Node::Atom(_) => true,
        Node::List("ObjectInverseOf", args) => args.len() == 1 && args[0].as_atom().is_some(),
        _ => false,
    }
}

fn parse_data_one_of_literals(node: &Node<'_>) -> Option<Vec<String>> {
    let Node::List("DataOneOf", raw) = node else { return None };
    let args = strip_annotations(raw);
    if args.is_empty() {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let (lit, used) = glue_literal(&args, i)?;
        out.push(lit);
        i += used;
        if out.len() > 32 {
            return None;
        }
    }
    (!out.is_empty()).then_some(out)
}

fn polarity(
    node: &Node<'_>,
    names: &Names,
    relevant: &BTreeSet<String>,
    extra_rows: &mut Vec<(String, String)>,
) -> Pol {
    let Node::List(kind, raw) = node else { return Pol::Stable };
    let args = strip_annotations(raw);
    match *kind {
        "ObjectIntersectionOf" | "ObjectUnionOf" if !args.is_empty() => {
            args.iter().fold(Pol::Stable, |p, n| join(p, polarity(n, names, relevant, extra_rows)))
        }
        "ObjectComplementOf" if args.len() == 1 => {
            flip(polarity(args[0], names, relevant, extra_rows))
        }
        "ObjectSomeValuesFrom" | "ObjectAllValuesFrom"
            if args.len() == 2 && is_obj_prop_expr(args[0]) =>
        {
            polarity(args[1], names, relevant, extra_rows)
        }
        "ObjectMinCardinality"
            if (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && is_obj_prop_expr(args[1]) =>
        {
            args.get(2)
                .map(|n| polarity(n, names, relevant, extra_rows))
                .unwrap_or(Pol::Stable)
        }
        "ObjectMaxCardinality"
            if (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && is_obj_prop_expr(args[1]) =>
        {
            flip(
                args.get(2)
                    .map(|n| polarity(n, names, relevant, extra_rows))
                    .unwrap_or(Pol::Stable),
            )
        }
        "ObjectExactCardinality"
            if (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && is_obj_prop_expr(args[1]) =>
        {
            if args
                .get(2)
                .map(|n| polarity(n, names, relevant, extra_rows))
                .unwrap_or(Pol::Stable)
                == Pol::Stable
            {
                Pol::Stable
            } else {
                Pol::Mixed
            }
        }
        "ObjectHasValue"
            if args.len() == 2 && is_obj_prop_expr(args[0]) && args[1].as_atom().is_some() =>
        {
            Pol::Stable
        }
        "ObjectHasSelf" if args.len() == 1 && is_obj_prop_expr(args[0]) => Pol::Stable,
        "ObjectOneOf" if !args.is_empty() && args.iter().all(|n| n.as_atom().is_some()) => {
            Pol::Stable
        }
        "DataSomeValuesFrom" if args.len() == 2 && args[0].as_atom().is_some() => {
            let prop_iri = names.full(args[0].as_atom().unwrap());
            if !relevant.contains(&prop_iri) {
                Pol::Stable
            } else if let Some(lits) = parse_data_one_of_literals(args[1]) {
                for lit in lits {
                    extra_rows.push((prop_iri.clone(), lit));
                }
                Pol::Stable
            } else {
                Pol::Down
            }
        }
        "DataHasValue" if args.len() >= 2 && args[0].as_atom().is_some() => {
            let prop_iri = names.full(args[0].as_atom().unwrap());
            if !relevant.contains(&prop_iri) {
                Pol::Stable
            } else if let Some((lit, used)) = glue_literal(&args, 1) {
                if 1 + used == args.len() {
                    extra_rows.push((prop_iri, lit));
                    Pol::Stable
                } else {
                    Pol::Mixed
                }
            } else {
                Pol::Mixed
            }
        }
        "DataMinCardinality"
            if (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && args[1].as_atom().is_some() =>
        {
            if args[0].as_atom() == Some("0")
                || !relevant.contains(&names.full(args[1].as_atom().unwrap()))
            {
                Pol::Stable
            } else {
                Pol::Down
            }
        }
        "DataAllValuesFrom" if args.len() == 2 && args[0].as_atom().is_some() => {
            if !relevant.contains(&names.full(args[0].as_atom().unwrap())) {
                Pol::Stable
            } else {
                Pol::Up
            }
        }
        "DataMaxCardinality"
            if (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && args[1].as_atom().is_some() =>
        {
            if !relevant.contains(&names.full(args[1].as_atom().unwrap())) {
                Pol::Stable
            } else {
                Pol::Up
            }
        }
        "DataExactCardinality"
            if (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && args[1].as_atom().is_some() =>
        {
            if !relevant.contains(&names.full(args[1].as_atom().unwrap())) {
                Pol::Stable
            } else {
                Pol::Mixed
            }
        }
        _ => Pol::Mixed,
    }
}

fn fits(p: Pol, want: Pol) -> bool {
    p == Pol::Stable || p == want
}

fn mentions(node: &Node<'_>, kinds: &[&str]) -> bool {
    match node {
        Node::Atom(_) => false,
        Node::List(kind, args) => kinds.contains(kind) || args.iter().any(|n| mentions(n, kinds)),
    }
}

fn mentions_top_data_property(node: &Node<'_>, names: &Names) -> bool {
    match node {
        Node::Atom(tok) => names.full(tok) == TOP_DATA_PROPERTY,
        Node::List("Annotation", _) => false,
        Node::List(_, args) => args.iter().any(|n| mentions_top_data_property(n, names)),
    }
}

/// Strict allow-list: whether a class expression is invariant under copying
/// domain elements once per individual name (element duplication).
/// Any construct that can force individual equalities (nominals, object
/// cardinalities of any kind including `ObjectMinCardinality`, or any unknown
/// constructor) fails closed (`false`).
fn is_equality_free_class_expr(node: &Node<'_>) -> bool {
    let Node::List(kind, raw) = node else { return true };
    let args = strip_annotations(raw);
    match *kind {
        "ObjectIntersectionOf" | "ObjectUnionOf" => {
            !args.is_empty() && args.iter().all(|n| is_equality_free_class_expr(n))
        }
        "ObjectComplementOf" => args.len() == 1 && is_equality_free_class_expr(args[0]),
        "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" => {
            args.len() == 2 && is_obj_prop_expr(args[0]) && is_equality_free_class_expr(args[1])
        }
        "ObjectHasSelf" => args.len() == 1 && is_obj_prop_expr(args[0]),
        "DataSomeValuesFrom" | "DataAllValuesFrom" => {
            args.len() == 2 && args[0].as_atom().is_some()
        }
        "DataHasValue" => args.len() >= 2 && args[0].as_atom().is_some(),
        "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
            (args.len() == 2 || args.len() == 3)
                && args[0].as_atom().is_some()
                && args[1].as_atom().is_some()
        }
        _ => false,
    }
}

/// Strict allow-list: whether `axiom` is preserved by duplicating each domain
/// element into distinct copies for distinct individual names (including giving
/// anonymous individuals copies separate from all named individuals).
/// Rejects `SameIndividual`, `FunctionalObjectProperty`,
/// `InverseFunctionalObjectProperty`, `HasKey`, `ObjectOneOf`,
/// `ObjectHasValue`, `ObjectMinCardinality`, `ObjectMaxCardinality`,
/// `ObjectExactCardinality`, `SameIndividualAtom`, `DifferentIndividualsAtom`,
/// and any unrecognized construct.
fn is_equality_free_axiom(axiom: &Node<'_>) -> bool {
    let Node::List(kind, raw) = axiom else { return false };
    let args = strip_annotations(raw);
    match *kind {
        "Declaration" | "AnnotationAssertion" | "SubAnnotationPropertyOf"
        | "AnnotationPropertyDomain" | "AnnotationPropertyRange" | "Annotation" => true,
        "SubClassOf" => args.len() == 2 && args.iter().all(|n| is_equality_free_class_expr(n)),
        "EquivalentClasses" | "DisjointClasses" => {
            args.len() >= 2 && args.iter().all(|n| is_equality_free_class_expr(n))
        }
        "DisjointUnion" => args.len() >= 3 && args.iter().all(|n| is_equality_free_class_expr(n)),
        "ClassAssertion" => args.len() == 2 && is_equality_free_class_expr(args[0]),
        "ObjectPropertyDomain" | "ObjectPropertyRange" | "DataPropertyDomain" => {
            args.len() == 2 && is_equality_free_class_expr(args[1])
        }
        "SubObjectPropertyOf"
        | "EquivalentObjectProperties"
        | "InverseObjectProperties"
        | "DisjointObjectProperties"
        | "TransitiveObjectProperty"
        | "SymmetricObjectProperty"
        | "AsymmetricObjectProperty"
        | "ReflexiveObjectProperty"
        | "IrreflexiveObjectProperty"
        | "SubDataPropertyOf"
        | "EquivalentDataProperties"
        | "DisjointDataProperties"
        | "DataPropertyRange"
        | "FunctionalDataProperty"
        | "DataPropertyAssertion"
        | "NegativeDataPropertyAssertion"
        | "ObjectPropertyAssertion"
        | "NegativeObjectPropertyAssertion"
        | "DifferentIndividuals"
        | "DatatypeDefinition" => true,
        "DLSafeRule" => args.iter().all(|part| match part {
            Node::List("Body", atoms) => atoms.iter().all(|atom| match atom {
                Node::List("ClassAtom", a) => a.len() == 2 && is_equality_free_class_expr(&a[0]),
                Node::List("ObjectPropertyAtom", a) => a.len() == 3,
                Node::List("DataPropertyAtom", a) => a.len() >= 3,
                Node::List("DataRangeAtom", a) => a.len() == 2,
                Node::List("BuiltInAtom", a) => a.len() >= 2,
                _ => false,
            }),
            Node::List("Head", atoms) => atoms.iter().all(|atom| match atom {
                Node::List("ClassAtom", a) => a.len() == 2 && is_equality_free_class_expr(&a[0]),
                Node::List("ObjectPropertyAtom", a) => a.len() == 3,
                Node::List("DataPropertyAtom", a) => a.len() >= 3,
                _ => false,
            }),
            Node::List("Annotation", _) => true,
            _ => false,
        }),
        _ => false,
    }
}

/// Strict allow-list: whether shrinking data properties in `relevant`
/// (leaving unrelated data properties unchanged and retaining asserted pairs
/// plus explicit `DataHasValue`/`DataOneOf` literal witnesses) keeps `axiom` true.
fn preserved(
    axiom: &Node<'_>,
    names: &Names,
    relevant: &BTreeSet<String>,
    extra_rows: &mut Vec<(String, String)>,
) -> bool {
    let Node::List(kind, raw) = axiom else { return false };
    let args = strip_annotations(raw);
    if matches!(
        *kind,
        "Declaration"
            | "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Annotation"
    ) {
        return true;
    }
    // `owl:topDataProperty` denotes ΔI × ΔD in every interpretation and cannot
    // be shrunk to asserted pairs; only the tautology `p ⊑ owl:topDataProperty`
    // (with `p != owl:topDataProperty`) is preserved.
    if *kind == "SubDataPropertyOf" {
        if args.len() != 2 || args[0].as_atom().is_none() || args[1].as_atom().is_none() {
            return false;
        }
        return !mentions_top_data_property(args[0], names);
    }
    if mentions_top_data_property(axiom, names) {
        return false;
    }
    match *kind {
        "SubClassOf" => {
            args.len() == 2
                && fits(polarity(args[0], names, relevant, extra_rows), Pol::Down)
                && fits(polarity(args[1], names, relevant, extra_rows), Pol::Up)
        }
        "EquivalentClasses" => {
            args.len() >= 2
                && args
                    .iter()
                    .all(|n| fits(polarity(n, names, relevant, extra_rows), Pol::Stable))
        }
        "DisjointUnion" => {
            args.len() >= 3
                && args
                    .iter()
                    .all(|n| fits(polarity(n, names, relevant, extra_rows), Pol::Stable))
        }
        "DisjointClasses" => {
            args.len() >= 2
                && args
                    .iter()
                    .all(|n| fits(polarity(n, names, relevant, extra_rows), Pol::Down))
        }
        "ClassAssertion" => {
            args.len() == 2 && fits(polarity(args[0], names, relevant, extra_rows), Pol::Up)
        }
        "ObjectPropertyDomain" | "ObjectPropertyRange" | "DataPropertyDomain" => {
            args.len() == 2 && fits(polarity(args[1], names, relevant, extra_rows), Pol::Up)
        }
        "HasKey" => {
            args.len() == 3 && fits(polarity(args[0], names, relevant, extra_rows), Pol::Down)
        }
        "DLSafeRule" => {
            let has_body = args.iter().any(|p| matches!(p, Node::List("Body", _)));
            let has_head = args.iter().any(|p| matches!(p, Node::List("Head", _)));
            has_body
                && has_head
                && args.iter().all(|part| match part {
                    Node::List("Body", atoms) => atoms.iter().all(|atom| match atom {
                        Node::List("ClassAtom", a) => {
                            a.len() == 2
                                && fits(polarity(&a[0], names, relevant, extra_rows), Pol::Down)
                        }
                        Node::List("ObjectPropertyAtom", a) => a.len() == 3,
                        Node::List("DataPropertyAtom", a) => a.len() >= 3,
                        Node::List("BuiltInAtom", a) => a.len() >= 2,
                        Node::List("SameIndividualAtom" | "DifferentIndividualsAtom", a) => {
                            a.len() == 2
                        }
                        _ => false,
                    }),
                    Node::List("Head", atoms) => atoms.iter().all(|atom| match atom {
                        Node::List("ClassAtom", a) => {
                            a.len() == 2
                                && fits(polarity(&a[0], names, relevant, extra_rows), Pol::Up)
                        }
                        Node::List("ObjectPropertyAtom", a) => a.len() == 3,
                        Node::List("DataPropertyAtom", a) => a.len() >= 3,
                        Node::List("SameIndividualAtom" | "DifferentIndividualsAtom", a) => {
                            a.len() == 2
                        }
                        _ => false,
                    }),
                    Node::List("Annotation", _) => true,
                    _ => false,
                })
        }
        "SubObjectPropertyOf"
        | "EquivalentObjectProperties"
        | "InverseObjectProperties"
        | "DisjointObjectProperties"
        | "FunctionalObjectProperty"
        | "InverseFunctionalObjectProperty"
        | "TransitiveObjectProperty"
        | "SymmetricObjectProperty"
        | "AsymmetricObjectProperty"
        | "ReflexiveObjectProperty"
        | "IrreflexiveObjectProperty"
        | "EquivalentDataProperties"
        | "DisjointDataProperties"
        | "DataPropertyRange"
        | "FunctionalDataProperty"
        | "DataPropertyAssertion"
        | "NegativeDataPropertyAssertion"
        | "ObjectPropertyAssertion"
        | "NegativeObjectPropertyAssertion"
        | "SameIndividual"
        | "DifferentIndividuals"
        | "DatatypeDefinition" => true,
        _ => false,
    }
}

fn render(node: &Node<'_>, bound: &HashMap<&str, &str>, out: &mut String) {
    match node {
        Node::Atom(token) => out.push_str(token),
        Node::List("Variable", inner) => {
            if let [Node::Atom(v)] = inner.as_slice() {
                if let Some(individual) = bound.get(v) {
                    out.push_str(individual);
                    return;
                }
                out.push_str("Variable(");
                out.push_str(v);
                out.push(')');
            }
        }
        Node::List(kind, args) => {
            out.push_str(kind);
            out.push('(');
            for (i, arg) in args.iter().enumerate() {
                if i > 0 { out.push(' '); }
                render(arg, bound, out);
            }
            out.push(')');
        }
    }
}

fn variable<'a>(node: &Node<'a>) -> Option<&'a str> {
    match node {
        Node::List("Variable", inner) => match inner.as_slice() {
            [Node::Atom(v)] => Some(v),
            _ => None,
        },
        _ => None,
    }
}

struct Names {
    prefixes: BTreeMap<String, String>,
}

impl Names {
    fn parse(parser: &mut Parser<'_>) -> Result<Self, String> {
        let mut prefixes = super::iri::parse_prefixes_from_parser(parser)?;
        prefixes
            .entry("swrlb".to_string())
            .or_insert_with(|| "http://www.w3.org/2003/11/swrlb#".to_string());
        Ok(Names { prefixes })
    }

    /// The full IRI of an entity token (`<iri>` or a prefixed name).
    fn full(&self, token: &str) -> String {
        super::iri::resolve_token_or_self(token, &self.prefixes).into_owned()
    }
}

struct Row<'a> {
    /// `None`: a value a rule can give to any individual.
    individual: Option<&'a str>,
    individual_iri: String,
    literal: String,
    asserted: bool,
}

enum Subject<'a> { Var(&'a str), Ind(&'a str) }
enum Value<'a> { Var(&'a str), Lit(String) }

struct DataAtom<'a> {
    property: &'a str,
    property_iri: String,
    subject: Subject<'a>,
    value: Value<'a>,
}

struct Rule<'a> {
    start: usize,
    end: usize,
    kept: Vec<&'a Node<'a>>,
    atoms: Vec<DataAtom<'a>>,
    builtins: Vec<RuleAtom>,
    head: &'a [Node<'a>],
}

/// One instance: object bindings, equalities between row individuals, the
/// data atoms that stay in the body (atom index, literal), data bindings.
type Instance<'a> = (Vec<(&'a str, &'a str)>, Vec<(&'a str, &'a str)>, Vec<(usize, String)>, Vec<(String, String)>);

struct TableIndex {
    all: Vec<usize>,
    by_key: HashMap<String, Vec<usize>>,
    unkeyed: Vec<usize>,
}

struct Join<'a, 'r> {
    rows: &'r [Row<'a>],
    row_keys: &'r [Option<String>],
    tables: Vec<TableIndex>,
    names: &'r Names,
    equality_free: bool,
    rule: &'r Rule<'a>,
    equal: &'r mut HashMap<(String, String), Option<bool>>,
    steps: usize,
    out: BTreeSet<Instance<'a>>,
}

impl<'a> Join<'a, '_> {
    fn literal_equal(&mut self, a: &str, b: &str) -> Result<bool, String> {
        if a == b { return Ok(true); }
        let key = (a.to_string(), b.to_string());
        let known = *self.equal.entry(key)
            .or_insert_with(|| super::datatypes::literal_value_equal(a, b));
        known.ok_or_else(|| format!("literals {a} and {b} cannot be compared exactly"))
    }

    fn is_tautological_same_head(
        &self,
        objects: &[(&'a str, &'a str)],
    ) -> bool {
        if self.rule.head.is_empty() {
            return false;
        }
        let resolve_term = |n: &Node<'a>| -> Option<String> {
            if let Some(v) = variable(n) {
                let ind = objects.iter().find(|(var, _)| *var == v).map(|(_, ind)| *ind)?;
                Some(self.names.full(ind))
            } else {
                n.as_atom().map(|t| self.names.full(t))
            }
        };
        self.rule.head.iter().all(|atom| match atom {
            Node::List("SameIndividualAtom", args) if args.len() == 2 => {
                match (resolve_term(&args[0]), resolve_term(&args[1])) {
                    (Some(a), Some(b)) => a == b,
                    _ => false,
                }
            }
            _ => false,
        })
    }

    fn run(
        &mut self, at: usize, objects: &mut Vec<(&'a str, &'a str)>, same: &mut Vec<(&'a str, &'a str)>,
        kept: &mut Vec<(usize, String)>, data: &mut BTreeMap<String, String>,
    ) -> Result<(), String> {
        self.steps += 1;
        if self.steps > MAX_STEPS || self.out.len() > MAX_INSTANCES {
            return Err("too many rule instances".into());
        }
        if at == self.rule.atoms.len() {
            // Comparisons outside the rational evaluator first.
            let mut rest: Vec<RuleAtom> = Vec::new();
            for atom in &self.rule.builtins {
                let RuleAtom::Builtin(iri, args) = atom else { continue };
                let value = |term: &RuleDataTerm| match term {
                    RuleDataTerm::Literal(l) => Some(l.clone()),
                    RuleDataTerm::Var(v) => data.get(v).cloned(),
                    RuleDataTerm::Iri(_) => None,
                };
                let decided = match args.as_slice() {
                    [a, b] => value(a).zip(value(b)).and_then(|(a, b)| compare_literals(iri, &a, &b)),
                    _ => None,
                };
                match decided {
                    Some(true) => {}
                    Some(false) => return Ok(()),
                    None => rest.push(atom.clone()),
                }
            }
            match evaluate_builtin_conjunction(&rest, data) {
                BuiltinEvaluation::Refuted => {}
                BuiltinEvaluation::Deferred => return Err(format!(
                    "a built-in atom cannot be evaluated: {:?} with {:?}", self.rule.builtins, data)),
                BuiltinEvaluation::Satisfied(values) => {
                    if self.is_tautological_same_head(objects) {
                        return Ok(());
                    }
                    let mut objects = objects.clone();
                    objects.sort();
                    let mut same = same.clone();
                    same.sort();
                    same.dedup();
                    self.out.insert((objects, same, kept.clone(), values.into_iter().collect()));
                }
            }
            return Ok(());
        }
        // Hash-join when this atom's data value is already fixed (either a
        // constant literal or a data variable bound by an earlier body atom).
        let bound_target: Option<String> = match &self.rule.atoms[at].value {
            Value::Lit(expected) => Some(expected.clone()),
            Value::Var(v) => data.get(*v).cloned(),
        };
        let bound_key = bound_target
            .as_deref()
            .and_then(super::datatypes::literal_value_key);
        let candidate_rows: Vec<usize> = match (&bound_target, &bound_key) {
            (Some(_), Some(key)) => {
                let mut rows_out = Vec::new();
                if let Some(bucket) = self.tables[at].by_key.get(key) {
                    rows_out.extend_from_slice(bucket);
                }
                if !self.tables[at].unkeyed.is_empty() {
                    rows_out.extend_from_slice(&self.tables[at].unkeyed);
                }
                rows_out
            }
            _ => self.tables[at].all.clone(),
        };
        for row_idx in candidate_rows {
            let row = &self.rows[row_idx];
            let (individual, individual_iri, literal, asserted) =
                (row.individual, row.individual_iri.clone(), row.literal.clone(), row.asserted);
            // Subject.
            let mut bound_here = false;
            let mut same_here = false;
            if let Some(individual) = individual {
                let known: Option<&'a str> = match &self.rule.atoms[at].subject {
                    Subject::Ind(name) => Some(name),
                    Subject::Var(v) => objects.iter().find(|(var, _)| var == v).map(|(_, ind)| *ind),
                };
                match known {
                    Some(name) if self.names.full(name) == individual_iri => {}
                    Some(_) if self.equality_free => continue,
                    Some(name) => { same.push((name, individual)); same_here = true; }
                    None => {
                        let Subject::Var(v) = &self.rule.atoms[at].subject else { unreachable!() };
                        objects.push((v, individual));
                        bound_here = true;
                    }
                }
            }
            // Value.
            let mut value_bound: Option<String> = None;
            let matches = match (&self.rule.atoms[at].value, &bound_target, &bound_key) {
                (_, Some(target), Some(tk)) => match self.row_keys[row_idx].as_deref() {
                    Some(rk) => rk == tk.as_str(),
                    None => self.literal_equal(target, &literal)?,
                },
                (Value::Lit(expected), _, _) => {
                    let expected = expected.clone();
                    self.literal_equal(&expected, &literal)?
                }
                (Value::Var(v), Some(current), _) => {
                    let _ = v;
                    self.literal_equal(current, &literal)?
                }
                (Value::Var(v), None, _) => {
                    data.insert((*v).to_string(), literal.clone());
                    value_bound = Some((*v).to_string());
                    true
                }
            };
            if matches {
                // A derived value must still hold in the model: its atom stays.
                if !asserted { kept.push((at, literal.clone())); }
                self.run(at + 1, objects, same, kept, data)?;
                if !asserted { kept.pop(); }
            }
            if let Some(v) = value_bound { data.remove(&v); }
            if bound_here { objects.pop(); }
            if same_here { same.pop(); }
        }
        Ok(())
    }
}

/// Lexical form and datatype (local name in the XML Schema namespace, `""`
/// for a plain or language-tagged literal, the full token otherwise).
fn split_literal(literal: &str) -> Option<(&str, &str)> {
    let close = literal.rfind('"')?;
    if !literal.starts_with('"') || close == 0 { return None; }
    let lexical = &literal[1..close];
    let rest = &literal[close + 1..];
    let datatype = match rest.strip_prefix("^^") {
        None => "",
        Some(t) => t.strip_prefix("xsd:")
            .or_else(|| t.strip_prefix("<http://www.w3.org/2001/XMLSchema#").and_then(|t| t.strip_suffix('>')))
            .unwrap_or(t),
    };
    Some((lexical, datatype))
}

/// A comparison built-in on two literals that the exact rational evaluator
/// does not cover: a binary floating-point operand (the other operand is
/// promoted, as XPath prescribes for the SWRL comparison built-ins), two
/// strings, or two times, dates or date-times written in the same form.
/// `None` when the pair is none of these.
fn compare_literals(operator: &str, left: &str, right: &str) -> Option<bool> {
    use std::cmp::Ordering;
    let operator = operator.trim_start_matches('<').trim_end_matches('>')
        .strip_prefix("http://www.w3.org/2003/11/swrlb#")?;
    let (l, lt) = split_literal(left)?;
    let (r, rt) = split_literal(right)?;
    const NUMERIC: &[&str] = &["integer", "int", "long", "short", "byte", "nonNegativeInteger", "positiveInteger",
        "nonPositiveInteger", "negativeInteger", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
        "decimal", "float", "double"];
    // Values of different kinds are different and unordered: only
    // `notEqual` holds for them.
    let kind = |t: &str| -> Option<u8> {
        if NUMERIC.contains(&t) { Some(0) }
        else if matches!(t, "" | "string" | "normalizedString" | "token") { Some(1) }
        else { match t { "boolean" => Some(2), "time" => Some(3), "date" => Some(4), "dateTime" => Some(5), _ => None } }
    };
    if let (Some(a), Some(b)) = (kind(lt), kind(rt)) {
        if a != b {
            return matches!(operator, "equal" | "notEqual" | "lessThan" | "lessThanOrEqual" | "greaterThan"
                | "greaterThanOrEqual").then_some(operator == "notEqual");
        }
    }
    let binary = |t: &str| matches!(t, "float" | "double");
    let ordering: Option<Ordering> = if NUMERIC.contains(&lt) && NUMERIC.contains(&rt) && (binary(lt) || binary(rt)) {
        let number = |lexical: &str, t: &str| -> Option<f64> {
            let value: f64 = match lexical.trim() {
                "INF" | "+INF" => f64::INFINITY,
                "-INF" => f64::NEG_INFINITY,
                "NaN" => f64::NAN,
                other => other.parse().ok()?,
            };
            Some(if t == "float" { value as f32 as f64 } else { value })
        };
        let (a, b) = (number(l, lt)?, number(r, rt)?);
        match a.partial_cmp(&b) {
            Some(ordering) => Some(ordering),
            // NaN: only `notEqual` holds.
            None => return Some(operator == "notEqual"),
        }
    } else if matches!(lt, "" | "string") && matches!(rt, "" | "string") {
        let tag = |literal: &str| literal.rfind('"').map(|i| literal[i + 1..].starts_with('@')).unwrap_or(false);
        if tag(left) || tag(right) { return None; }
        Some(l.cmp(r))
    } else if lt == rt && matches!(lt, "time" | "date" | "dateTime") {
        // The same shape, and no time zone or `Z` on both: the lexical order is
        // the value order.
        let shape = |x: &str| -> Option<(String, bool)> {
            let (core, zulu) = match x.strip_suffix('Z') { Some(c) => (c, true), None => (x, false) };
            let main = core.split('.').next()?;
            if core.starts_with('-') || core.contains('+') { return None; }
            let digits_only = main.chars().map(|c| if c.is_ascii_digit() { '0' } else { c }).collect::<String>();
            let expected = match lt { "time" => "00:00:00", "date" => "0000-00-00", _ => "0000-00-00T00:00:00" };
            (digits_only == expected && core[main.len()..].chars().skip(1).all(|c| c.is_ascii_digit()))
                .then(|| {
                    // Trailing zeros of a fraction do not change the value.
                    let canonical = if core.contains('.') { core.trim_end_matches('0').trim_end_matches('.') } else { core };
                    (canonical.to_string(), zulu)
                })
        };
        let ((a, az), (b, bz)) = (shape(l)?, shape(r)?);
        if az != bz { return None; }
        Some(a.cmp(&b))
    } else {
        None
    };
    let ordering = ordering?;
    Some(match operator {
        "equal" => ordering == Ordering::Equal,
        "notEqual" => ordering != Ordering::Equal,
        "lessThan" => ordering == Ordering::Less,
        "lessThanOrEqual" => ordering != Ordering::Greater,
        "greaterThan" => ordering == Ordering::Greater,
        "greaterThanOrEqual" => ordering != Ordering::Less,
        _ => return None,
    })
}

fn diagnose(reason: &str) {
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING data-rule tables not used: {reason}");
    }
}

/// The source with every rule over data values replaced by its instances, or
/// the source itself when the conditions of the module docs do not hold.
pub fn encode(text: &str) -> Result<Cow<'_, str>, String> {
    if !text.contains("DLSafeRule") || !(text.contains("DataPropertyAtom") || text.contains("BuiltInAtom"))
        || text.len() > 512 * 1024 * 1024 || std::env::var_os("KM_NO_DATA_RULE_TABLES").is_some()
    {
        return Ok(Cow::Borrowed(text));
    }
    match rewrite(text) {
        Ok(Some(out)) => Ok(Cow::Owned(out)),
        Ok(None) => Ok(Cow::Borrowed(text)),
        Err(reason) => { diagnose(&reason); Ok(Cow::Borrowed(text)) }
    }
}

fn rewrite(text: &str) -> Result<Option<String>, String> {
    let mut parser = Parser::new(text);
    let names = Names::parse(&mut parser)?;
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return Err("no Ontology".into());
    }
    let mut axioms: Vec<Node<'_>> = Vec::new();
    let base = text.as_ptr() as usize;
    let close = loop {
        match parser.peek() {
            None => return Err("unterminated Ontology".into()),
            Some(")") => {
                let tok = parser.next_tok().ok_or("unterminated Ontology")?;
                break (tok.as_ptr() as usize).checked_sub(base).ok_or("foreign token")?;
            }
            Some(_) => axioms.push(parser.parse()?),
        }
    };
    let mut declared_individuals: BTreeSet<String> = BTreeSet::new();
    let mut raw_data_assertions: Vec<(String, &str, String)> = Vec::new();
    let mut rows: Vec<Row<'_>> = Vec::new();
    let mut by_property: HashMap<String, Vec<usize>> = HashMap::new();
    let mut supers: HashMap<String, Vec<String>> = HashMap::new();
    let mut subs: HashMap<String, Vec<String>> = HashMap::new();
    let mut rule_body_props: BTreeSet<String> = BTreeSet::new();
    let mut have: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut equality_free = true;
    // Pass 1: collect the data-property hierarchy and the data properties that
    // actually appear in DL-safe rule bodies so shrinking only affects their
    // downward closure (unrelated data properties remain untouched).
    for axiom in &axioms {
        let Node::List(kind, raw) = axiom else { continue };
        if *kind == "Import" { return Err("imports".into()); }
        let args = strip_annotations(raw);
        match *kind {
            "SubDataPropertyOf" => {
                let (Some(sub), Some(sup)) = (args.first().and_then(|n| n.as_atom()), args.get(1).and_then(|n| n.as_atom()))
                    else { return Err("malformed SubDataPropertyOf".into()) };
                let sub_iri = names.full(sub);
                let sup_iri = names.full(sup);
                supers.entry(sub_iri.clone()).or_default().push(sup_iri.clone());
                subs.entry(sup_iri).or_default().push(sub_iri);
            }
            "EquivalentDataProperties" => {
                let all: Option<Vec<String>> = args.iter().map(|n| n.as_atom().map(|t| names.full(t))).collect();
                let all = all.ok_or("malformed EquivalentDataProperties")?;
                for k in 0..all.len().saturating_sub(1) {
                    if all[k] != all[k + 1] {
                        supers.entry(all[k].clone()).or_default().push(all[k + 1].clone());
                        subs.entry(all[k + 1].clone()).or_default().push(all[k].clone());
                        supers.entry(all[k + 1].clone()).or_default().push(all[k].clone());
                        subs.entry(all[k].clone()).or_default().push(all[k + 1].clone());
                    }
                }
            }
            "DLSafeRule" => {
                for part in args {
                    if let Node::List("Body", atoms) = part {
                        for atom in atoms {
                            if let Node::List("DataPropertyAtom", a) = atom {
                                if let Some(prop) = a.first().and_then(Node::as_atom) {
                                    rule_body_props.insert(names.full(prop));
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut relevant_data_props: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = rule_body_props.into_iter().collect();
    while let Some(prop) = todo.pop() {
        if relevant_data_props.insert(prop.clone()) {
            if let Some(children) = subs.get(&prop) {
                for child in children {
                    if !relevant_data_props.contains(child) {
                        todo.push(child.clone());
                    }
                }
            }
        }
    }
    if relevant_data_props.contains(TOP_DATA_PROPERTY) {
        return Err("owl:topDataProperty occurs in a rule body".into());
    }
    let mut extra_rows: Vec<(String, String)> = Vec::new();
    for axiom in &axioms {
        let Node::List(kind, raw) = axiom else { continue };
        if !preserved(axiom, &names, &relevant_data_props, &mut extra_rows) {
            let mut shown = String::new();
            render(axiom, &HashMap::new(), &mut shown);
            return Err(format!("an axiom can force an unasserted data value: {}", shown.chars().take(200).collect::<String>()));
        }
        if equality_free && !is_equality_free_axiom(axiom) {
            equality_free = false;
        }
        let args = strip_annotations(raw);
        match *kind {
            "Declaration" => {
                if let Some(Node::List("NamedIndividual", inner)) = args.first() {
                    if let Some(tok) = inner.first().and_then(Node::as_atom) {
                        declared_individuals.insert(names.full(tok));
                    }
                }
            }
            "DataPropertyAssertion" => {
                let property = args.first().and_then(|n| n.as_atom()).ok_or("malformed data assertion")?;
                let individual = args.get(1).and_then(|n| n.as_atom()).ok_or("malformed data assertion")?;
                let (literal, used) = glue_literal(&args, 2).ok_or("malformed data assertion")?;
                if args.len() != 2 + used { return Err("malformed data assertion".into()); }
                raw_data_assertions.push((names.full(property), individual, literal));
            }
            _ => {}
        }
    }
    // Materialize data-property assertion rows after `equality_free` is known
    // across the entire ontology. When `equality_free` holds, element
    // duplication separates every anonymous individual from every named
    // individual, so anonymous rows can never bind a DL-safe variable. When
    // `!equality_free`, an anonymous individual (or tracked lenient Skolem
    // anonymous individual) can merge with a named individual via functional
    // roles / cardinalities / nominals: keep its value as an unconstrained
    // non-asserted row (`individual: None, asserted: false`) so matching rules
    // retain `DataPropertyAtom(p subject literal)` and fire iff a named
    // individual inherits the value.
    for (prop_iri, individual, literal) in raw_data_assertions {
        let ind_iri = names.full(individual);
        if individual.starts_with("_:") || super::lenient::is_tracked_skolem_anon_iri(&ind_iri) {
            if equality_free {
                continue;
            }
            if have.insert((prop_iri.clone(), String::new(), literal.clone())) {
                by_property.entry(prop_iri).or_default().push(rows.len());
                rows.push(Row {
                    individual: None,
                    individual_iri: String::new(),
                    literal,
                    asserted: false,
                });
            }
        } else {
            by_property.entry(prop_iri).or_default().push(rows.len());
            rows.push(Row {
                individual: Some(individual),
                individual_iri: ind_iri,
                literal,
                asserted: true,
            });
        }
    }
    for (prop_iri, literal) in extra_rows {
        if have.insert((prop_iri.clone(), String::new(), literal.clone())) {
            by_property.entry(prop_iri).or_default().push(rows.len());
            rows.push(Row {
                individual: None,
                individual_iri: String::new(),
                literal,
                asserted: false,
            });
        }
    }
    const TOP: &str = TOP_DATA_PROPERTY;
    // The properties whose rows count for `property`: itself and its sub-properties.
    let mut below_cache: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut below = |property: &str, known: &BTreeSet<String>| -> BTreeSet<String> {
        if let Some(found) = below_cache.get(property) { return found.clone(); }
        let mut found = BTreeSet::new();
        for start in known {
            let mut seen: BTreeSet<&str> = BTreeSet::from([start.as_str()]);
            let mut todo = vec![start.as_str()];
            while let Some(p) = todo.pop() {
                if p == property || property == TOP { found.insert(start.clone()); break; }
                for q in supers.get(p).into_iter().flatten() {
                    if seen.insert(q) { todo.push(q); }
                }
            }
        }
        below_cache.insert(property.to_string(), found.clone());
        found
    };
    let mut rules: Vec<Rule<'_>> = Vec::new();
    let mut rule_individuals: BTreeMap<String, &str> = BTreeMap::new();
    let mut known_properties: BTreeSet<String> = by_property.keys().cloned().collect();
    for axiom in &axioms {
        let Node::List(head @ "DLSafeRule", raw) = axiom else { continue };
        if !mentions(axiom, &["DataPropertyAtom", "BuiltInAtom"]) { continue; }
        collect_rule_individuals(axiom, &names, &mut rule_individuals);
        let body = raw.iter().find_map(|n| match n { Node::List("Body", atoms) => Some(atoms), _ => None })
            .ok_or("rule without Body")?;
        let rule_head = raw.iter().find_map(|n| match n { Node::List("Head", atoms) => Some(atoms.as_slice()), _ => None })
            .ok_or("rule without Head")?;
        let mut atoms: Vec<DataAtom<'_>> = Vec::new();
        let mut builtins: Vec<RuleAtom> = Vec::new();
        let mut kept: Vec<&Node<'_>> = Vec::new();
        for atom in body {
            match atom {
                Node::List("DataPropertyAtom", a) => atoms.push(parse_data_atom(a, &names)?),
                Node::List("BuiltInAtom", a) => {
                    let a: Vec<&Node<'_>> = a.iter().collect();
                    let iri = a.first().and_then(|n| n.as_atom()).ok_or("malformed built-in atom")?;
                    let mut terms = Vec::new();
                    let mut i = 1;
                    while i < a.len() {
                        if let Some(v) = variable(a[i]) {
                            terms.push(RuleDataTerm::Var(v.to_string()));
                            i += 1;
                        } else {
                            let (literal, used) = glue_literal(&a, i).ok_or("malformed built-in atom")?;
                            terms.push(RuleDataTerm::Literal(literal));
                            i += used;
                        }
                    }
                    builtins.push(RuleAtom::Builtin(format!("<{}>", names.full(iri)), terms));
                }
                other => kept.push(other),
            }
        }
        for atom in rule_head {
            if let Node::List("DataPropertyAtom", a) = atom {
                known_properties.insert(parse_data_atom(a, &names)?.property_iri);
            }
        }
        let start = (head.as_ptr() as usize).checked_sub(base).ok_or("foreign token")?;
        // The rule's closing parenthesis.
        let mut depth = 0usize;
        let mut end = None;
        for token in super::sexpr::tokens(&text[start + head.len()..]) {
            match token {
                "(" => depth += 1,
                ")" => {
                    depth = depth.checked_sub(1).ok_or("unbalanced rule")?;
                    if depth == 0 { end = Some((token.as_ptr() as usize) - base + 1); break; }
                }
                _ => {}
            }
        }
        rules.push(Rule { start, end: end.ok_or("unterminated rule")?, kept, atoms, builtins, head: rule_head });
    }
    // Nothing to do when every data atom already has a literal value: that
    // is the form this rewrite produces.
    let open = |rule: &Rule<'_>| !rule.builtins.is_empty()
        || rule.atoms.iter().any(|atom| matches!(atom.value, Value::Var(_)))
        || rule.head.iter().any(|atom| matches!(atom, Node::List("DataPropertyAtom", a) if a.get(2).is_some_and(|n| variable(n).is_some())));
    if !rules.iter().any(open) { return Ok(None); }
    // Rows the rules can add, to a fixpoint; the last pass gives the instances.
    let mut equal: HashMap<(String, String), Option<bool>> = HashMap::new();
    let mut outputs: Vec<BTreeSet<Instance<'_>>> = Vec::new();
    for round in 0.. {
        if round > 64 { return Err("the rules keep producing new data values".into()); }
        outputs.clear();
        let mut added: Vec<(String, Row<'_>)> = Vec::new();
        let row_keys: Vec<Option<String>> = rows
            .iter()
            .map(|r| super::datatypes::literal_value_key(&r.literal))
            .collect();
        for rule in &rules {
            let tables: Vec<TableIndex> = rule.atoms.iter().map(|atom| {
                let mut found: Vec<usize> = below(&atom.property_iri, &known_properties).iter()
                    .flat_map(|p| by_property.get(p).into_iter().flatten().copied()).collect();
                found.sort_unstable();
                found.dedup();
                let mut by_key: HashMap<String, Vec<usize>> = HashMap::new();
                let mut unkeyed: Vec<usize> = Vec::new();
                for &idx in &found {
                    if let Some(ref k) = row_keys[idx] {
                        by_key.entry(k.clone()).or_default().push(idx);
                    } else {
                        unkeyed.push(idx);
                    }
                }
                TableIndex { all: found, by_key, unkeyed }
            }).collect();
            let mut join = Join {
                rows: &rows, row_keys: &row_keys, tables, names: &names, equality_free, rule,
                equal: &mut equal, steps: 0, out: BTreeSet::new(),
            };
            join.run(0, &mut Vec::new(), &mut Vec::new(), &mut Vec::new(), &mut BTreeMap::new())?;
            for (objects, _, _, values) in &join.out {
                for atom in rule.head {
                    let Node::List("DataPropertyAtom", a) = atom else { continue };
                    let parsed = parse_data_atom(a, &names)?;
                    let individual = match parsed.subject {
                        Subject::Ind(name) => Some(name),
                        Subject::Var(v) => objects.iter().find(|(var, _)| *var == v).map(|(_, ind)| *ind),
                    };
                    let literal = match parsed.value {
                        Value::Lit(literal) => literal,
                        Value::Var(v) => values.iter().find(|(var, _)| var == v).map(|(_, l)| l.clone())
                            .ok_or("a head data variable is not bound by the body")?,
                    };
                    let individual_iri = individual.map(|i| names.full(i)).unwrap_or_default();
                    if have.contains(&(parsed.property_iri.clone(), String::new(), literal.clone())) { continue; }
                    if have.insert((parsed.property_iri.clone(), individual_iri.clone(), literal.clone())) {
                        added.push((parsed.property_iri, Row { individual, individual_iri, literal, asserted: false }));
                    }
                }
            }
            outputs.push(join.out);
        }
        if added.is_empty() { break; }
        if rows.len() + added.len() > 500_000 { return Err("too many derived data values".into()); }
        for (property, row) in added {
            by_property.entry(property).or_default().push(rows.len());
            rows.push(row);
        }
    }
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut instances = 0usize;
    for (rule, out) in rules.iter().zip(&outputs) {
        let mut replacement = String::new();
        for (objects, same, kept_data, values) in out {
            let mut bound: HashMap<&str, &str> = objects.iter().copied().collect();
            for (v, literal) in values {
                bound.insert(v.as_str(), literal.as_str());
            }
            let mut body_text = String::new();
            for atom in &rule.kept {
                render(atom, &bound, &mut body_text);
                body_text.push(' ');
            }
            for (index, literal) in kept_data {
                let atom = &rule.atoms[*index];
                let subject = match atom.subject {
                    Subject::Ind(name) => name.to_string(),
                    Subject::Var(v) => bound.get(v).map(|i| i.to_string()).unwrap_or_else(|| format!("Variable({v})")),
                };
                body_text.push_str(&format!("DataPropertyAtom({} {subject} {literal}) ", atom.property));
            }
            for (a, b) in same {
                body_text.push_str(&format!("SameIndividualAtom({a} {b}) "));
            }
            let mut head_text = String::new();
            for atom in rule.head {
                render(atom, &bound, &mut head_text);
                head_text.push(' ');
            }
            replacement.push_str(&format!("DLSafeRule(Body({}) Head({}))\n", body_text.trim_end(), head_text.trim_end()));
        }
        instances += out.len();
        if instances > MAX_INSTANCES { return Err("too many rule instances".into()); }
        edits.push((rule.start, rule.end, replacement));
    }
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING data-rule tables: {} rule(s) over data values became {instances} instance(s); \
            {} row(s), equality-free={equality_free}", rules.len(), rows.len());
    }
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    for (start, end, replacement) in edits {
        out.push_str(&text[copied..start]);
        out.push_str(&replacement);
        copied = end;
    }
    // Preserve every undeclared named individual constant from replaced rules
    // in `N_I(O)`: a rule with 0 matching data rows becomes empty, which would
    // otherwise shrink `N_I(O)` for any remaining DL-safe rule in the ontology.
    let mut preserved_decls = String::new();
    for (iri, tok) in &rule_individuals {
        if !declared_individuals.contains(iri) {
            preserved_decls.push_str(&format!("\nDeclaration(NamedIndividual({tok}))"));
        }
    }
    if !preserved_decls.is_empty() {
        out.push_str(&text[copied..close]);
        out.push_str(&preserved_decls);
        out.push('\n');
        out.push_str(&text[close..]);
    } else {
        out.push_str(&text[copied..]);
    }
    Ok(Some(out))
}

fn collect_rule_individuals<'a>(node: &Node<'a>, names: &Names, out: &mut BTreeMap<String, &'a str>) {
    let record = |node: Option<&&Node<'a>>, out: &mut BTreeMap<String, &'a str>| {
        if let Some(Node::Atom(tok)) = node.copied() {
            if !tok.starts_with(['"', '@'])
                && !tok.starts_with("^^")
                && !tok.starts_with("_:")
            {
                let iri = names.full(tok);
                if !super::lenient::is_tracked_skolem_anon_iri(&iri) {
                    out.entry(iri).or_insert(tok);
                }
            }
        }
    };
    let Node::List(kind, raw) = node else { return };
    if *kind == "Annotation" { return; }
    let args = strip_annotations(raw);
    match *kind {
        "ClassAtom" => {
            if let Some(ce) = args.first() { collect_rule_individuals(ce, names, out); }
            record(args.get(1), out);
        }
        "ObjectPropertyAtom" => {
            record(args.get(1), out);
            record(args.get(2), out);
        }
        "DataPropertyAtom" => record(args.get(1), out),
        "SameIndividualAtom" | "DifferentIndividualsAtom" | "ObjectOneOf" => {
            for arg in &args { record(Some(arg), out); }
        }
        "ObjectHasValue" => record(args.get(1), out),
        "BuiltInAtom" => {
            let mut i = 1;
            while i < args.len() {
                if let Some((_, used)) = glue_literal(&args, i) {
                    i += used;
                    continue;
                }
                if let Node::Atom(tok) = args[i] {
                    if tok.starts_with('<') || tok.contains(':') {
                        record(Some(&args[i]), out);
                    }
                }
                i += 1;
            }
        }
        "DataRangeAtom" | "Variable" => {}
        _ => {
            for arg in args { collect_rule_individuals(arg, names, out); }
        }
    }
}

fn parse_data_atom<'a>(a: &[Node<'a>], names: &Names) -> Result<DataAtom<'a>, String> {
    let a: Vec<&Node<'a>> = a.iter().collect();
    let property = a.first().and_then(|n| n.as_atom()).ok_or("data atom on a property expression")?;
    let subject = match a.get(1) {
        Some(node) => match (variable(node), node.as_atom()) {
            (Some(v), _) => Subject::Var(v),
            (None, Some(name)) => Subject::Ind(name),
            _ => return Err("malformed data atom".into()),
        },
        None => return Err("malformed data atom".into()),
    };
    let value = match a.get(2).and_then(|n| variable(n)) {
        Some(v) => { if a.len() != 3 { return Err("malformed data atom".into()); } Value::Var(v) }
        None => {
            let (literal, used) = glue_literal(&a, 2).ok_or("malformed data atom")?;
            if a.len() != 2 + used { return Err("malformed data atom".into()); }
            Value::Lit(literal)
        }
    };
    Ok(DataAtom { property, property_iri: names.full(property), subject, value })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rewritten(body: &str) -> Option<String> {
        match encode(&format!("Prefix(:=<urn:t#>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(<urn:t> {body})")).unwrap() {
            Cow::Owned(out) => Some(out),
            Cow::Borrowed(_) => None,
        }
    }

    const RULE: &str = "DLSafeRule(Body(ClassAtom(:P Variable(:x)) DataPropertyAtom(:age Variable(:x) Variable(:v)) \
        BuiltInAtom(<http://www.w3.org/2003/11/swrlb#greaterThan> Variable(:v) \"17\"^^xsd:integer)) \
        Head(ClassAtom(:Adult Variable(:x))))";

    #[test]
    fn a_rule_with_a_comparison_becomes_its_instances_over_the_asserted_values() {
        let out = rewritten(&format!("DataPropertyAssertion(:age :a \"20\"^^xsd:integer) \
            DataPropertyAssertion(:age :b \"12\"^^xsd:integer) {RULE}")).unwrap();
        assert!(out.contains("DLSafeRule(Body(ClassAtom(:P :a)) Head(ClassAtom(:Adult :a)))"), "{out}");
        assert!(!out.contains(":b))"), "{out}");
        assert!(!out.contains("BuiltInAtom"), "{out}");
    }

    #[test]
    fn rows_of_a_sub_property_count_and_a_join_on_a_value_is_by_value() {
        let out = rewritten("SubDataPropertyOf(:id2 :id) \
            DataPropertyAssertion(:id2 :a \"1\"^^xsd:integer) DataPropertyAssertion(:key :b \"1\"^^xsd:int) \
            DataPropertyAssertion(:key :c \"2\"^^xsd:int) \
            DLSafeRule(Body(DataPropertyAtom(:id Variable(:x) Variable(:v)) DataPropertyAtom(:key Variable(:y) Variable(:v))) \
            Head(ObjectPropertyAtom(:r Variable(:x) Variable(:y))))").unwrap();
        assert!(out.contains("Head(ObjectPropertyAtom(:r :a :b))"), "{out}");
        assert!(!out.contains(":r :a :c"), "{out}");
    }

    #[test]
    fn a_source_that_can_force_an_unasserted_value_is_left_alone() {
        for extra in [
            "SubClassOf(:P DataSomeValuesFrom(:age xsd:integer))",
            "EquivalentClasses(:P DataMinCardinality(1 :age))",
            "SubClassOf(DataAllValuesFrom(:age xsd:integer) :P)",
            "ClassAssertion(DataExactCardinality(1 :age) :a)",
        ] {
            assert!(rewritten(&format!("{extra} DataPropertyAssertion(:age :a \"20\"^^xsd:integer) {RULE}")).is_none(), "{extra}");
        }
        // The same restrictions where removing values keeps the axiom true.
        for extra in [
            "SubClassOf(DataSomeValuesFrom(:age xsd:integer) :P)",
            "SubClassOf(:P DataAllValuesFrom(:age xsd:integer))",
            "DataPropertyRange(:age xsd:integer) FunctionalDataProperty(:age)",
        ] {
            assert!(rewritten(&format!("{extra} DataPropertyAssertion(:age :a \"20\"^^xsd:integer) {RULE}")).is_some(), "{extra}");
        }
    }

    #[test]
    fn data_has_value_data_one_of_and_unrelated_properties_are_soundly_rewritten() {
        // Bounded DataHasValue below the threshold (3 > 17 is false) adds no open rule.
        let low = rewritten(&format!(
            "SubClassOf(:P DataHasValue(:age \"3\"^^xsd:integer)) \
             DataPropertyAssertion(:age :a \"20\"^^xsd:integer) {RULE}"
        )).unwrap();
        assert!(low.contains("DLSafeRule(Body(ClassAtom(:P :a)) Head(ClassAtom(:Adult :a)))"), "{low}");
        assert!(!low.contains("DataPropertyAtom(:age"), "{low}");

        // Bounded DataHasValue above the threshold (20 > 17) retains a non-asserted
        // DataPropertyAtom guard for arbitrary subjects of :P.
        let high = rewritten(&format!(
            "SubClassOf(:P DataHasValue(:age \"20\"^^xsd:integer)) {RULE}"
        )).unwrap();
        assert!(high.contains("DataPropertyAtom(:age Variable(:x) \"20\"^^xsd:integer)"), "{high}");
        assert!(!high.contains("BuiltInAtom"), "{high}");

        // Bounded DataOneOf materializes only the values satisfying the built-in.
        let one_of = rewritten(&format!(
            "SubClassOf(:P DataSomeValuesFrom(:age DataOneOf(\"5\"^^xsd:integer \"18\"^^xsd:integer))) {RULE}"
        )).unwrap();
        assert!(one_of.contains("DataPropertyAtom(:age Variable(:x) \"18\"^^xsd:integer)"), "{one_of}");
        assert!(!one_of.contains("DataPropertyAtom(:age Variable(:x) \"5\""), "{one_of}");

        // An unbounded DataSomeValuesFrom on an unrelated data property does not block rewriting.
        let unrelated = rewritten(&format!(
            "SubClassOf(:Q DataSomeValuesFrom(:other xsd:integer)) \
             DataPropertyAssertion(:age :a \"20\"^^xsd:integer) {RULE}"
        )).unwrap();
        assert!(unrelated.contains("DLSafeRule(Body(ClassAtom(:P :a)) Head(ClassAtom(:Adult :a)))"), "{unrelated}");
    }

    #[test]
    fn rows_of_two_names_join_under_an_equality_atom_when_names_can_be_equal() {
        let rule = "DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v)) DataPropertyAtom(:q Variable(:x) Variable(:w))) \
            Head(ClassAtom(:C Variable(:x))))";
        let facts = "DataPropertyAssertion(:p :a \"1\"^^xsd:integer) DataPropertyAssertion(:q :b \"2\"^^xsd:integer)";
        let plain = rewritten(&format!("{facts} {rule}")).unwrap();
        assert!(!plain.contains("DLSafeRule"), "{plain}");
        let merging = rewritten(&format!("FunctionalObjectProperty(:f) {facts} {rule}")).unwrap();
        assert!(merging.contains("SameIndividualAtom("), "{merging}");
    }

    #[test]
    fn a_value_concluded_by_a_rule_feeds_the_rules_that_read_it() {
        let out = rewritten("DataPropertyAssertion(:age :a \"20\"^^xsd:integer) \
            DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:y) Variable(:x)) DataPropertyAtom(:age Variable(:x) Variable(:v))) \
                Head(DataPropertyAtom(:seen Variable(:y) Variable(:v)))) \
            DLSafeRule(Body(DataPropertyAtom(:seen Variable(:z) Variable(:w)) \
                BuiltInAtom(<http://www.w3.org/2003/11/swrlb#lessThan> Variable(:w) \"30\"^^xsd:integer)) \
                Head(ClassAtom(:Young Variable(:z))))").unwrap();
        assert!(out.contains("DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:y) :a)) Head(DataPropertyAtom(:seen Variable(:y) \"20\"^^xsd:integer)))"), "{out}");
        assert!(out.contains("DLSafeRule(Body(DataPropertyAtom(:seen Variable(:z) \"20\"^^xsd:integer)) Head(ClassAtom(:Young Variable(:z))))"), "{out}");
    }

    #[test]
    fn comparisons_of_binary_floats_strings_and_times() {
        let lt = "http://www.w3.org/2003/11/swrlb#lessThan";
        let eq = "<http://www.w3.org/2003/11/swrlb#equal>";
        assert_eq!(compare_literals(lt, "\"6.2\"^^xsd:double", "\"6.1\"^^xsd:decimal"), Some(false));
        assert_eq!(compare_literals(lt, "\"6\"^^xsd:integer", "\"6.1\"^^xsd:float"), Some(true));
        assert_eq!(compare_literals(eq, "\"NaN\"^^xsd:double", "\"NaN\"^^xsd:double"), Some(false));
        assert_eq!(compare_literals(lt, "\"14:36:12\"^^xsd:time", "\"16:00:00\"^^xsd:time"), Some(true));
        assert_eq!(compare_literals(lt, "\"14:36:12.5\"^^xsd:time", "\"14:36:12\"^^xsd:time"), Some(false));
        assert_eq!(compare_literals(lt, "\"14:36:12Z\"^^xsd:time", "\"16:00:00\"^^xsd:time"), None);
        assert_eq!(compare_literals(eq, "\"a\"", "\"a\"^^xsd:string"), Some(true));
        assert_eq!(compare_literals(eq, "\"a\"@en", "\"a\""), None);
        assert_eq!(compare_literals(lt, "\"Room1\"", "\"16:00:00\"^^xsd:time"), Some(false));
        assert_eq!(compare_literals("http://www.w3.org/2003/11/swrlb#notEqual", "\"1\"^^xsd:int", "\"1\""), Some(true));
        // Two exact numbers stay with the rational evaluator.
        assert_eq!(compare_literals(lt, "\"1\"^^xsd:integer", "\"2\"^^xsd:decimal"), None);
    }

    #[test]
    fn empty_data_rule_expansion_preserves_undeclared_rule_constant_individual() {
        let out = rewritten(
            "ReflexiveObjectProperty(:rf) SubClassOf(:Bad owl:Nothing) \
             DLSafeRule(Body(ObjectPropertyAtom(:rf Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x)))) \
             DLSafeRule(Body(DataPropertyAtom(:dp :c Variable(:v))) Head(ClassAtom(:Bad :c)))"
        ).unwrap();
        assert!(out.contains("Declaration(NamedIndividual(:c))"), "{out}");
    }

    #[test]
    fn object_min_cardinality_and_diff_atom_disable_equality_free() {
        let rule = "DLSafeRule(Body(DataPropertyAtom(:dp1 Variable(:u) Variable(:v)) DataPropertyAtom(:dp2 Variable(:u) Variable(:v))) \
            Head(ClassAtom(:Bad Variable(:u))))";
        let facts = "DataPropertyAssertion(:dp1 :a \"5\"^^xsd:integer) DataPropertyAssertion(:dp2 :b \"5\"^^xsd:integer)";
        for extra in [
            "ClassAssertion(ObjectComplementOf(ObjectMinCardinality(2 :r owl:Thing)) :x)",
            "SubClassOf(ObjectMinCardinality(2 :r owl:Thing) owl:Nothing)",
            "DisjointClasses(:X ObjectMinCardinality(2 :r owl:Thing))",
            "DLSafeRule(Body(DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x))))",
        ] {
            let out = rewritten(&format!("{extra} {facts} {rule}")).unwrap();
            assert!(out.contains("SameIndividualAtom("), "{extra}: {out}");
        }
    }

    #[test]
    fn anonymous_data_assertion_kept_when_not_equality_free() {
        let out = rewritten(
            "FunctionalObjectProperty(:f) \
             ObjectPropertyAssertion(:f :x :a) \
             ObjectPropertyAssertion(:f :x _:b0) \
             DataPropertyAssertion(:dp1 _:b0 \"5\"^^xsd:integer) \
             DataPropertyAssertion(:dp2 :a \"5\"^^xsd:integer) \
             DLSafeRule(Body(DataPropertyAtom(:dp1 Variable(:u) Variable(:v)) DataPropertyAtom(:dp2 Variable(:u) Variable(:v))) \
             Head(ClassAtom(:Bad Variable(:u))))"
        ).unwrap();
        assert!(
            out.contains("DataPropertyAtom(:dp1 :a \"5\"^^xsd:integer)"),
            "anonymous row must emit kept DataPropertyAtom for :a: {out}"
        );
    }

    #[test]
    fn top_data_property_fails_closed() {
        assert!(rewritten(
            "Declaration(NamedIndividual(:a)) \
             DLSafeRule(Body(DataPropertyAtom(owl:topDataProperty Variable(:x) Variable(:v))) Head(ClassAtom(:Bad Variable(:x))))"
        ).is_none());
        assert!(rewritten(
            "SubDataPropertyOf(owl:topDataProperty :p) \
             DLSafeRule(Body(DataPropertyAtom(:p Variable(:x) Variable(:v))) Head(ClassAtom(:Bad Variable(:x))))"
        ).is_none());
    }
}
