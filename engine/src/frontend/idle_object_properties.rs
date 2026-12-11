//! Exact source rewrite: axioms of unconstrained positive-only object properties.
//!
//! Suppose a named object property `r` (neither `owl:topObjectProperty` nor
//! `owl:bottomObjectProperty`) occurs, outside annotations and declarations,
//! only in:
//!
//! * positive `ObjectPropertyAssertion(r a b)` (not `ObjectInverseOf`), and/or
//! * positive top-level `SubClassOf(LHS ObjectHasValue(r a))` (not
//!   `ObjectInverseOf`, and `r` does not occur in `LHS`).
//!
//! Removing these axioms while preserving `Declaration(NamedIndividual(a))` for
//! every named individual mentioned in them is exact for consistency, the class
//! hierarchy, unsatisfiable classes, and instance realization:
//!
//! * Every model of the source satisfies the reduced ontology (a subset of the
//!   axioms plus declarations of existing individuals).
//! * Any model `I` of the reduced ontology extends to a model `J` of the source
//!   without altering any class, individual, or other property interpretation by
//!   setting:
//!     `r^J = {(x, a^I) : SubClassOf(LHS ObjectHasValue(r a)) removed, x in LHS^I}`
//!     `    U {(s^I, t^I) : ObjectPropertyAssertion(r s t) removed}`.
//!   Because `r` appears nowhere else (no domain, range, hierarchy, inverse,
//!   functionality, reflexivity, irreflexivity, asymmetry, disjointness, rule,
//!   or key), every remaining axiom keeps its truth value, and every removed
//!   axiom holds by construction. Preserving `Declaration(NamedIndividual(...))`
//!   keeps the named-individual grounding domain of any DL-safe rules identical.
//!
//! `KM_NO_IDLE_OBJECT_PROPERTIES` disables the rewrite. Callers that export
//! concrete models (`KM_EXPORT_MODEL_ACTIVE`) must skip it.

use std::collections::{BTreeMap, BTreeSet};

use super::closed_enumerations::{atoms, axiom_end};
use super::free_datatypes::Names;
use super::parse::strip_annotations;
use super::sexpr::{Node, Parser};

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";

struct Candidate {
    start: usize,
    end: usize,
    prop: String,
    individuals: Vec<(String, String)>,
}

/// Remove positive-only unconstrained object-property assertions and top-level
/// `SubClassOf(LHS ObjectHasValue(r a))` axioms, preserving named-individual
/// declarations. Returns `None` when nothing can be removed.
pub fn encode(text: &str) -> Option<String> {
    if std::env::var_os("KM_NO_IDLE_OBJECT_PROPERTIES").is_some()
        || (!text.contains("ObjectPropertyAssertion") && !text.contains("ObjectHasValue"))
    {
        return None;
    }
    let mut parser = Parser::new(text);
    let mut names = Names { prefixes: Vec::new() };
    while parser.peek() == Some("Prefix") {
        let Ok(Node::List(_, args)) = parser.parse() else { return None };
        let parts: Option<Vec<&str>> = args.iter().map(Node::as_atom).collect();
        let declaration = parts?.concat();
        if let Some((prefix, value)) = declaration.split_once(":=") {
            if let Some(iri) = value.strip_prefix('<').and_then(|v| v.strip_suffix('>')) {
                names.prefixes.push((prefix.to_string(), iri.to_string()));
            }
        }
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return None;
    }
    let base = text.as_ptr() as usize;
    let mut killed: BTreeSet<String> = BTreeSet::from([TOP.to_string(), BOTTOM.to_string()]);
    let mut declared_individuals: BTreeSet<String> = BTreeSet::new();
    let mut candidates: Vec<Candidate> = Vec::new();

    let kill_all = |node: &Node<'_>, names: &Names, killed: &mut BTreeSet<String>| {
        let mut used = Vec::new();
        atoms(node, &mut used);
        killed.extend(used.into_iter().filter_map(|t| names.full(t)));
    };

    let end_of_ontology = loop {
        let token = parser.peek()?;
        if token == ")" {
            break token.as_ptr() as usize - base;
        }
        let Ok(node) = parser.parse() else { return None };
        let Node::List(kind, raw) = &node else { continue };
        let args = strip_annotations(raw);
        let start = kind.as_ptr() as usize - base;
        match *kind {
            "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "Import"
            | "Annotation" => continue,
            "Declaration" => {
                if let Some(Node::List("NamedIndividual", inner)) = args.first() {
                    if let Some(iri) = inner
                        .first()
                        .and_then(Node::as_atom)
                        .and_then(|t| names.full(t))
                    {
                        declared_individuals.insert(iri);
                    }
                }
                continue;
            }
            "ObjectPropertyAssertion" => {
                if args.len() == 3 {
                    if let (Some(p_tok), Some(s_tok), Some(t_tok)) =
                        (args[0].as_atom(), args[1].as_atom(), args[2].as_atom())
                    {
                        if let Some(prop) = names.full(p_tok) {
                            let end = axiom_end(text, start)?;
                            let mut inds = Vec::new();
                            for tok in [s_tok, t_tok] {
                                if let Some(iri) = names.full(tok) {
                                    if !tok.starts_with("_:")
                                        && !super::lenient::is_skolem_anon_iri(&iri)
                                    {
                                        inds.push((iri, tok.to_string()));
                                    }
                                }
                            }
                            candidates.push(Candidate {
                                start,
                                end,
                                prop,
                                individuals: inds,
                            });
                            continue;
                        }
                    }
                }
            }
            "SubClassOf" => {
                if args.len() == 2 {
                    if let Node::List("ObjectHasValue", hv_args) = args[1] {
                        if hv_args.len() == 2 {
                            if let (Some(p_tok), Some(i_tok)) =
                                (hv_args[0].as_atom(), hv_args[1].as_atom())
                            {
                                if let Some(prop) = names.full(p_tok) {
                                    let end = axiom_end(text, start)?;
                                    kill_all(args[0], &names, &mut killed);
                                    let mut inds = Vec::new();
                                    if let Some(iri) = names.full(i_tok) {
                                        if !i_tok.starts_with("_:")
                                            && !super::lenient::is_skolem_anon_iri(&iri)
                                        {
                                            inds.push((iri, i_tok.to_string()));
                                        }
                                    }
                                    candidates.push(Candidate {
                                        start,
                                        end,
                                        prop,
                                        individuals: inds,
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        kill_all(&node, &names, &mut killed);
    };

    let mut spans: BTreeMap<usize, usize> = BTreeMap::new();
    let mut keep_individuals: BTreeMap<String, String> = BTreeMap::new();
    for cand in candidates {
        if killed.contains(&cand.prop) {
            continue;
        }
        spans.insert(cand.start, cand.end);
        for (iri, tok) in cand.individuals {
            if !declared_individuals.contains(&iri) {
                keep_individuals.entry(iri).or_insert(tok);
            }
        }
    }
    if spans.is_empty() {
        return None;
    }

    let mut out = String::with_capacity(text.len());
    let mut copied = 0usize;
    for (start, end) in &spans {
        out.push_str(&text[copied..*start]);
        copied = *end;
    }
    out.push_str(&text[copied..end_of_ontology]);
    if !keep_individuals.is_empty() {
        out.push('\n');
        for tok in keep_individuals.values() {
            out.push_str(&format!("Declaration(NamedIndividual({tok}))\n"));
        }
    }
    out.push_str(&text[end_of_ontology..]);
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!(
            "KM_TIMING idle object properties: {} axiom(s) removed",
            spans.len()
        );
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::encode;

    fn ontology(body: &str) -> String {
        format!("Prefix(:=<urn:t#>)\nOntology(<urn:t>\n{body}\n)\n")
    }

    #[test]
    fn unconstrained_assertions_and_has_value_are_removed_keeping_individuals() {
        let out = encode(&ontology(
            "Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:hv)) \
             AnnotationAssertion(:lbl :r \"r\") \
             ObjectPropertyAssertion(:r :a :b) \
             ObjectPropertyAssertion(:r :r :b) \
             ObjectPropertyAssertion(:r _:gen1 :c) \
             SubClassOf(:C ObjectHasValue(:hv :d)) \
             SubClassOf(:C :D)",
        ))
        .unwrap();
        assert!(!out.contains("ObjectPropertyAssertion"), "{out}");
        assert!(!out.contains("ObjectHasValue"), "{out}");
        assert!(out.contains("SubClassOf(:C :D)"), "{out}");
        for ind in [":a", ":b", ":c", ":d", ":r"] {
            assert!(out.contains(&format!("Declaration(NamedIndividual({ind}))")), "{ind}: {out}");
        }
        assert!(!out.contains("Declaration(NamedIndividual(_:gen1))"), "{out}");
    }

    #[test]
    fn constrained_object_properties_stay() {
        for extra in [
            "ObjectPropertyDomain(:r :A)",
            "ObjectPropertyRange(:r :A)",
            "SubObjectPropertyOf(:r :s)",
            "SubObjectPropertyOf(:s :r)",
            "InverseObjectProperties(:r :s)",
            "FunctionalObjectProperty(:r)",
            "IrreflexiveObjectProperty(:r)",
            "TransitiveObjectProperty(:r)",
            "DisjointObjectProperties(:r :s)",
            "NegativeObjectPropertyAssertion(:r :x :y)",
            "SubClassOf(ObjectHasValue(:r :a) :D)",
            "EquivalentClasses(:C ObjectHasValue(:r :a))",
            "HasKey(:C (:r) ())",
            "DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:D Variable(:x))))",
            "SubClassOf(ObjectSomeValuesFrom(:r :A) :D)",
        ] {
            let src = ontology(&format!(
                "ObjectPropertyAssertion(:r :a :b)\nSubClassOf(:C ObjectHasValue(:r :a))\n{extra}"
            ));
            assert!(encode(&src).is_none(), "should not remove :r when {extra} is present");
        }
    }
}
