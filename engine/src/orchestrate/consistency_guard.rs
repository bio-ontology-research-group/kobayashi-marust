//! Fail-closed consistency cross-check at the classification publication boundary.
//!
//! Under OWL 2 Direct Semantics, an ontology cannot be both consistent and have
//! an unsatisfiable class `C` that is forced to be inhabited by an assertion
//! (`ClassAssertion(C a)`, an intersection/union forced unsatisfiable, or a
//! domain/range of an asserted property). Whenever an exact, consistent answer
//! reports at least one unsatisfiable class, verify that no assertion in the
//! reasoned source inhabits one; refuse to publish if a contradiction is found.

use std::collections::{BTreeMap, HashSet};
use std::path::Path;

use crate::frontend::iri::{parse_prefixes, resolve_token_or_self, OWL_NOTHING_IRI};
use crate::frontend::parse::{for_each_ontology_child, strip_annotations};
use crate::frontend::sexpr::Node;

use super::{input, ClassificationEvidence, OrchestrateError};

fn obj_prop_iri(node: &Node<'_>, prefixes: &BTreeMap<String, String>) -> Option<String> {
    match node {
        Node::Atom(tok) => Some(resolve_token_or_self(tok, prefixes).into_owned()),
        Node::List("ObjectInverseOf", raw) => {
            let args = strip_annotations(raw);
            if args.len() == 1 {
                args[0]
                    .as_atom()
                    .map(|tok| resolve_token_or_self(tok, prefixes).into_owned())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// If `expr` is forced unsatisfiable solely from `unsat` (and `owl:Nothing`),
/// return the offending class IRI.
fn forced_unsat(
    expr: &Node<'_>,
    prefixes: &BTreeMap<String, String>,
    unsat: &HashSet<&str>,
) -> Option<String> {
    match expr {
        Node::Atom(tok) => {
            let full = resolve_token_or_self(tok, prefixes);
            (full.as_ref() == OWL_NOTHING_IRI || unsat.contains(full.as_ref()))
                .then(|| full.into_owned())
        }
        Node::List("ObjectIntersectionOf", raw) => {
            let args = strip_annotations(raw);
            args.iter()
                .find_map(|member| forced_unsat(member, prefixes, unsat))
        }
        Node::List("ObjectUnionOf", raw) => {
            let args = strip_annotations(raw);
            if args.is_empty() {
                return None;
            }
            let mut first = None;
            for member in args {
                let hit = forced_unsat(member, prefixes, unsat)?;
                if first.is_none() {
                    first = Some(hit);
                }
            }
            first
        }
        _ => None,
    }
}

pub(crate) fn check_source_text(
    text: &str,
    unsatisfiable: &[String],
) -> Result<(), OrchestrateError> {
    if unsatisfiable.is_empty() {
        return Ok(());
    }
    if !text.contains("ClassAssertion")
        && !text.contains("ObjectPropertyAssertion")
        && !text.contains("DataPropertyAssertion")
    {
        return Ok(());
    }
    let prefixes = match parse_prefixes(text) {
        Ok(p) => p,
        Err(_) => return Ok(()),
    };
    let unsat: HashSet<&str> = unsatisfiable.iter().map(String::as_str).collect();
    let mut asserted_obj_props: HashSet<String> = HashSet::new();
    let mut asserted_data_props: HashSet<String> = HashSet::new();
    let mut unsat_obj_endpoints: Vec<(String, String)> = Vec::new();
    let mut unsat_data_domains: Vec<(String, String)> = Vec::new();
    let mut contradiction: Option<String> = None;

    let _ = for_each_ontology_child(text, |node| {
        if contradiction.is_some() {
            return Ok(());
        }
        let Node::List(kind, raw) = node else {
            return Ok(());
        };
        let args = strip_annotations(raw);
        match *kind {
            "ClassAssertion" if args.len() == 2 => {
                if let Some(cls) = forced_unsat(args[0], &prefixes, &unsat) {
                    contradiction = Some(format!(
                        "asserted class <{cls}> is reported unsatisfiable in a consistent answer"
                    ));
                }
            }
            "ObjectPropertyAssertion" if args.len() == 3 => {
                if let Some(prop) = obj_prop_iri(args[0], &prefixes) {
                    asserted_obj_props.insert(prop);
                }
            }
            "DataPropertyAssertion" if args.len() >= 3 => {
                if let Some(prop) = args[0].as_atom() {
                    asserted_data_props.insert(resolve_token_or_self(prop, &prefixes).into_owned());
                }
            }
            "ObjectPropertyDomain" | "ObjectPropertyRange" if args.len() == 2 => {
                if let (Some(prop), Some(cls)) = (
                    obj_prop_iri(args[0], &prefixes),
                    forced_unsat(args[1], &prefixes, &unsat),
                ) {
                    unsat_obj_endpoints.push((prop, cls));
                }
            }
            "DataPropertyDomain" if args.len() == 2 => {
                if let (Some(prop), Some(cls)) = (
                    args[0]
                        .as_atom()
                        .map(|t| resolve_token_or_self(t, &prefixes).into_owned()),
                    forced_unsat(args[1], &prefixes, &unsat),
                ) {
                    unsat_data_domains.push((prop, cls));
                }
            }
            _ => {}
        }
        Ok(())
    });

    if let Some(detail) = contradiction {
        return Err(OrchestrateError::OutOfFragment(format!(
            "consistency cross-check failed: {detail}; refusing to publish contradictory verdict"
        )));
    }
    for (prop, cls) in unsat_obj_endpoints {
        if asserted_obj_props.contains(&prop) {
            return Err(OrchestrateError::OutOfFragment(format!(
                "consistency cross-check failed: asserted object property <{prop}> has \
                 unsatisfiable domain/range <{cls}> in a consistent answer; \
                 refusing to publish contradictory verdict"
            )));
        }
    }
    for (prop, cls) in unsat_data_domains {
        if asserted_data_props.contains(&prop) {
            return Err(OrchestrateError::OutOfFragment(format!(
                "consistency cross-check failed: asserted data property <{prop}> has \
                 unsatisfiable domain <{cls}> in a consistent answer; \
                 refusing to publish contradictory verdict"
            )));
        }
    }
    Ok(())
}

/// Verify that an exact, consistent classification result does not contradict
/// explicit assertions in the reasoned source.
pub(crate) fn check_no_asserted_unsat(
    ont: &Path,
    evidence: &ClassificationEvidence,
) -> Result<(), OrchestrateError> {
    let c = &evidence.classification;
    if !c.consistent
        || c.unsatisfiable.is_empty()
        || c.approximate.is_some()
        || c.dropped > 0
    {
        return Ok(());
    }
    let prepared = match input::prepare_for_reasoning(ont) {
        Ok(p) => p,
        Err(_) => return Ok(()),
    };
    let raw = match std::fs::read_to_string(prepared.path()) {
        Ok(s) => s,
        Err(_) => return Ok(()),
    };
    let text = if crate::frontend::lenient::enabled() {
        let _env_guard = crate::routing::EnvironmentGuard::capture();
        match crate::frontend::lenient::rewrite_source(&raw) {
            Ok((rewritten, _)) => rewritten,
            Err(_) => std::borrow::Cow::Borrowed(raw.as_str()),
        }
    } else {
        std::borrow::Cow::Borrowed(raw.as_str())
    };
    check_source_text(&text, &c.unsatisfiable)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ofn(body: &str) -> String {
        format!(
            "Prefix(:=<http://ex/>)\nOntology(<http://ex/o>\n{body}\n)\n"
        )
    }

    #[test]
    fn rejects_consistent_answer_with_asserted_unsat_class() {
        let _test_env = crate::test_env::read();
        let src = ofn("Declaration(Class(:A)) ClassAssertion(:A :a)");
        let err = check_source_text(&src, &["http://ex/A".into()]).unwrap_err();
        assert!(err.to_string().contains("consistency cross-check failed"));
    }

    #[test]
    fn rejects_asserted_intersection_or_full_union_of_unsat() {
        let _test_env = crate::test_env::read();
        let inter = ofn("ClassAssertion(ObjectIntersectionOf(:B :A) :a)");
        assert!(check_source_text(&inter, &["http://ex/A".into()]).is_err());

        let union_both = ofn("ClassAssertion(ObjectUnionOf(:A :B) :a)");
        assert!(check_source_text(&union_both, &["http://ex/A".into(), "http://ex/B".into()]).is_err());
        assert!(check_source_text(&union_both, &["http://ex/A".into()]).is_ok());
    }

    #[test]
    fn rejects_asserted_property_with_unsat_domain_or_range() {
        let _test_env = crate::test_env::read();
        let obj = ofn("ObjectPropertyDomain(:r :A) ObjectPropertyAssertion(:r :a :b)");
        assert!(check_source_text(&obj, &["http://ex/A".into()]).is_err());

        let data = ofn("DataPropertyDomain(:p :A) DataPropertyAssertion(:p :a \"1\"^^xsd:integer)");
        assert!(check_source_text(&data, &["http://ex/A".into()]).is_err());

        let unasserted = ofn("DataPropertyDomain(:p :A)");
        assert!(check_source_text(&unasserted, &["http://ex/A".into()]).is_ok());
    }

    #[test]
    fn allows_unasserted_unsat_class() {
        let _test_env = crate::test_env::read();
        let src = ofn("Declaration(Class(:A)) ClassAssertion(:B :a)");
        assert!(check_source_text(&src, &["http://ex/A".into()]).is_ok());
    }
}
