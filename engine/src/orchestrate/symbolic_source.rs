//! Checked symbolic bounds are consumed only by the native source bridge.
//! Ordinary CB/EL workers never receive this representation.
use super::{Classification, ClassificationEvidence, OrchestrateError};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

/// A scheduling hint only: semantic admission still uses the complete typed
/// source handoff. Bound the extra source read on the ordinary fast paths.
pub(super) fn automatic_candidate(path: &Path) -> Result<Option<String>, OrchestrateError> {
    if std::fs::metadata(path)?.len() > 64 * 1024 * 1024 { return Ok(None); }
    let text = std::fs::read_to_string(path)?;
    let high = crate::frontend::conformance::cached_source_facts(&text)
        .map_or_else(|| high_object_cardinality_without_rules(&text),
            |facts| facts.high_object_cardinality_without_rules);
    if high { Ok(Some(text)) } else { Ok(None) }
}

fn high_object_cardinality_without_rules(text: &str) -> bool {
    let mut tokens = crate::frontend::sexpr::tokens(text).peekable();
    let mut high = false;
    while let Some(token) = tokens.next() {
        if token == "DLSafeRule" && tokens.peek() == Some(&"(") { return false; }
        if matches!(
            token,
            "ObjectMinCardinality"
                | "ObjectMaxCardinality"
                | "ObjectExactCardinality"
                | "DataMinCardinality"
                | "DataMaxCardinality"
                | "DataExactCardinality"
        )
            && tokens.peek() == Some(&"(") {
            tokens.next();
            if let Some(bound) = tokens.next() {
                high |= bound.parse::<u64>().map_or(false, |n| n >= 128);
            }
        }
    }
    high
}

pub(super) fn classify(path: &Path) -> Result<ClassificationEvidence, OrchestrateError> {
    classify_text(std::fs::read_to_string(path)?)
}

pub(super) fn classify_text(text: String) -> Result<ClassificationEvidence, OrchestrateError> {
    if super::reference_force_enabled() {
        return Err(OrchestrateError::OutOfFragment("KM_REFERENCE_FORCE=1".into()));
    }
    if crate::tableau::ht_lean_certification_requested() {
        return Err(OrchestrateError::OutOfFragment(
            "symbolic source bridge cannot bypass requested HT runtime certification".into()));
    }
    if std::env::var_os("KM_TRIGGER_ABSORB").is_none() {
        std::env::set_var("KM_TRIGGER_ABSORB", "1");
    }
    let frontend = crate::frontend::ofn_to_symbolic_frontend(&text)
        .map_err(|error| OrchestrateError::OutOfFragment(error.0))?;
    drop(text);
    let input = frontend.source_bridge_input().map_err(OrchestrateError::OutOfFragment)?;
    let source = frontend.evidence();
    let names: HashSet<String> = source.named.iter().cloned().collect();
    let iris = source.iri_map.clone();
    // Certificate mode: name the written graphs' classes by source IRIs (this
    // path does not pass the frontend run that sets the map otherwise).
    if crate::konclude_ht::bridge::ht_cert_dir().is_some() {
        crate::konclude_ht::bridge::ht_cert_set_iri_map(
            iris.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
        );
    }
    let asserted = source.asserted_classes.clone();
    let inconsistent = source.abox_inconsistent;
    if names.iter().any(|name| !iris.contains_key(name)) {
        return Err(OrchestrateError::OutOfFragment("symbolic source lacks a public class IRI".into()));
    }
    let export_meta = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some().then(|| {
        super::frontend_run::Meta {
            iri_map: source.iri_map.clone(),
            named: source.named.clone(),
            declared: source.declared.clone(),
            el_rbox_safe: source.el_rbox_safe,
            abox_inconsistent: source.abox_inconsistent,
            asserted_classes: source.asserted_classes.clone(),
            profile: source.profile.clone(),
            route: source.route.clone(),
            uncarried_data_assertions: source.uncarried_data_assertions,
            dropped_source_axioms: source.dropped_source_axioms.clone(),
            route_approximations: source.route_approximations.clone(),
            one_sorted_data_successors: source.one_sorted_data_successors,
            ieee_thresholds_intervals: source.ieee_thresholds_intervals,
            rbox: source.rbox.clone(),
            data_roles: source.data_roles.clone(),
            nominal_abox: source.nominal_abox.clone(),
            separable_abox_export: source.separable_abox_export.clone(),
            synthetic: source.synthetic.clone(),
            synthetic_classes: source.synthetic_classes.clone(),
            ground_private_classes: source.ground_private_classes.clone(),
            synthetic_individuals: source.synthetic_individuals.clone(),
            synthetic_roles: source.synthetic_roles.clone(),
        }
    });
    // The native input owns the complete source evidence now. Do not retain
    // the large frontend clause representation beside the completion graph.
    drop(frontend);
    crate::mem::release_transient_heap();
    let output = crate::tableau::run_bridge_producer_input_typed(input)
        .map_err(|error| OrchestrateError::OutOfFragment(format!("symbolic source bridge deferred ({error})")))?;
    let classification = map_output(output, &names, &iris, &asserted, inconsistent);
    if let Some(meta) = export_meta {
        super::model_export::record_symbolic_source_export(meta, classification.consistent);
    }
    Ok(ClassificationEvidence {
        classification,
        grouped_subsumptions: None,
        consistency_certified: true,
    })
}

fn map_output(output: crate::tableau::TOutput, names: &HashSet<String>,
    iris: &BTreeMap<String, String>, asserted: &[String], frontend_inconsistent: bool) -> Classification {
    let full = |name: &str| iris.get(name).cloned().unwrap_or_else(|| name.to_owned());
    let mut unsatisfiable: BTreeSet<String> = output.unsatisfiable.iter().map(|name| full(name)).collect();
    let mut pairs = BTreeSet::new();
    for [left, right] in output.subsumptions {
        if super::is_bottom(&full(&right)) { unsatisfiable.insert(full(&left)); }
        else if names.contains(&left) && names.contains(&right) && left != right {
            pairs.insert([full(&left), full(&right)]);
        }
    }
    let consistent = output.consistent && !frontend_inconsistent
        && !asserted.iter().any(|name| unsatisfiable.contains(&full(name)));
    let public: HashSet<String> = names.iter().map(|name| full(name)).collect();
    if !consistent {
        let mut all_public: Vec<String> = public.into_iter().collect();
        all_public.sort();
        return Classification { consistent: false, subsumptions: vec![], unsatisfiable: all_public, dropped: 0, approximate: None };
    }
    Classification { consistent, subsumptions: pairs.into_iter().collect(),
        unsatisfiable: unsatisfiable.into_iter().filter(|name| public.contains(name)).collect(), dropped: 0, approximate: None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn automatic_hint_uses_constructor_tokens_and_excludes_rule_sources() {
        let _test_env = crate::test_env::write();
        for construct in [
            "ObjectMinCardinality",
            "ObjectMaxCardinality",
            "ObjectExactCardinality",
            "DataMinCardinality",
            "DataMaxCardinality",
            "DataExactCardinality",
        ] {
            assert!(high_object_cardinality_without_rules(&format!("{construct} ( # bound\n128 :r :F)")));
            assert!(!high_object_cardinality_without_rules(&format!("{construct}(127 :r :F)")));
        }
        for text in [r#"Annotation(:p "ObjectMinCardinality(999 :r)")"#,
            "Declaration(Class(<urn:ObjectMinCardinality(999)>))",
            "# ObjectMinCardinality(999 :r)\nOntology()",
            "DataMinCardinality(127 :r)",
            "ObjectMinCardinality(128 :r) DLSafeRule(Body() Head())",
            "DataMinCardinality(999 :r) DLSafeRule(Body() Head())",
            "DLSafeRule(Body() Head()) ObjectMinCardinality(128 :r)"] {
            assert!(!high_object_cardinality_without_rules(text), "{text}");
        }
    }

    #[test]
    fn symbolic_publication_retains_public_iris_and_global_clashes() {
        let _test_env = crate::test_env::write();
        let names = HashSet::from(["Q_public".into(), "B".into()]);
        let iris = BTreeMap::from([("Q_public".into(), "urn:A".into()), ("B".into(), "urn:B".into())]);
        let output = || crate::tableau::TOutput { consistent: true,
            subsumptions: vec![["Q_public".into(), "B".into()], ["Q_public".into(), "__aux".into()]],
            unsatisfiable: vec!["B".into(), "__aux".into()] };
        let result = map_output(output(), &names, &iris, &[], false);
        assert_eq!(result.subsumptions, vec![["urn:A".to_owned(), "urn:B".to_owned()]]);
        assert_eq!(result.unsatisfiable, vec!["urn:B"]);
        for result in [map_output(output(), &names, &iris, &["B".into()], false),
            map_output(output(), &names, &iris, &[], true)] {
            assert!(!result.consistent);
            assert!(result.subsumptions.is_empty());
            assert_eq!(result.unsatisfiable, vec!["urn:A".to_owned(), "urn:B".to_owned()]);
        }
    }
}

#[cfg(test)]
mod facts_tests {
    /// With `KM_CORPUS_DIR`, check every corpus document: the fact computed in
    /// the shared conformance traversal equals the token scan it replaces.
    #[test]
    fn cached_cardinality_fact_equals_the_token_scan() {
        let _test_env = crate::test_env::write();
        let decl = "Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) \
            Declaration(ObjectProperty(<urn:r>)) Declaration(ObjectProperty(<urn:s>)) \
            Declaration(DataProperty(<urn:d>))";
        let mut docs = [
            "SubClassOf(<urn:A> ObjectMinCardinality(128 <urn:r>))",
            "SubClassOf(<urn:A> ObjectMaxCardinality(127 <urn:r>))",
            "SubClassOf(<urn:A> ObjectExactCardinality(999 <urn:r> <urn:B>)) DLSafeRule(Body() Head())",
            "SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> ObjectMinCardinality(200 <urn:s>)))",
            "SubClassOf(<urn:A> DataMinCardinality(200 <urn:d>))",
            "SubClassOf(<urn:A> DataExactCardinality(127 <urn:d>))",
        ].map(|axioms| format!("Ontology({decl} {axioms})")).to_vec();
        if let Some(dir) = std::env::var_os("KM_CORPUS_DIR") {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if std::fs::metadata(&path).unwrap().len() <= 8 * 1024 * 1024 {
                    docs.push(std::fs::read_to_string(path).unwrap());
                }
            }
        }
        let _cache = crate::test_env::EnvVar::set("KM_CACHE_CONFORMANCE", "1");
        let mut compared = 0;
        for text in docs {
            if crate::frontend::conformance::check_user_source(&text).is_err() { continue; }
            let facts = crate::frontend::conformance::cached_source_facts(&text).expect("cached facts");
            assert_eq!(facts.high_object_cardinality_without_rules,
                super::high_object_cardinality_without_rules(&text));
            compared += 1;
        }
        assert!(compared >= 3);
    }
}
