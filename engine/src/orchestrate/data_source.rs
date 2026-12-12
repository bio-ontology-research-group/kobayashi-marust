//! Schedule exact source reductions before the nominal CB fallback.
use std::cell::RefCell;
use std::path::{Path, PathBuf};
use super::OrchestrateError;
use crate::frontend::ground_rule_source::GroundedRuleSource;

thread_local! {
    static CACHED_GROUNDED: RefCell<Option<(PathBuf, bool, GroundedRuleSource)>> =
        const { RefCell::new(None) };
}

pub(super) fn take_cached_grounded(path: &Path, project_data_abox: bool) -> Option<GroundedRuleSource> {
    CACHED_GROUNDED.with(|slot| {
        let mut guard = slot.borrow_mut();
        if guard.as_ref().is_some_and(|(cached_path, cached_project, _)| {
            cached_path == path && *cached_project == project_data_abox
        }) {
            guard.take().map(|(_, _, grounded)| grounded)
        } else {
            None
        }
    })
}

/// Whether the grounded source cached for `path` (by [`automatic_candidate`])
/// came from an ontology with DL-safe rules.
pub(super) fn cached_grounded_has_rules(path: &Path) -> bool {
    CACHED_GROUNDED.with(|slot| {
        slot.borrow().as_ref().is_some_and(|(cached_path, project, grounded)| {
            cached_path == path && !*project && grounded.source_rules > 0
        })
    })
}

fn cache_grounded(path: Option<&Path>, project_data_abox: bool, grounded: GroundedRuleSource) {
    if let Some(path) = path {
        CACHED_GROUNDED.with(|slot| {
            *slot.borrow_mut() = Some((path.to_path_buf(), project_data_abox, grounded));
        });
    }
}

pub(super) fn automatic_candidate(path: &Path) -> Result<Option<&'static str>, OrchestrateError> {
    let len = std::fs::metadata(path)?.len();
    if len > 1024 * 1024 * 1024 { return Ok(None); }
    let text = std::fs::read_to_string(path)?;
    // A cost bound for sources without rules. A source with rules needs its
    // rules compiled whatever its size: the other routes refuse rules beside
    // nominals.
    let rules = text.contains("DLSafeRule");
    if len > 16 * 1024 * 1024 && !rules { return Ok(None); }
    if len > 4 * 1024 * 1024 && !rules && !text.contains("HasKey") {
        return Ok(None);
    }
    Ok(plan_with_path(Some(path), &text))
}

#[cfg(test)]
fn plan(text: &str) -> Option<&'static str> {
    plan_with_path(None, text)
}

fn plan_with_path(path: Option<&Path>, text: &str) -> Option<&'static str> {
    // This is a cost bound, not semantic admission. The reducers below and
    // native bridge independently check complete source coverage.
    // User-input validation already profiled exactly this text in its shared
    // traversal; otherwise profile it here.
    let source = match crate::frontend::conformance::cached_source_facts(text)
        .and_then(|facts| facts.source_statistics)
    {
        Some(source) => source,
        None => {
            let mut builder = crate::frontend::profile::SourceProfileBuilder::new();
            crate::frontend::parse::for_each_ontology_child(text, |node| {
                builder.observe(node); Ok(())
            }).ok()?;
            builder.finish(text.len() as u64).source
        }
    };
    let count = |kind: &str| source.axiom_types.get(kind).copied().unwrap_or(0);
    let bounded = source.distinct_classes <= 512 && source.distinct_individuals <= 512
        && source.logical_axioms <= 4_000 && source.imports == 0;
    // Equality now has a native nominal representation. Finite data ranges
    // still require complete cover/value evidence in the converted-input gate.
    let finite_identity = source.rule_axioms == 0 && count("SameIndividual") > 0
        && count("DataPropertyAssertion") == 0 && count("NegativeDataPropertyAssertion") == 0
        && count("DataPropertyRange") > 0
        && crate::frontend::sexpr::tokens(text).any(|token| token == "DataOneOf");
    // The frontend must independently certify an empty DL-safe named domain.
    // Raw profiling may flag datatype rule atoms; only the frontend can prove
    // their vacuity. This hint neither removes rules nor authorizes publication.
    let empty_named_rules = source.rule_axioms > 0 && source.distinct_individuals == 0
        && source.abox_axioms == 0 && source.role_chain_axioms > 0
        && source.distinct_data_properties > 0;
    if bounded && (finite_identity || empty_named_rules) { return Some("native"); }
    if source.rule_axioms > 0 {
        // Exact compilation verifies every source rule and retains non-rule
        // axioms. This hint only schedules an attempt: the native bridge must
        // independently accept the complete transformed source before output.
        // Raw profile support is conservative (for example, an empty-head
        // constraint). The compiler's source/parsed coverage check is the
        // authoritative admission test for this reduction.
        if source.imports == 0 {
            match crate::frontend::ground_rule_source::compile(text, 100_000) {
                // The bound is on what the compilation adds to the source.
                Ok(grounded) if grounded.text.len() <= text.len() + 512 * 1024 * 1024 => {
                    cache_grounded(path, false, grounded);
                    return Some("KM_GROUND_RULE_SOURCE");
                }
                Ok(grounded) => {
                    if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("KM_TIMING ground-rule source not used: {} instance(s) add {} bytes",
                            grounded.instances, grounded.text.len().saturating_sub(text.len()));
                    }
                }
                Err(reason) => {
                    if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("KM_TIMING ground-rule source not compiled: {reason}");
                    }
                }
            }
        }
        return None;
    }
    if text.len() > 4 * 1024 * 1024 { return None; }
    // Functional numeric profiles need the exact source path even without
    // inverse-functional object roles. A successful bounded compiler is only
    // a scheduling hint; native admission still validates its complete output.
    if bounded && (count("DataPropertyAssertion") > 0
        || count("NegativeDataPropertyAssertion") > 0)
        && crate::frontend::numeric_source::normalize(text, 256).ok().flatten().is_some()
    {
        if let Ok(grounded) = crate::frontend::ground_rule_source::compile(text, 100_000) {
            cache_grounded(path, false, grounded);
            return Some("KM_GROUND_RULE_SOURCE");
        }
    }
    // Give ground-source compilation a separate class-count cost bound;
    // keep the existing native/numeric scheduling bounds above unchanged.
    let data_assertions = count("DataPropertyAssertion");
    // A large terminology with a sparse data ABox can still have a cheap exact
    // reduction. The file-size bound above and the compiler's instance limit
    // remain in force; this only widens which complete-or-defer attempt runs.
    let bounded_terminology = (source.distinct_classes <= 1024
        && source.logical_axioms <= 4_000)
        || (source.distinct_classes <= 4096 && source.logical_axioms <= 40_000
            && data_assertions <= 16);
    let small_data_abox = bounded_terminology && source.distinct_individuals <= 512
        && (1..=512).contains(&data_assertions);
    // Dense functional data ABoxes with a small terminology also fit the
    // native retained-base schedule. Bound object names plus asserted values
    // together, leaving room below its conditional-full individual limit.
    let dense_data_abox = source.distinct_classes <= 512
        && source.logical_axioms <= 20_000
        && source.distinct_individuals.saturating_add(data_assertions) <= 8_000
        && (513..=4_096).contains(&data_assertions)
        && count("FunctionalDataProperty") > 0;
    if !(small_data_abox || dense_data_abox) || source.imports != 0
        || source.unsupported_rule_axioms != 0 {
        return None;
    }
    // The complete ground-source compiler also supports non-functional data
    // assertions. Requiring an inverse-functional object role here stranded
    // accepted string-valued ABoxes on the nominal CB fallback. Keep bounded
    // scheduling and independently checked compiler/bridge admission.
    if count("FunctionalDataProperty") > 0 && source.inverse_functional_role_axioms > 0 {
        if let Ok(projected) = crate::frontend::data_abox_projection::project(text) {
            cache_grounded(
                path,
                true,
                GroundedRuleSource {
                    text: projected,
                    source_rules: 0,
                    instances: 0,
                    private_classes: Default::default(),
                    private_individuals: Default::default(),
                    private_roles: Default::default(),
                },
            );
            return Some("KM_DATA_ABOX_PROJECT");
        }
    }
    if let Ok(grounded) = crate::frontend::ground_rule_source::compile(text, 100_000) {
        cache_grounded(path, false, grounded);
        Some("KM_GROUND_RULE_SOURCE")
    } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str = r#"Ontology(Declaration(Class(<urn:C>))
        InverseFunctionalObjectProperty(<urn:r>) FunctionalDataProperty(<urn:p>)
        DataPropertyAssertion(<urn:p> <urn:a> "red"^^xsd:string))"#;
    #[test]
    fn dense_functional_data_abox_requires_bounded_complete_compilation() {
        let _test_env = crate::test_env::write();
        let assertions = (0..513).map(|i|
            format!("DataPropertyAssertion(:p :a{i} \"red{i}\"^^xsd:string) "))
            .collect::<String>();
        let source = format!("Prefix(:=<urn:test:>) Ontology(Declaration(Class(:C)) \
            FunctionalDataProperty(:p) {assertions})");
        assert_eq!(plan(&source), Some("KM_GROUND_RULE_SOURCE"));
        // E19: a value shared by two individuals no longer keeps the source
        // off the bridge reductions (the bridge requeues the witnesses a
        // prune removes).
        let shared = source.replace("\"red1\"", "\"red0\"");
        assert_eq!(plan(&shared), Some("KM_GROUND_RULE_SOURCE"));
        assert_eq!(plan(&source.replace("FunctionalDataProperty(:p)", "")), None);
        assert_eq!(plan(&source.replace("xsd:string", "<urn:unknown>")), None);
        assert_eq!(plan(&source.replace("Ontology(", "Ontology(Import(<urn:missing>)")), None);
        let large_tbox = source.replace("Ontology(", &format!("Ontology({}",
            (0..513).map(|i| format!("Declaration(Class(:C{i})) ")).collect::<String>()));
        assert_eq!(plan(&large_tbox), None);
        let oversized = source.replace("Ontology(", &format!("Ontology({}",
            (0..8_000).map(|i| format!("Declaration(NamedIndividual(:extra{i})) "))
                .collect::<String>()));
        assert_eq!(plan(&oversized), None);
    }
    #[test]
    fn scheduling_requires_complete_reduction_and_preserves_rule_fences() {
        let _test_env = crate::test_env::write();
        assert_eq!(plan(SOURCE), Some("KM_DATA_ABOX_PROJECT"));
        let coupled = SOURCE.replacen("Ontology(",
            "Ontology(SubClassOf(<urn:C> DataSomeValuesFrom(<urn:p> xsd:string)) ", 1);
        assert_eq!(plan(&coupled), Some("KM_GROUND_RULE_SOURCE"));
        for extra in ["Import(<urn:missing>)", "DLSafeRule(Body(UnknownAtom()) Head())"] {
            assert_eq!(plan(&SOURCE.replacen("Ontology(", &format!("Ontology({extra} "), 1)), None);
        }
        assert_eq!(plan(&SOURCE.replace("xsd:string", "<urn:unknown>")), None);
        assert_eq!(plan(&SOURCE.replace("InverseFunctionalObjectProperty(<urn:r>)", "")),
            Some("KM_GROUND_RULE_SOURCE"));
    }
    #[test]
    fn nonfunctional_string_abox_schedules_only_after_complete_compilation() {
        let _test_env = crate::test_env::write();
        let source = r#"Prefix(:=<urn:test:>) Ontology(
            Declaration(Class(:Author)) Declaration(DataProperty(:name))
            DataPropertyDomain(:name :Author) DataPropertyRange(:name xsd:string)
            DataPropertyAssertion(:name :document "first")
            DataPropertyAssertion(:name :document "second"))"#;
        assert_eq!(plan(source), Some("KM_GROUND_RULE_SOURCE"));
        assert_eq!(plan(&source.replace("\"first\"", "\"first\"^^<urn:unknown>")), None);
        assert_eq!(plan(&source.replace("Ontology(", "Ontology(Import(<urn:missing>)")), None);
        let sparse_large = source.replace("Ontology(", &format!("Ontology({}",
            (0..1025).map(|i| format!("Declaration(Class(:C{i})) ")).collect::<String>()));
        assert_eq!(plan(&sparse_large), Some("KM_GROUND_RULE_SOURCE"));
        let dense_large = sparse_large.replace("Ontology(", &format!("Ontology({}",
            (0..15).map(|i| format!("DataPropertyAssertion(:name :document \"extra{i}\") "))
                .collect::<String>()));
        assert_eq!(plan(&dense_large), None);
        let oversized = source.replace("Ontology(", &format!("Ontology({}",
            (0..4097).map(|i| format!("Declaration(Class(:C{i})) ")).collect::<String>()));
        assert_eq!(plan(&oversized), None);
    }

    #[test]
    fn automatic_rules_require_exact_complete_source_compilation() {
        let _test_env = crate::test_env::write();
        let source = r#"Ontology(Declaration(NamedIndividual(<urn:a>))
            DLSafeRule(Body(ClassAtom(<urn:A> Variable(<urn:x>)))
                Head(ClassAtom(<urn:B> Variable(<urn:x>)))))"#;
        assert_eq!(plan(source), Some("KM_GROUND_RULE_SOURCE"));
        assert_eq!(plan(&source.replace("Ontology(","Ontology(Import(<urn:missing>)")), None);
        assert_eq!(plan(&source.replace("ClassAtom(<urn:A>","UnknownAtom(<urn:A>")), None);
        assert_eq!(plan("Ontology(DLSafeRule(Body() Head()))"), Some("KM_GROUND_RULE_SOURCE"));
    }

    #[test]
    fn numeric_profiles_schedule_without_inverse_functional_object_roles() {
        let _test_env = crate::test_env::write();
        let source = r#"Prefix(:=<urn:test:>) Ontology(
            FunctionalDataProperty(:p)
            EquivalentClasses(:A DataSomeValuesFrom(:p
                DatatypeRestriction(xsd:integer xsd:minExclusive "3"^^xsd:integer)))
            DataPropertyAssertion(:p :a "3"^^xsd:integer)
            ClassAssertion(:A :a))"#;
        assert_eq!(plan(source), Some("KM_GROUND_RULE_SOURCE"));
        assert_eq!(plan(&source.replace("FunctionalDataProperty(:p)", "")), None);
        assert_eq!(plan(&source.replace("Ontology(",
            "Ontology(SubDataPropertyOf(:p :q) ")), None);
    }

}

#[cfg(test)]
mod facts_tests {
    /// With `KM_CORPUS_DIR`, check every corpus document: the statistics computed
    /// in the shared conformance traversal equal the scheduling scan's own.
    #[test]
    fn cached_source_statistics_equal_the_scheduling_scan() {
        let _test_env = crate::test_env::write();
        let mut docs = vec![super::tests_source()];
        if let Some(dir) = std::env::var_os("KM_CORPUS_DIR") {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if std::fs::metadata(&path).unwrap().len() <= 4 * 1024 * 1024 {
                    docs.push(std::fs::read_to_string(path).unwrap());
                }
            }
        }
        let _cache = crate::test_env::EnvVar::set("KM_CACHE_CONFORMANCE", "1");
        let mut compared = 0;
        for text in docs {
            if crate::frontend::conformance::check_user_source(&text).is_err() { continue; }
            let cached = crate::frontend::conformance::cached_source_facts(&text)
                .and_then(|facts| facts.source_statistics).expect("cached statistics");
            let mut builder = crate::frontend::profile::SourceProfileBuilder::new();
            crate::frontend::parse::for_each_ontology_child(&text, |node| {
                builder.observe(node); Ok(())
            }).unwrap();
            assert_eq!(cached, builder.finish(text.len() as u64).source);
            compared += 1;
        }
        assert!(compared >= 1);
    }
}

#[cfg(test)]
fn tests_source() -> String {
    r#"Prefix(:=<urn:test:>) Ontology(Declaration(Class(:Author)) Declaration(DataProperty(:name))
        DataPropertyDomain(:name :Author) DataPropertyRange(:name xsd:string)
        DataPropertyAssertion(:name :document "first"))"#.to_owned()
}
