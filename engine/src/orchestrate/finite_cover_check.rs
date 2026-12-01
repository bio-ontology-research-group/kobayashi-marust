//! Strict, opt-in source certification of the production finite-cover SAT
//! classifier. The independent Lean checker verifies the complete candidate
//! against the same original source snapshot, including all negative bits.
//! A missing checker, disagreement, decline or interruption publishes nothing.

use std::path::Path;
use super::{finite_cover, Classification, ClassificationEvidence, OrchestrateError};
use super::publication_check::Policy;

pub(super) const ENABLE_ENV: &str = "KM_FINITE_COVER_CHECK";
const POLICY: Policy = Policy {
    enable_env: ENABLE_ENV,
    checker_env: "KM_FINITE_COVER_CHECKER",
    budget_env: "KM_FINITE_COVER_CHECK_BUDGET_S",
    binary: "km-owl-finite-cover-publication",
    acceptance_format: "owl-finite-cover-publication-v1",
    record: "finite-cover-source",
};

pub(super) fn enabled() -> bool {
    std::env::var(ENABLE_ENV).as_deref() == Ok("1")
}

fn decline(reason: impl Into<String>) -> OrchestrateError {
    POLICY.decline(reason)
}

#[cfg(test)]
fn accepted_output(bytes: &[u8]) -> bool {
    POLICY.accepted_output(bytes)
}

fn verify(source: &str, answer: &finite_cover::CoverAnswer) -> Result<(), OrchestrateError> {
    let candidate = super::publication_check::candidate(answer.consistent, &answer.supers);
    POLICY.verify(source, &candidate)?;
    eprintln!("{ENABLE_ENV} accepted original-source classification ({} classes)", answer.supers.len());
    Ok(())
}

/// Called only at the outermost classification, before any source rewrite or
/// fallback. Certification is mandatory for every answer in this mode.
pub(super) fn classify(ontology: &Path) -> Result<ClassificationEvidence, OrchestrateError> {
    if crate::frontend::lenient::enabled() {
        return Err(decline("lenient source rewriting is not supported"));
    }
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        return Err(decline("this classification checker does not export models"));
    }
    // This mode certifies the original Functional Syntax text. Conversion
    // from XML/RDF and source rewriting have no refinement theorem here.
    let text = std::fs::read_to_string(ontology)?;
    if crate::frontend::conformance::has_imports(&text).map_err(OrchestrateError::from_conformance)? {
        return Err(decline("unresolved imports"));
    }
    crate::frontend::conformance::check_source(&text).map_err(OrchestrateError::from_conformance)?;
    let answer = finite_cover::classify_cover_full(&text).map_err(|e| decline(e.0))?;
    verify(&text, &answer)?;
    let mut classification = Classification {
        approximate: None, consistent: answer.consistent, subsumptions: vec![],
        unsatisfiable: vec![], dropped: 0,
    };
    if answer.consistent {
        for (a, supers) in answer.supers {
            match supers {
                None => classification.unsatisfiable.push(a),
                Some(supers) => for b in supers {
                    if a != b {
                        classification.subsumptions.push([a.clone(), b]);
                    }
                },
            }
        }
    } else {
        // All rows were checked as unsatisfiable, even on an inconsistent
        // source. Retain this checked full-IRI signature without re-reading
        // the user's path after certification.
        classification.unsatisfiable = answer.supers.into_keys().collect();
    }
    Ok(ClassificationEvidence {
        classification, grouped_subsumptions: None, consistency_certified: true,
    })
}

#[cfg(test)]
mod tests {
    use super::accepted_output;

    #[test]
    fn acceptance_requires_exact_schema_and_true_result() {
        let _test_env = crate::test_env::read();
        assert!(accepted_output(br#"{"format":"owl-finite-cover-publication-v1","accepted":true}"#));
        for bad in [
            br#"{"format":"owl-finite-cover-publication-v1","accepted":false}"#.as_slice(),
            br#"{"format":"other","accepted":true}"#,
            br#"{"format":"owl-finite-cover-publication-v1","accepted":true,"extra":1}"#,
            br#"{"accepted":true}"#,
            br#"{"format":"owl-finite-cover-publication-v1","accepted":1}"#,
            b"accepted",
        ] {
            assert!(!accepted_output(bad));
        }
    }
}
