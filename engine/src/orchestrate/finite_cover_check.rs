//! Strict, opt-in source certification of the production finite-cover SAT
//! classifier. The independent Lean checker verifies the complete candidate
//! against the same original source snapshot, including all negative bits.
//! A missing checker, disagreement, decline or interruption publishes nothing.

use std::path::{Path, PathBuf};
use std::time::Duration;

use super::{finite_cover, tmpfile, Classification, ClassificationEvidence, OrchestrateError};

pub(super) const ENABLE_ENV: &str = "KM_FINITE_COVER_CHECK";
const CHECKER_ENV: &str = "KM_FINITE_COVER_CHECKER";
const BUDGET_ENV: &str = "KM_FINITE_COVER_CHECK_BUDGET_S";
const CHECKER: &str = "km-owl-finite-cover-publication";

pub(super) fn enabled() -> bool {
    std::env::var(ENABLE_ENV).as_deref() == Ok("1")
}

fn decline(reason: impl Into<String>) -> OrchestrateError {
    OrchestrateError::OutOfFragment(format!("{ENABLE_ENV}: {}; no answer published", reason.into()))
}

fn checker_path() -> Result<PathBuf, OrchestrateError> {
    if let Some(path) = std::env::var_os(CHECKER_ENV).filter(|p| !p.is_empty()) {
        let path = PathBuf::from(path);
        return path.is_file().then_some(path).ok_or_else(|| decline("configured checker is missing"));
    }
    if let Some(dir) = std::env::var_os(crate::lean_checkers::DIR_ENV).filter(|p| !p.is_empty()) {
        let path = PathBuf::from(dir).join(CHECKER);
        return path.is_file().then_some(path).ok_or_else(|| decline("checker missing from KM_LEAN_CHECKERS"));
    }
    let relative = PathBuf::from("lean/.lake/build/bin").join(CHECKER);
    if relative.is_file() {
        return Ok(relative);
    }
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).parent()
        .expect("engine manifest has repository parent").join(relative);
    path.is_file().then_some(path).ok_or_else(|| decline("independent Lean checker is missing"))
}

fn budget() -> Result<Duration, OrchestrateError> {
    let seconds = match std::env::var(BUDGET_ENV) {
        Ok(raw) => raw.parse::<f64>().map_err(|_| decline("invalid checker time budget"))?,
        Err(_) => 300.0,
    };
    Duration::try_from_secs_f64(seconds).map_err(|_| decline("invalid checker time budget"))
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Acceptance {
    format: String,
    accepted: bool,
}

fn accepted_output(bytes: &[u8]) -> bool {
    serde_json::from_slice::<Acceptance>(bytes).is_ok_and(|a|
        a.format == "owl-finite-cover-publication-v1" && a.accepted)
}

fn candidate(answer: &finite_cover::CoverAnswer) -> serde_json::Value {
    serde_json::json!({
        "format": "km-finite-cover-classification-v1",
        "consistent": answer.consistent,
        "rows": answer.supers.iter().map(|(iri, supers)|
            serde_json::json!({"iri": iri, "supers": supers})).collect::<Vec<_>>()
    })
}

fn verify(source: &str, answer: &finite_cover::CoverAnswer) -> Result<(), OrchestrateError> {
    let checker = checker_path()?;
    let limit = budget()?;
    let source_file = tmpfile::TempPath::new("-finite-cover-source.ofn");
    let candidate_file = tmpfile::TempPath::new("-finite-cover-candidate.json");
    // Both producers consume this exact in-memory source. No second read of
    // the user's path and no normalized clauses are substituted for it.
    std::fs::write(source_file.path(), source)?;
    let bytes = serde_json::to_vec(&candidate(answer))?;
    std::fs::write(candidate_file.path(), &bytes)?;
    let (output, timed_out) = crate::lean_checkers::CheckerCommand::new(&checker)
        .arg(source_file.path()).arg(candidate_file.path())
        .env("LEAN_NUM_THREADS", "1").env("LEAN_STACK_SIZE_KB", "65536")
        .env("MALLOC_ARENA_MAX", "2").time_limit(Some(limit)).output_timed()
        .map_err(|source| OrchestrateError::Spawn { bin: checker.display().to_string(), source })?;
    if timed_out {
        return Err(OrchestrateError::WorkerTimeout {
            bin: checker.display().to_string(),
            stderr: "finite-cover certification interrupted; no answer published".into(),
        });
    }
    if !output.status.success() || !accepted_output(&output.stdout) {
        let reason = super::reference_checker_failure_reason(&output.stdout, &output.stderr, &output.status);
        crate::lean_checkers::record("finite-cover-source", &checker,
            &candidate_file.path().display().to_string(),
            &crate::lean_checkers::Outcome::Rejected(reason.clone()), bytes.len() as u64);
        return Err(decline(format!("independent checker refused: {reason}")));
    }
    crate::lean_checkers::record("finite-cover-source", &checker,
        &candidate_file.path().display().to_string(), &crate::lean_checkers::Outcome::Accepted, bytes.len() as u64);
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
