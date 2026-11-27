//! Shared fail-closed protocol for original-source classification checkers.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;
use super::{tmpfile, OrchestrateError};

pub(super) struct Policy {
    pub enable_env: &'static str,
    pub checker_env: &'static str,
    pub budget_env: &'static str,
    pub binary: &'static str,
    pub acceptance_format: &'static str,
    pub record: &'static str,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Acceptance { format: String, accepted: bool }

impl Policy {
    pub fn decline(&self, reason: impl Into<String>) -> OrchestrateError {
        OrchestrateError::OutOfFragment(format!("{}: {}; no answer published", self.enable_env, reason.into()))
    }

    fn checker_path(&self) -> Result<PathBuf, OrchestrateError> {
        let path = if let Some(path) = std::env::var_os(self.checker_env).filter(|p| !p.is_empty()) {
            PathBuf::from(path)
        } else if let Some(dir) = std::env::var_os(crate::lean_checkers::DIR_ENV).filter(|p| !p.is_empty()) {
            PathBuf::from(dir).join(self.binary)
        } else {
            let relative = PathBuf::from("lean/.lake/build/bin").join(self.binary);
            if relative.is_file() { relative } else {
                Path::new(env!("CARGO_MANIFEST_DIR")).parent()
                    .expect("engine manifest has repository parent").join(relative)
            }
        };
        path.is_file().then_some(path).ok_or_else(|| self.decline("independent Lean checker is missing"))
    }

    fn budget(&self) -> Result<Duration, OrchestrateError> {
        let seconds = match std::env::var(self.budget_env) {
            Ok(raw) => raw.parse::<f64>().map_err(|_| self.decline("invalid checker time budget"))?,
            Err(_) => 300.0,
        };
        Duration::try_from_secs_f64(seconds).map_err(|_| self.decline("invalid checker time budget"))
    }

    pub fn accepted_output(&self, bytes: &[u8]) -> bool {
        serde_json::from_slice::<Acceptance>(bytes).is_ok_and(|a|
            a.format == self.acceptance_format && a.accepted)
    }

    pub fn verify(&self, source: &str, candidate: &serde_json::Value) -> Result<(), OrchestrateError> {
        let checker = self.checker_path()?;
        let limit = self.budget()?;
        let source_file = tmpfile::TempPath::new("-publication-source.ofn");
        let candidate_file = tmpfile::TempPath::new("-publication-candidate.json");
        std::fs::write(source_file.path(), source)?;
        let bytes = serde_json::to_vec(candidate)?;
        std::fs::write(candidate_file.path(), &bytes)?;
        let (output, timed_out) = crate::lean_checkers::CheckerCommand::new(&checker)
            .arg(source_file.path()).arg(candidate_file.path())
            .env("LEAN_NUM_THREADS", "1").env("LEAN_STACK_SIZE_KB", "65536")
            .env("MALLOC_ARENA_MAX", "2").time_limit(Some(limit)).output_timed()
            .map_err(|source| OrchestrateError::Spawn { bin: checker.display().to_string(), source })?;
        if timed_out {
            return Err(OrchestrateError::WorkerTimeout { bin: checker.display().to_string(),
                stderr: "source certification interrupted; no answer published".into() });
        }
        if !output.status.success() || !self.accepted_output(&output.stdout) {
            let reason = super::reference_checker_failure_reason(&output.stdout, &output.stderr, &output.status);
            crate::lean_checkers::record(self.record, &checker,
                &candidate_file.path().display().to_string(),
                &crate::lean_checkers::Outcome::Rejected(reason.clone()), bytes.len() as u64);
            return Err(self.decline(format!("independent checker refused: {reason}")));
        }
        crate::lean_checkers::record(self.record, &checker,
            &candidate_file.path().display().to_string(), &crate::lean_checkers::Outcome::Accepted, bytes.len() as u64);
        Ok(())
    }
}

pub(super) fn candidate(consistent: bool, rows: &BTreeMap<String, Option<Vec<String>>>) -> serde_json::Value {
    serde_json::json!({"format":"km-finite-cover-classification-v1", "consistent":consistent,
        "rows":rows.iter().map(|(iri,supers)| serde_json::json!({"iri":iri,"supers":supers})).collect::<Vec<_>>()})
}
