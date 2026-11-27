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

    /// Run an explicit decision request with no supplied Boolean candidate.
    /// The decoder must bind the exact source/query and validate the whole wire
    /// object before any computed result can escape this supervised process.
    pub(super) fn decide_bound<T>(
        &self,
        source: &str,
        query: &str,
        decoded: impl FnOnce(&[u8]) -> Option<T>,
    ) -> Result<T, OrchestrateError> {
        let checker = self.checker_path()?;
        let limit = self.budget()?;
        let source_file = tmpfile::TempPath::new("-decision-source.ofn");
        let query_file = tmpfile::TempPath::new("-decision-query.ofn");
        std::fs::write(source_file.path(), source)?;
        std::fs::write(query_file.path(), query)?;
        let mut command = crate::lean_checkers::CheckerCommand::new(&checker);
        let (output, timed_out) = command.arg("--decide")
            .arg(source_file.path()).arg(query_file.path())
            .env("LEAN_NUM_THREADS", "1").env("LEAN_STACK_SIZE_KB", "65536")
            .env("MALLOC_ARENA_MAX", "2").time_limit(Some(limit)).output_timed()
            .map_err(|source| OrchestrateError::Spawn { bin: checker.display().to_string(), source })?;
        if timed_out {
            return Err(OrchestrateError::WorkerTimeout { bin: checker.display().to_string(),
                stderr: "source query decision interrupted; no answer published".into() });
        }
        let value = if output.status.success() { decoded(&output.stdout) } else { None };
        let size = (source.len() as u64).saturating_add(query.len() as u64);
        match value {
            Some(value) => {
                crate::lean_checkers::record(self.record, &checker,
                    &query_file.path().display().to_string(), &crate::lean_checkers::Outcome::Accepted, size);
                Ok(value)
            }
            None => {
                let reason = super::reference_checker_failure_reason(&output.stdout, &output.stderr, &output.status);
                crate::lean_checkers::record(self.record, &checker,
                    &query_file.path().display().to_string(),
                    &crate::lean_checkers::Outcome::Rejected(reason.clone()), size);
                Err(self.decline(format!("independent decision checker refused: {reason}")))
            }
        }
    }

    pub fn accepted_output(&self, bytes: &[u8]) -> bool {
        serde_json::from_slice::<Acceptance>(bytes).is_ok_and(|a|
            a.format == self.acceptance_format && a.accepted)
    }

    pub fn verify(&self, source: &str, candidate: &serde_json::Value) -> Result<(), OrchestrateError> {
        self.verify_bound(source, None, candidate, |bytes| self.accepted_output(bytes))
    }

    /// Share process supervision while letting a query protocol require exact
    /// source, query and answer fields in addition to checker acceptance.
    pub(super) fn verify_bound(
        &self,
        source: &str,
        query: Option<&str>,
        candidate: &serde_json::Value,
        accepted: impl FnOnce(&[u8]) -> bool,
    ) -> Result<(), OrchestrateError> {
        let checker = self.checker_path()?;
        let limit = self.budget()?;
        let source_file = tmpfile::TempPath::new("-publication-source.ofn");
        let candidate_file = tmpfile::TempPath::new("-publication-candidate.json");
        std::fs::write(source_file.path(), source)?;
        let bytes = serde_json::to_vec(candidate)?;
        std::fs::write(candidate_file.path(), &bytes)?;
        let query_file = query.map(|_| tmpfile::TempPath::new("-publication-query.ofn"));
        let mut command = crate::lean_checkers::CheckerCommand::new(&checker);
        command.arg(source_file.path());
        if let (Some(query), Some(path)) = (query, query_file.as_ref()) {
            std::fs::write(path.path(), query)?;
            command.arg(path.path());
        }
        let (output, timed_out) = command.arg(candidate_file.path())
            .env("LEAN_NUM_THREADS", "1").env("LEAN_STACK_SIZE_KB", "65536")
            .env("MALLOC_ARENA_MAX", "2").time_limit(Some(limit)).output_timed()
            .map_err(|source| OrchestrateError::Spawn { bin: checker.display().to_string(), source })?;
        if timed_out {
            return Err(OrchestrateError::WorkerTimeout { bin: checker.display().to_string(),
                stderr: "source certification interrupted; no answer published".into() });
        }
        if !output.status.success() || !accepted(&output.stdout) {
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
