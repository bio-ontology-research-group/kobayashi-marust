//! Final original-source publication boundary for explicit typed Boolean queries.
//! This verifies a candidate; it neither generates answers nor certifies an
//! implicit universe of missing rows. Source and query bytes are never rewritten.
use super::{publication_check::Policy, OrchestrateError};

const FORMAT: &str = "owl-typed-query-publication-v1";
const POLICY: Policy = Policy {
    enable_env: "km check-query",
    checker_env: "KM_QUERY_CHECKER",
    budget_env: "KM_QUERY_CHECK_BUDGET_S",
    binary: "km-owl-general-query-publication",
    acceptance_format: FORMAT,
    record: "general-typed-query-source",
};

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Acceptance {
    format: String,
    accepted: bool,
    source: String,
    query: String,
    answer: bool,
}

/// Constructed only after successful exact-binding checker acceptance.
#[derive(Debug, serde::Serialize)]
pub struct CheckedQuery {
    format: &'static str,
    accepted: bool,
    source: String,
    query: String,
    answer: bool,
}

impl CheckedQuery {
    pub fn source(&self) -> &str { &self.source }
    pub fn query(&self) -> &str { &self.query }
    pub fn answer(&self) -> bool { self.answer }
}

fn accepted_output(bytes: &[u8], source: &str, query: &str, answer: bool) -> bool {
    serde_json::from_slice::<Acceptance>(bytes).is_ok_and(|accepted|
        accepted.format == FORMAT && accepted.accepted && accepted.source == source
            && accepted.query == query && accepted.answer == answer)
}

/// Independently check an explicit candidate against the exact original source
/// and one-axiom query documents. Every call checks, regardless of classification
/// mode. Named/anonymous individuals and builtin spellings remain with the Lean
/// source parser; no Rust prefix expansion, query grounding or fresh names occur.
///
/// Admission is the existing six-family Lean query boundary. Refusal, malformed
/// output, missing checker and timeout return errors, never a guessed Boolean.
pub fn verify(source: &str, query: &str, answer: bool) -> Result<CheckedQuery, OrchestrateError> {
    for document in [source, query] {
        if crate::frontend::conformance::has_imports(document)
            .map_err(|e| POLICY.decline(format!("invalid source/query document: {e}")))? {
            return Err(POLICY.decline("unresolved imports"));
        }
    }
    let candidate = serde_json::json!({"format":"km-typed-query-answer-v1",
        "source":source, "query":query, "answer":answer});
    POLICY.verify_bound(source, Some(query), &candidate,
        |bytes| accepted_output(bytes, source, query, answer))?;
    Ok(CheckedQuery { format: FORMAT, accepted: true, source: source.to_owned(),
        query: query.to_owned(), answer })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn acceptance_binds_source_query_and_both_boolean_values() {
        for answer in [false, true] {
            let value = serde_json::json!({"format":FORMAT,"accepted":true,
                "source":"source\n", "query":"query\n", "answer":answer});
            let bytes = serde_json::to_vec(&value).unwrap();
            assert!(accepted_output(&bytes, "source\n", "query\n", answer));
            assert!(!accepted_output(&bytes, "source", "query\n", answer));
            assert!(!accepted_output(&bytes, "source\n", "query", answer));
            assert!(!accepted_output(&bytes, "source\n", "query\n", !answer));
        }
    }

    #[test]
    fn acceptance_rejects_extra_duplicate_missing_and_malformed_fields() {
        let base = serde_json::json!({"format":FORMAT,"accepted":true,
            "source":"s", "query":"q", "answer":false});
        let mut extra = base.clone(); extra["extra"] = true.into();
        let mut missing = base.clone(); missing.as_object_mut().unwrap().remove("query");
        let duplicate = format!("{{\"answer\":true,{}", &base.to_string()[1..]);
        for wire in [extra.to_string(), missing.to_string(), duplicate, "not-json".into(),
                     base.to_string()+"{}"] {
            assert!(!accepted_output(wire.as_bytes(), "s", "q", false), "{wire}");
        }
    }
}
