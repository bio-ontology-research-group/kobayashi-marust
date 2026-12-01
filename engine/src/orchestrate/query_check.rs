//! Final original-source publication boundary for explicit typed Boolean queries.
//! Candidate verification and an explicit independent decision mode share exact
//! source/query bindings. Neither certifies an implicit universe of missing rows.
//! Source and query bytes are never rewritten.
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

const DECISION_POLICY: Policy = Policy {
    enable_env: "km decide-query",
    record: "general-typed-query-decision-source",
    ..POLICY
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

fn decided_output(bytes: &[u8], source: &str, query: &str) -> Option<bool> {
    let accepted = serde_json::from_slice::<Acceptance>(bytes).ok()?;
    (accepted.format == FORMAT && accepted.accepted && accepted.source == source
        && accepted.query == query).then_some(accepted.answer)
}

fn accepted_output(bytes: &[u8], source: &str, query: &str, answer: bool) -> bool {
    decided_output(bytes, source, query) == Some(answer)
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

/// Ask the independent source/query procedure for its actual Boolean once.
/// A result is returned only after exact binding and complete protocol validation;
/// missing checker, refusal, nonzero exit, malformed output and timeout are errors.
/// This does not change the supplied-candidate contract of `verify`.
pub fn decide(source: &str, query: &str) -> Result<CheckedQuery, OrchestrateError> {
    for document in [source, query] {
        if crate::frontend::conformance::has_imports(document)
            .map_err(|e| DECISION_POLICY.decline(format!("invalid source/query document: {e}")))? {
            return Err(DECISION_POLICY.decline("unresolved imports"));
        }
    }
    let answer = DECISION_POLICY.decide_bound(source, query,
        |bytes| decided_output(bytes, source, query))?;
    Ok(CheckedQuery { format: FORMAT, accepted: true, source: source.to_owned(),
        query: query.to_owned(), answer })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn acceptance_binds_source_query_and_both_boolean_values() {
        let _test_env = crate::test_env::read();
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
        let _test_env = crate::test_env::read();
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
    #[test]
    fn decision_accepts_both_actual_booleans_with_exact_bindings() {
        let _test_env = crate::test_env::read();
        for answer in [false, true] {
            let bytes = serde_json::to_vec(&serde_json::json!({"format":FORMAT,
                "accepted":true,"source":"s\n","query":"q\n","answer":answer})).unwrap();
            assert_eq!(decided_output(&bytes,"s\n","q\n"),Some(answer));
            assert_eq!(decided_output(&bytes,"s","q\n"),None);
            assert_eq!(decided_output(&bytes,"s\n","q"),None);
            assert!(!accepted_output(&bytes,"s\n","q\n",!answer));
        }
    }

    #[test]
    fn decision_rejects_invalid_acceptance_objects() {
        let _test_env = crate::test_env::read();
        let good = serde_json::json!({"format":FORMAT,"accepted":true,
            "source":"s","query":"q","answer":false});
        for field in ["format","accepted","source","query","answer"] {
            let mut missing=good.clone();missing.as_object_mut().unwrap().remove(field);
            assert_eq!(decided_output(missing.to_string().as_bytes(),"s","q"),None);
        }
        for (field,value) in [("format",serde_json::json!("wrong")),
            ("accepted",serde_json::json!(false)),("answer",serde_json::json!("false")),
            ("answer",serde_json::Value::Null),("extra",serde_json::json!(0))] {
            let mut bad=good.clone();bad[field]=value;
            assert_eq!(decided_output(bad.to_string().as_bytes(),"s","q"),None);
        }
        for bad in [format!("{{\"answer\":true,{}",&good.to_string()[1..]),
            format!("{{\"\\u0061nswer\":true,{}",&good.to_string()[1..]),
            good.to_string()+"{}","not-json".into()] {
            assert_eq!(decided_output(bad.as_bytes(),"s","q"),None);
        }
    }

}
