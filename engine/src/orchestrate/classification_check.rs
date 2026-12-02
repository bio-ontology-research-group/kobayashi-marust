//! Mandatory original-source checking for ordinary classification candidates.
//! The producer may rewrite its private copy; Lean checks the result against
//! the preserved original and fixes every published class and answer bit.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use super::{publication_check::{self, Policy}, tmpfile, ClassificationEvidence, OrchestrateError};

pub(super) const ENABLE_ENV: &str = "KM_CLASSIFICATION_CHECK";
const POLICY: Policy = Policy {
    enable_env: ENABLE_ENV,
    checker_env: "KM_CLASSIFICATION_CHECKER",
    budget_env: "KM_CLASSIFICATION_CHECK_BUDGET_S",
    binary: "km-owl-general-publication",
    acceptance_format: "owl-general-publication-v1",
    record: "general-classification-source",
};

pub(crate) fn enabled() -> bool {
    std::env::var(ENABLE_ENV).as_deref() == Ok("1")
}

pub(crate) struct Snapshot {
    original: String,
    producer: tmpfile::TempPath,
    names: BTreeSet<String>,
}

fn source_names(canonical: &str) -> Result<BTreeSet<String>, OrchestrateError> {
    let mut profile = crate::frontend::profile::SourceProfileBuilder::new();
    crate::frontend::parse::for_each_ontology_child(canonical, |node| {
        profile.observe(&node);
        Ok(())
    }).map_err(|e| POLICY.decline(e.0))?;
    Ok(profile.class_names().into_iter().filter_map(|raw| {
        match raw {
            "owl:Thing" | "owl:Nothing" |
            "<http://www.w3.org/2002/07/owl#Thing>" |
            "<http://www.w3.org/2002/07/owl#Nothing>" => None,
            _ => Some(raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')).unwrap_or(raw).to_owned()),
        }
    }).collect())
}

impl Snapshot {
    pub fn prepare(ontology: &Path) -> Result<Self, OrchestrateError> {
        // Check the functional-syntax form of any accepted input syntax.
        let prepared = super::input::prepare_for_reasoning(ontology)?;
        Self::from_source(std::fs::read_to_string(prepared.path())?)
    }

    pub fn from_source(original: String) -> Result<Self, OrchestrateError> {
        if super::finite_cover_check::enabled() {
            return Err(POLICY.decline("cannot combine the two independent classification-check modes"));
        }
        if crate::frontend::lenient::enabled() {
            return Err(POLICY.decline("lenient source rewriting is not supported"));
        }
        if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
            return Err(POLICY.decline("this classification checker does not export models"));
        }
        if crate::frontend::conformance::has_imports(&original).map_err(OrchestrateError::from_conformance)? {
            return Err(POLICY.decline("unresolved imports"));
        }
        crate::frontend::conformance::check_source(&original).map_err(OrchestrateError::from_conformance)?;
        let canonical = crate::frontend::builtin_aliases::canonicalize_full(&original)
            .map_err(OrchestrateError::from_conformance)?;
        let names = source_names(&canonical)?;
        let producer = tmpfile::TempPath::new("-checked-classification-producer.ofn");
        std::fs::write(producer.path(), canonical.as_bytes())?;
        Ok(Self { original, producer, names })
    }

    pub fn producer_path(&self) -> &Path { self.producer.path() }

    pub fn verify(&self, evidence: &mut ClassificationEvidence) -> Result<(), OrchestrateError> {
        if evidence.grouped_subsumptions.is_some() {
            return Err(POLICY.decline("candidate is approximate, incomplete, or not an expanded classification"));
        }
        evidence.classification = self.checked(&evidence.classification)?;
        evidence.consistency_certified = true;
        Ok(())
    }

    fn checked(&self, c: &super::Classification) -> Result<super::Classification, OrchestrateError> {
        if c.approximate.is_some() || c.dropped != 0 {
            return Err(POLICY.decline("candidate is approximate or incomplete"));
        }
        let rows = candidate_rows(&self.names, c)?;
        POLICY.verify(&self.original, &publication_check::candidate(c.consistent, &rows))?;
        // Publish the exact checked row representation. Never re-expand names
        // or reread the user path after acceptance, including inconsistency.
        let mut c = c.clone();
        c.subsumptions.clear();
        c.unsatisfiable.clear();
        for (a, supers) in rows {
            match supers {
                None => c.unsatisfiable.push(a),
                Some(supers) => c.subsumptions.extend(supers.into_iter().map(|b| [a.clone(), b])),
            }
        }
        eprintln!("{ENABLE_ENV} accepted original-source classification ({} classes)", self.names.len());
        Ok(c)
    }
}

/// Retained clients keep their own rows and render caches. Require those exact
/// answer sets to equal the checked canonical publication, including the full
/// unsatisfiable signature on an inconsistent source. No cache is certified by
/// checking just a recomputed module or just the nonempty delta rows.
pub(crate) fn verify_exact_classification(original: &str, candidate: &super::Classification)
    -> Result<(), OrchestrateError> {
    let source = Snapshot::from_source(original.to_owned())?;
    let checked = source.checked(candidate)?;
    let normalize = |mut c: super::Classification| {
        c.subsumptions.sort(); c.subsumptions.dedup();
        c.unsatisfiable.sort(); c.unsatisfiable.dedup();
        c
    };
    if normalize(checked) != normalize(candidate.clone()) {
        return Err(POLICY.decline("retained publication differs from the complete checked rows"));
    }
    Ok(())
}

fn candidate_rows(names: &BTreeSet<String>, c: &super::Classification)
    -> Result<BTreeMap<String, Option<Vec<String>>>, OrchestrateError> {
    if c.unsatisfiable.iter().any(|a| !names.contains(a)) ||
        c.subsumptions.iter().any(|[a,b]| !names.contains(a) || !names.contains(b)) {
        return Err(POLICY.decline("candidate contains a foreign class name"));
    }
    let unsat: BTreeSet<&String> = c.unsatisfiable.iter().collect();
    let mut rows: BTreeMap<String, Option<Vec<String>>> = names.iter().map(|a|
        (a.clone(), if !c.consistent || unsat.contains(a) { None } else { Some(Vec::new()) })).collect();
    for [a,b] in &c.subsumptions {
        if a != b {
            if let Some(Some(supers)) = rows.get_mut(a) { supers.push(b.clone()); }
        }
    }
    for supers in rows.values_mut().flatten() { supers.sort(); supers.dedup(); }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signature_keeps_literal_builtin_looking_iris_and_declarations() {
        let _test_env = crate::test_env::read();
        let text = "Prefix(:=<urn:checked:>) Ontology(Declaration(Class(:A)) Declaration(Class(<owl:Nothing>)) SubClassOf(owl:Thing :B))";
        let canonical = crate::frontend::builtin_aliases::canonicalize_full(text).unwrap();
        assert_eq!(source_names(&canonical).unwrap(), BTreeSet::from([
            "urn:checked:A".into(), "urn:checked:B".into(), "owl:Nothing".into()]));
    }
    #[test]
    fn rows_include_absent_edges_and_reject_foreign_names() {
        let _test_env = crate::test_env::read();
        let names = BTreeSet::from(["A".into(),"B".into(),"U".into()]);
        let mut c = super::super::Classification { consistent:true, subsumptions:vec![["A".into(),"B".into()]],
            unsatisfiable:vec!["U".into()], dropped:0, approximate:None };
        let rows = candidate_rows(&names,&c).unwrap();
        assert_eq!(rows["A"],Some(vec!["B".into()]));
        assert_eq!(rows["B"],Some(vec![]));
        assert_eq!(rows["U"],None);
        c.subsumptions.push(["A".into(),"foreign".into()]);
        assert!(candidate_rows(&names,&c).is_err());
    }
    #[test]
    fn acceptance_is_bound_to_general_checker_protocol() {
        let _test_env = crate::test_env::read();
        assert!(POLICY.accepted_output(br#"{"format":"owl-general-publication-v1","accepted":true}"#));
        for bad in [br#"{"format":"owl-finite-cover-publication-v1","accepted":true}"#.as_slice(),
            br#"{"format":"owl-general-publication-v1","accepted":false}"#,
            br#"{"format":"owl-general-publication-v1","accepted":true,"extra":1}"#] {
            assert!(!POLICY.accepted_output(bad));
        }
    }
}
