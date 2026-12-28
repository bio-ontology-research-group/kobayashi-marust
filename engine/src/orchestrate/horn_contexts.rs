//! Source conditions and publication for [`crate::horn_contexts`].
//!
//! The worker decides satisfiability of classes under a TBox. Class assertions
//! are reduced to that: each individual `a` gets a fresh class `X_a` and each
//! `ClassAssertion(C a)` becomes `SubClassOf(X_a C)`. Without nominals, role
//! assertions, (in)equalities and the universal role the ontology has a model
//! iff every `X_a` is satisfiable: the disjoint union of models with an
//! instance of each `X_a` is a model of the TBox and names every individual.
//! Then the assertions entail no subsumption that the TBox does not, by the same
//! union with a counter-model. If some `X_a` is not satisfiable KM takes its
//! ordinary route.

use super::{engine_run, timing_mark, tmpfile::TempPath, ClassificationEvidence, Config, EngineOut, OrchestrateError};
use crate::frontend::sexpr::{tokens, Node, Parser};
use crate::horn_contexts::{is_internal, NOTHING};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};

/// Set after a failed attempt: the ordinary route classifies variants of the
/// source, and each would fail for the same reason.
static FAILED: AtomicBool = AtomicBool::new(false);
const FRESH: &str = "urn:km:horn-contexts:individual:";

/// The full answer, or `None` for the ordinary route. `KM_HORN_CONTEXTS=only`
/// (for tests) refuses instead of taking the ordinary route.
pub(super) fn attempt(cfg: &Config, ont: &Path) -> Result<Option<ClassificationEvidence>, OrchestrateError> {
    let set = |key: &str| std::env::var_os(key).is_some();
    let only = match std::env::var("KM_HORN_CONTEXTS").ok().as_deref() {
        Some("1") => false,
        Some("only") => true,
        _ => return Ok(None),
    };
    if FAILED.load(Ordering::Relaxed) {
        if only {
            return Err(OrchestrateError::OutOfFragment("horn contexts: failed before".into()));
        }
        return Ok(None);
    }
    let other_mode = super::reference_force_enabled()
        || crate::tableau::ht_lean_certification_requested()
        || crate::lean_checkers::active()
        || ["KM_EXPORT_MODEL_ACTIVE", "KM_CBALG_FRONT", "KM_GROUND_RULE_SOURCE", "KM_DATA_ABOX_PROJECT", "KM_POSITIVE_ABOX_QUOTIENT_ACTIVE"]
            .into_iter()
            .any(set);
    if other_mode && !only {
        return Ok(None);
    }
    match classify(cfg, ont) {
        Ok(evidence) => {
            timing_mark("horn contexts: complete answer");
            Ok(Some(evidence))
        }
        Err(reason) => {
            FAILED.store(true, Ordering::Relaxed);
            timing_mark(&format!("horn contexts: not used ({reason})"));
            if only {
                return Err(OrchestrateError::OutOfFragment(format!("horn contexts: {reason}")));
            }
            Ok(None)
        }
    }
}

fn classify(cfg: &Config, ont: &Path) -> Result<ClassificationEvidence, String> {
    let text = |e: &dyn std::fmt::Display| e.to_string();
    let source = std::fs::read_to_string(ont).map_err(|e| text(&e))?;
    let (rewritten, fresh) = individuals_to_classes(&source)?;
    drop(source);
    // The classes to answer for are the declared ones, so none may be undeclared.
    crate::frontend::conformance::check_declarations(&rewritten)?;
    let file = TempPath::new("-horn-contexts.ofn");
    std::fs::write(file.path(), rewritten).map_err(|e| text(&e))?;
    let _trusted = super::TrustedRewrite::register(file.path());
    let _fresh = crate::frontend::synthetic::enter_fresh_classes(&fresh);

    // The clauses the proofs are about: absorption, role automata, chain clauses kept.
    let (clauses, meta_file) = (TempPath::new("-horn-contexts.json"), TempPath::new("-horn-contexts.meta.json"));
    let mut command = worker(cfg.ofn_cmd(), clauses.path())?;
    command.arg(file.path()).arg("--meta").arg(meta_file.path());
    command.env(super::TRUSTED_REWRITE_ENV, file.path()).env("KM_ABSORB", "1").env("KM_KEEP_CHAIN_AXIOMS", "1");
    crate::frontend::synthetic::attach_to_command(&mut command);
    run(command)?;
    let meta = std::fs::read(meta_file.path()).map_err(|e| text(&e))?;
    let meta: super::frontend_run::Meta = serde_json::from_slice(&meta).map_err(|e| text(&e))?;
    let exact = meta.dropped_source_axioms.is_empty()
        && meta.route_approximations.is_empty()
        && meta.uncarried_data_assertions == 0
        && !meta.one_sorted_data_successors
        && meta.ieee_thresholds_intervals == 0
        && meta.data_roles.is_empty()
        && meta.asserted_classes.is_empty()
        && meta.nominal_abox.is_empty()
        && !meta.abox_inconsistent;
    if !exact {
        return Err("the clauses do not carry the whole source".into());
    }
    // Not `meta.named`: it lists the properties too, and a property is no class to answer for.
    if let Some(name) = meta.declared.iter().find(|n| is_internal(n)) {
        return Err(format!("class name {name} looks like an internal one"));
    }

    let (classes, rows) = (TempPath::new("-horn-contexts.classes.json"), TempPath::new("-horn-contexts.rows.json"));
    let names: BTreeSet<&String> = meta.declared.iter().collect();
    std::fs::write(classes.path(), serde_json::to_vec(&names).map_err(|e| text(&e))?).map_err(|e| text(&e))?;
    let number = |key: &str, default: u64| std::env::var(key).ok().and_then(|v| v.parse().ok()).unwrap_or(default);
    let usable = engine_run::usable_memory_bytes().map_or(64 << 30, |b| b / 10 * 8);
    let bytes = number("KM_HORN_CONTEXTS_GB", usable >> 30) << 30;
    let mut command = worker(cfg.horn_contexts_cmd(), rows.path())?;
    command.arg(clauses.path()).arg(classes.path());
    command.args([number("KM_HORN_CONTEXTS_S", 1500).to_string(), bytes.to_string()]);
    if std::env::var_os("KM_TIMING").is_some() {
        command.env("KM_TIMING", "1");
    }
    run(command)?;
    let rows = std::fs::read(rows.path()).map_err(|e| text(&e))?;
    let subsumptions: BTreeMap<String, Vec<String>> = serde_json::from_slice(&rows).map_err(|e| text(&e))?;

    if let Some(name) = names.iter().find(|n| !subsumptions.contains_key(**n)) {
        return Err(format!("no row for {name}"));
    }
    if let Some(name) = subsumptions.keys().find(|n| !names.contains(n)) {
        return Err(format!("a row for {name}, which is not a class"));
    }
    let iri = |n: &String| meta.iri_map.get(n).unwrap_or(n).clone();
    let individuals = subsumptions.iter().filter(|(n, _)| fresh.contains(&iri(n)));
    let (count, bad) =
        individuals.fold((0, 0), |(c, b), (_, s)| (c + 1, b + s.iter().any(|x| x == NOTHING) as usize));
    if count != fresh.len() || bad > 0 {
        return Err(format!("{bad} of {count} individuals without a model ({} expected)", fresh.len()));
    }
    let out = EngineOut { subsumptions, ..EngineOut::default() };
    let mut evidence =
        super::map_engine_out_to_evidence(out, &meta, false, true, false).map_err(|e| text(&e))?;
    super::strip_fresh_classes(&mut evidence.classification, |n| fresh.contains(n));
    Ok(evidence)
}

/// A worker with none of the caller's `KM_*` settings.
fn worker((program, args): (std::path::PathBuf, Vec<String>), out: &Path) -> Result<Command, String> {
    let mut command = Command::new(program);
    for (key, _) in std::env::vars_os() {
        if key.to_str().is_some_and(|k| k.starts_with("KM_")) {
            command.env_remove(key);
        }
    }
    let out = std::fs::File::create(out).map_err(|e| e.to_string())?;
    command.args(args).stdin(Stdio::null()).stdout(out);
    Ok(command)
}
fn run(mut command: Command) -> Result<(), String> {
    let err = TempPath::new("-horn-contexts.err");
    let timing = std::env::var_os("KM_TIMING").is_some();
    command.stderr(std::fs::File::create(err.path()).map_err(|e| e.to_string())?);
    let status = engine_run::status_cancellable(&mut command).ok_or("worker not run")?;
    let said = std::fs::read_to_string(err.path()).unwrap_or_default();
    if timing {
        eprint!("{said}");
    }
    if status.success() {
        return Ok(());
    }
    Err(format!("{status}: {}", said.lines().last().unwrap_or("")))
}

/// Replaces the class assertions as described above; returns the fresh classes.
/// `Err` if the source has an axiom or a construct the reduction does not cover.
fn individuals_to_classes(text: &str) -> Result<(String, BTreeSet<String>), String> {
    let text = crate::frontend::builtin_aliases::canonicalize(text)?;
    let text: &str = &text;
    for t in tokens(text) {
        let t = t.trim_start_matches('<').trim_end_matches('>');
        let outside = t.starts_with(FRESH)
            || ["topObjectProperty", "bottomObjectProperty"].iter().any(|p| t.ends_with(p))
            || matches!(t, "ObjectOneOf" | "ObjectHasValue" | "HasKey" | "DLSafeRule")
            || (t.starts_with("Data") && t.bytes().all(|b| b.is_ascii_alphabetic()) && !matches!(t, "DataProperty" | "Datatype"));
        if outside {
            return Err(format!("the source uses {t}"));
        }
    }
    let mut p = Parser::new(text);
    let at = |t: Option<&str>| t.map_or(text.len(), |t| t.as_ptr() as usize - text.as_ptr() as usize);
    while p.peek() == Some("Prefix") {
        p.skip_node()?;
    }
    if (p.next_tok(), p.next_tok()) != (Some("Ontology"), Some("(")) {
        return Err("not a functional-syntax ontology".into());
    }
    let (mut out, mut classes) = (String::with_capacity(text.len()), BTreeMap::new());
    let mut copied = 0;
    while let Some(head) = p.peek().filter(|t| *t != ")") {
        let start = at(Some(head));
        if head != "ClassAssertion" {
            p.skip_node()?;
            let known = head.starts_with('<') || head.contains(':') || matches!(
                head,
                "Import" | "Annotation" | "Declaration" | "AnnotationAssertion" | "SubAnnotationPropertyOf"
                    | "AnnotationPropertyDomain" | "AnnotationPropertyRange" | "SubClassOf" | "EquivalentClasses"
                    | "DisjointClasses" | "DisjointUnion" | "SubObjectPropertyOf" | "EquivalentObjectProperties"
                    | "DisjointObjectProperties" | "InverseObjectProperties" | "ObjectPropertyDomain"
                    | "ObjectPropertyRange" | "FunctionalObjectProperty" | "InverseFunctionalObjectProperty"
                    | "ReflexiveObjectProperty" | "IrreflexiveObjectProperty" | "SymmetricObjectProperty"
                    | "AsymmetricObjectProperty" | "TransitiveObjectProperty"
            );
            if !known {
                return Err(format!("the source has a {head} axiom"));
            }
            continue;
        }
        let Node::List(_, args) = p.parse()? else { return Err("malformed ClassAssertion".into()) };
        let args: Vec<&Node> = args.iter().filter(|a| a.head() != Some("Annotation")).collect();
        let [class, Node::Atom(individual)] = args[..] else { return Err("malformed ClassAssertion".into()) };
        let next = classes.len();
        let fresh = classes.entry(individual.to_string()).or_insert_with(|| format!("{FRESH}{next}"));
        out.push_str(&text[copied..start]);
        write!(out, "SubClassOf(<{fresh}> ").unwrap();
        print(class, &mut out);
        out.push_str(")\n");
        copied = at(p.peek());
    }
    let end = at(p.peek());
    if p.next_tok() != Some(")") || p.peek().is_some() {
        return Err("text after the ontology".into());
    }
    out.push_str(&text[copied..end]);
    let classes: BTreeSet<String> = classes.into_values().collect();
    for c in &classes {
        write!(out, "\nDeclaration(Class(<{c}>))").unwrap();
    }
    out.push_str("\n)\n");
    Ok((out, classes))
}
fn print(node: &Node, out: &mut String) {
    match node {
        Node::Atom(a) => out.push_str(a),
        Node::List(head, args) => {
            out.push_str(head);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                print(a, out);
            }
            out.push(')');
        }
    }
}

#[cfg(test)]
mod tests {
    use super::individuals_to_classes;

    #[test]
    fn class_assertions_become_axioms_of_fresh_classes() {
        let text = "Prefix(:=<urn:t:>)\nOntology(<urn:t> Declaration(Class(:A)) # a ) comment\n\
            ClassAssertion(Annotation(:n \"x\") ObjectSomeValuesFrom(:r :A) :a) SubClassOf(:A :B)\n\
            ClassAssertion(:A :b) ClassAssertion(:B :a) ) # end )";
        let (out, fresh) = individuals_to_classes(text).unwrap();
        assert_eq!(fresh.len(), 2);
        let mut p = crate::frontend::sexpr::Parser::new(&out);
        p.skip_node().unwrap();
        let ontology = format!("{:?}", p.parse().unwrap());
        assert!(p.peek().is_none());
        assert_eq!(ontology.matches("\"SubClassOf\"").count(), 4);
        assert!(!ontology.contains("ClassAssertion"));
        assert!(out.contains("SubClassOf(<urn:km:horn-contexts:individual:0> ObjectSomeValuesFrom(:r :A))"));
        assert!(out.contains("SubClassOf(<urn:km:horn-contexts:individual:0> :B)"));
        assert!(out.contains("SubClassOf(<urn:km:horn-contexts:individual:1> :A)"));
    }

    #[test]
    fn sources_outside_the_reduction_are_refused() {
        for axiom in [
            "ObjectPropertyAssertion(:r :a :b)",
            "SameIndividual(:a :b)",
            "SubClassOf(:A ObjectOneOf(:a))",
            "SubClassOf(:A ObjectHasValue(:r :a))",
            "SubClassOf(:A DataSomeValuesFrom(:d :t))",
            "SubClassOf(ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#topObjectProperty> :A) :B)",
            "HasKey(:A (:r) ())",
        ] {
            let text = format!("Prefix(:=<urn:t:>)\nOntology(<urn:t> {axiom})");
            assert!(individuals_to_classes(&text).is_err(), "{axiom}");
        }
    }
}
