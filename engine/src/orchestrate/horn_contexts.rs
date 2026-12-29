//! Source conditions and publication for [`crate::horn_contexts`].
//!
//! The worker decides satisfiability of classes under a TBox. Class assertions
//! are reduced to that: each individual `a` gets a fresh class `X_a` and each
//! `ClassAssertion(C a)` becomes `SubClassOf(X_a C)`. Property assertions must
//! form trees (seen as undirected, with all assertions between two individuals
//! as one edge); from the root down each edge becomes `SubClassOf(X_a
//! ObjectSomeValuesFrom(P X_b))` with a fresh `P` below each asserted property,
//! or its inverse. Without nominals, (in)equalities and the universal role the
//! ontology has a model iff every `X_a` is satisfiable: an instance of the class
//! of a root has instances of the classes of its children, and so on down, which
//! name the individuals of that tree with all their assertions, and the disjoint
//! union of such models, one for each tree, is a model of the TBox. Conversely
//! `X_a` as the individual `a` and `P` as the edge it stands for is a model.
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
    // What a later hand-over would be about (`handoff_precheck`).
    let _ = FIRST_SOURCE.set(ont.to_path_buf());
    // The process that took over from the default route (`handoff`) tries the method first.
    let stage = super::handoff::stage();
    let only = match std::env::var("KM_HORN_CONTEXTS").ok().as_deref() {
        Some("only") => true,
        Some("1") => false,
        Some("0") => return Ok(None),
        _ if stage => false,
        _ => return Ok(None),
    };
    if FAILED.load(Ordering::Relaxed) {
        if only {
            return Err(OrchestrateError::OutOfFragment("horn contexts: failed before".into()));
        }
        return Ok(None);
    }
    if other_mode() && !only {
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
            if stage {
                eprintln!("km: that method gave no answer ({reason}); going on with the ordinary route");
            }
            Ok(None)
        }
    }
}

/// The source of the first classification of this process.
static FIRST_SOURCE: std::sync::OnceLock<std::path::PathBuf> = std::sync::OnceLock::new();

/// Modes of KM in which the method is not used.
fn other_mode() -> bool {
    super::reference_force_enabled()
        || crate::tableau::ht_lean_certification_requested()
        || crate::lean_checkers::active()
        || ["KM_EXPORT_MODEL_ACTIVE", "KM_CBALG_FRONT", "KM_GROUND_RULE_SOURCE", "KM_DATA_ABOX_PROJECT", "KM_POSITIVE_ABOX_QUOTIENT_ACTIVE"]
            .into_iter()
            .any(|key| std::env::var_os(key).is_some())
}

/// `Err` if [`attempt`] in a new process would refuse for a reason that the
/// source text of this process's first classification shows (the same tests
/// `classify` begins with). `Ok` promises nothing: the attempt can still fail.
pub(super) fn handoff_precheck() -> Result<(), String> {
    if other_mode() {
        return Err("another mode of KM is in force".into());
    }
    let Some(source) = FIRST_SOURCE.get().and_then(|path| std::fs::read_to_string(path).ok()) else {
        return Ok(());
    };
    let (rewritten, _, _) = individuals_to_classes(&source)?;
    crate::frontend::conformance::check_declarations(&rewritten)
}

fn classify(cfg: &Config, ont: &Path) -> Result<ClassificationEvidence, String> {
    let text = |e: &dyn std::fmt::Display| e.to_string();
    let source = std::fs::read_to_string(ont).map_err(|e| text(&e))?;
    let (rewritten, fresh, individuals) = individuals_to_classes(&source)?;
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
    // The worker checks every model against the source as it came (with its assertions).
    let about = TempPath::new("-horn-contexts.about.json");
    let said = serde_json::json!({ "iri": meta.iri_map, "individuals": individuals });
    std::fs::write(about.path(), serde_json::to_vec(&said).map_err(|e| text(&e))?).map_err(|e| text(&e))?;
    let mut command = worker(cfg.horn_contexts_cmd(), rows.path())?;
    command.arg(clauses.path()).arg(classes.path());
    // No time limit unless the caller sets one (docs/LARGE-ONTOLOGIES.md): the worker stops at its memory limit.
    command.args([number("KM_HORN_CONTEXTS_S", 0).to_string(), bytes.to_string()]);
    command.arg(ont).arg(about.path());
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
        // `KM_HC_*`: settings of this module, for tests and measurements.
        // `KM_SAMPLE_PROFILE`: the diagnostic profiler of builds that have it.
        if key.to_str().is_some_and(|k| k.starts_with("KM_") && !k.starts_with("KM_HC_") && k != "KM_SAMPLE_PROFILE") {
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

/// The individuals in the order of their numbers: (full IRI, number, (number of
/// the individual above in its tree of assertions, number of the property made for that edge)).
type Individuals = Vec<(String, usize, Option<(usize, usize)>)>;

/// Replaces the class assertions as described above; returns the fresh classes
/// and the individuals they stand for.
/// `Err` if the source has an axiom or a construct the reduction does not cover.
fn individuals_to_classes(text: &str) -> Result<(String, BTreeSet<String>, Individuals), String> {
    let text = crate::frontend::builtin_aliases::canonicalize(text)?;
    let text: &str = &text;
    let prefixes = crate::frontend::iri::parse_prefixes(text)?;
    if tokens(text).any(|t| t.trim_start_matches('<').starts_with(FRESH)) {
        return Err("the source uses the names of this module".into());
    }
    let mut p = Parser::new(text);
    let at = |t: Option<&str>| t.map_or(text.len(), |t| t.as_ptr() as usize - text.as_ptr() as usize);
    while p.peek() == Some("Prefix") {
        p.skip_node()?;
    }
    if (p.next_tok(), p.next_tok()) != (Some("Ontology"), Some("(")) {
        return Err("not a functional-syntax ontology".into());
    }
    let mut out = String::with_capacity(text.len());
    let mut classes: BTreeMap<&str, usize> = BTreeMap::new();
    // Between two individuals: the asserted properties, and whether each goes from the first to the second.
    let mut edges: BTreeMap<(usize, usize), BTreeSet<(&str, bool)>> = BTreeMap::new();
    let mut copied = 0;
    while let Some(head) = p.peek().filter(|t| *t != ")") {
        let start = at(Some(head));
        if matches!(head, "SubObjectPropertyOf" | "Declaration") {
            if says_nothing(&p.parse()?) {
                out.push_str(&text[copied..start]);
                copied = at(p.peek());
            }
            continue;
        }
        if head == "ObjectPropertyAssertion" {
            let node = p.parse()?;
            let args: Vec<&Node> = node_args(&node);
            let [role, Node::Atom(a), Node::Atom(b)] = args[..] else { return Err("malformed ObjectPropertyAssertion".into()) };
            let (role, a, b) = match role {
                Node::Atom(r) => (*r, *a, *b),
                Node::List("ObjectInverseOf", r) => match r[..] {
                    [Node::Atom(r)] => (r, *b, *a),
                    _ => return Err("malformed ObjectInverseOf".into()),
                },
                _ => return Err("malformed ObjectPropertyAssertion".into()),
            };
            let (a, b) = (number(a, &mut classes), number(b, &mut classes));
            edges.entry((a.min(b), a.max(b))).or_default().insert((role, a < b));
            out.push_str(&text[copied..start]);
            copied = at(p.peek());
            continue;
        }
        if head != "ClassAssertion" {
            p.skip_node()?;
            let known = head.starts_with('<') || head.contains(':') || matches!(
                head,
                "Import" | "Annotation" | "AnnotationAssertion" | "SubAnnotationPropertyOf"
                    | "AnnotationPropertyDomain" | "AnnotationPropertyRange" | "SubClassOf" | "EquivalentClasses"
                    | "DisjointClasses" | "DisjointUnion" | "EquivalentObjectProperties"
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
        let node = p.parse()?;
        let args: Vec<&Node> = node_args(&node);
        let [class, Node::Atom(individual)] = args[..] else { return Err("malformed ClassAssertion".into()) };
        let individual = number(individual, &mut classes);
        out.push_str(&text[copied..start]);
        write!(out, "SubClassOf(<{FRESH}{individual}> ").unwrap();
        print(class, &mut out);
        out.push_str(")\n");
        copied = at(p.peek());
    }
    let end = at(p.peek());
    if p.next_tok() != Some(")") || p.peek().is_some() {
        return Err("text after the ontology".into());
    }
    out.push_str(&text[copied..end]);
    out.push('\n');
    let above = assertion_trees(classes.len(), &edges, &mut out)?;
    let mut individuals: Individuals = classes
        .iter()
        .map(|(token, i)| (crate::frontend::iri::resolve_token_or_self(token, &prefixes).into_owned(), *i, above[*i]))
        .collect();
    individuals.sort_by_key(|i| i.1);
    let classes: BTreeSet<String> = classes.into_values().map(|i| format!("{FRESH}{i}")).collect();
    for c in &classes {
        write!(out, "\nDeclaration(Class(<{c}>))").unwrap();
    }
    out.push_str("\n)\n");
    covered(&out)?;
    Ok((out, classes, individuals))
}
/// The number of an individual.
fn number<'a>(name: &'a str, classes: &mut BTreeMap<&'a str, usize>) -> usize {
    let next = classes.len();
    *classes.entry(name).or_insert(next)
}
fn node_args<'n, 'a>(axiom: &'n Node<'a>) -> Vec<&'n Node<'a>> {
    match axiom {
        Node::List(_, args) => args.iter().filter(|a| a.head() != Some("Annotation")).collect(),
        Node::Atom(_) => Vec::new(),
    }
}
/// Writes the asserted edges as existentials from the root of each tree down.
/// Returns for each individual the one above it and the property made for the edge.
fn assertion_trees(
    individuals: usize,
    edges: &BTreeMap<(usize, usize), BTreeSet<(&str, bool)>>,
    out: &mut String,
) -> Result<Vec<Option<(usize, usize)>>, String> {
    let mut above = vec![None; individuals];
    let mut next: Vec<Vec<usize>> = vec![Vec::new(); individuals];
    for (a, b) in edges.keys() {
        next[*a].push(*b);
        next[*b].push(*a);
    }
    let mut seen = vec![false; individuals];
    let mut property = 0;
    for root in 0..individuals {
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        let mut stack = vec![(root, root)];
        while let Some((a, from)) = stack.pop() {
            for &b in next[a].iter().filter(|b| **b != from || from == a) {
                if std::mem::replace(&mut seen[b], true) {
                    return Err("the property assertions have a cycle".into());
                }
                write!(out, "SubClassOf(<{FRESH}{a}> ObjectSomeValuesFrom(<{FRESH}property:{property}> <{FRESH}{b}>))\n").unwrap();
                write!(out, "Declaration(ObjectProperty(<{FRESH}property:{property}>))\n").unwrap();
                for (role, up) in &edges[&(a.min(b), a.max(b))] {
                    let role = if *up == (a < b) { role.to_string() } else { format!("ObjectInverseOf({role})") };
                    write!(out, "SubObjectPropertyOf(<{FRESH}property:{property}> {role})\n").unwrap();
                }
                above[b] = Some((a, property));
                property += 1;
                stack.push((b, a));
            }
        }
    }
    Ok(above)
}
/// `Err` if `text` uses something that relates arbitrary elements or data.
fn covered(text: &str) -> Result<(), String> {
    for t in tokens(text) {
        let t = t.trim_start_matches('<').trim_end_matches('>');
        let outside = ["topObjectProperty", "bottomObjectProperty"].iter().any(|p| t.ends_with(p))
            || matches!(t, "ObjectOneOf" | "ObjectHasValue" | "HasKey" | "DLSafeRule")
            || (t.starts_with("Data") && t.bytes().all(|b| b.is_ascii_alphabetic()) && !matches!(t, "DataProperty" | "Datatype"));
        if outside {
            return Err(format!("the source uses {t}"));
        }
    }
    Ok(())
}
/// `SubObjectPropertyOf(.. owl:topObjectProperty)` and the declaration of that
/// property say nothing.
fn says_nothing(axiom: &Node) -> bool {
    let top = |n: Option<&Node>| {
        matches!(n, Some(Node::Atom("owl:topObjectProperty" | "<http://www.w3.org/2002/07/owl#topObjectProperty>")))
    };
    match axiom {
        Node::List("SubObjectPropertyOf", args) => top(args.last()),
        Node::List("Declaration", args) => {
            matches!(args.last(), Some(Node::List("ObjectProperty", p)) if top(p.first()))
        }
        _ => false,
    }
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
        let (out, fresh, individuals) = individuals_to_classes(text).unwrap();
        assert_eq!(fresh.len(), 2);
        assert_eq!(individuals, [("urn:t:a".to_string(), 0, None), ("urn:t:b".to_string(), 1, None)]);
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
    fn property_assertions_become_trees() {
        let text = "Prefix(:=<urn:t:>)\nOntology(<urn:t> SubObjectPropertyOf(:r owl:topObjectProperty)\n\
            ObjectPropertyAssertion(:r :a :b) ObjectPropertyAssertion(:s :b :a) ObjectPropertyAssertion(:r :a :b)\n\
            ObjectPropertyAssertion(ObjectInverseOf(:r) :b :c) ClassAssertion(:A :c))";
        let (out, fresh, individuals) = individuals_to_classes(text).unwrap();
        assert_eq!(fresh.len(), 3);
        assert_eq!(individuals[1], ("urn:t:b".to_string(), 1, Some((0, 0))));
        assert_eq!(individuals[2], ("urn:t:c".to_string(), 2, Some((1, 1))));
        for axiom in [
            "SubClassOf(<urn:km:horn-contexts:individual:0> ObjectSomeValuesFrom(<urn:km:horn-contexts:individual:property:0> <urn:km:horn-contexts:individual:1>))",
            "SubObjectPropertyOf(<urn:km:horn-contexts:individual:property:0> :r)",
            "SubObjectPropertyOf(<urn:km:horn-contexts:individual:property:0> ObjectInverseOf(:s))",
            "SubClassOf(<urn:km:horn-contexts:individual:1> ObjectSomeValuesFrom(<urn:km:horn-contexts:individual:property:1> <urn:km:horn-contexts:individual:2>))",
            "SubObjectPropertyOf(<urn:km:horn-contexts:individual:property:1> ObjectInverseOf(:r))",
            "SubClassOf(<urn:km:horn-contexts:individual:2> :A)",
        ] {
            assert!(out.contains(axiom), "{axiom} in {out}");
        }
        assert_eq!(out.matches("SubObjectPropertyOf").count(), 3);
        assert!(!out.contains("PropertyAssertion"));
    }

    #[test]
    fn sources_outside_the_reduction_are_refused() {
        for axiom in [
            "ObjectPropertyAssertion(:r :a :a)",
            "ObjectPropertyAssertion(:r :a :b) ObjectPropertyAssertion(:r :b :c) ObjectPropertyAssertion(:s :a :c)",
            "NegativeObjectPropertyAssertion(:r :a :b)",
            "SubObjectPropertyOf(owl:topObjectProperty :r)",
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
