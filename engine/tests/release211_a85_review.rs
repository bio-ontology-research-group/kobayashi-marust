//! Second-round adversarial review regression tests for release 2.1.1 fix F11
//! rework (`e2edfc02c`), authored by reviewer agent a85.
//!
//! Covers every attack vector against the empty-alternative witness probe and
//! nominal-tag-0 collision fixes (`bridge.rs`, `u03.rs`, `u08.rs`, `u09.rs`,
//! `u29.rs`, `u35.rs`, `u36.rs`):
//! 1. Round-1 witness neighbours: individual tags 0, 1, and last; positive and
//!    negative nominals in `Target`; nominals behind forward and inverse roles.
//! 2. Anonymous individuals (only anonymous, mixed anonymous-before-named,
//!    `SameIndividual`/`DifferentIndividuals` with anonymous individuals) and
//!    TBox-only / zero-individual ontologies.
//! 3. `SameIndividual` / `DifferentIndividuals` merging or separating nominal 0.
//! 4. Cardinality on nominals (SAT mergeable, `DifferentIndividuals` UNSAT even
//!    when absent from the ABox-less probe, `SameIndividual` collapsing `>=2`),
//!    plus `AtMostMerge` / `AtMostQualify` inside witness probes.
//! 5. Universal role (`owl:topObjectProperty`) with and without user individuals
//!    (hub nominal at tag 0), plus role chains and transitivity with nominal 0.
//! 6. Rich datatypes (`DataUnionOf`, `DataHasValue`, `FunctionalDataProperty`,
//!    `DisjointDataProperties`, `xsd:boolean` finite cardinality, facets,
//!    `DataComplementOf`, and unknown datatypes under `--lenient
//!    --unknown-datatypes=free`), `HasKey` (object and data keys), and
//!    `DLSafeRule` combined with nominal 0 and empty-alternative probes.
//! 7. Sparse ABox components omitting nominal 0, delayed nominal tag 0 under
//!    `card_nominal_profile`, multi-component elided ABox, and sequential
//!    multi-probe environment reuse.
//! 8. Completeness and fallback controls: `consec_no_true >= 4` cap,
//!    `ObjectHasSelf` forcing the completion-only nominal consistency loop,
//!    closed domains (`owl:Thing <= {n0}` and `{n0, n1}`), and deep 5-level
//!    inductive empty-alternative elimination (both UNSAT and SAT controls).
//!
//! Every expected answer below was cross-checked against HermiT 1.4.5.519 and
//! JFact (except `g3_10_unknown_datatype_lenient`, checked under KM lenient
//! unknown-datatype semantics).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);
type RealizeAnswer = (
    bool,
    BTreeSet<(String, String)>,
    BTreeSet<String>,
    BTreeSet<(String, String)>,
);

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempOfn(PathBuf);

impl TempOfn {
    fn new(tag: &str, body: &str) -> Self {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_release211_a85_{}_{}_{}.ofn",
            tag,
            std::process::id(),
            n
        ));
        std::fs::write(&path, body).expect("write temp ofn");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempOfn {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn short_name(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, local)) = trimmed.rsplit_once('#') {
        local.to_string()
    } else {
        trimmed.trim_start_matches(':').to_string()
    }
}

fn transitive_closure(
    edges: &[(String, String)],
    unsat: &BTreeSet<String>,
) -> BTreeSet<(String, String)> {
    let mut up: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut nodes: BTreeSet<String> = BTreeSet::new();
    for (a, b) in edges {
        if a == b || a == "Thing" || b == "Thing" || a == "Nothing" || b == "Nothing" {
            continue;
        }
        if unsat.contains(a) || unsat.contains(b) {
            continue;
        }
        up.entry(a.clone()).or_default().push(b.clone());
        nodes.insert(a.clone());
        nodes.insert(b.clone());
    }
    let mut closed = BTreeSet::new();
    for c in nodes {
        let mut seen = BTreeSet::new();
        let mut stack = vec![c.clone()];
        seen.insert(c.clone());
        while let Some(cur) = stack.pop() {
            if let Some(parents) = up.get(&cur) {
                for p in parents {
                    if seen.insert(p.clone()) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        seen.remove(&c);
        for p in seen {
            closed.insert((c.clone(), p));
        }
    }
    closed
}

fn normalise(value: &serde_json::Value) -> Answer {
    let consistent = value["consistent"].as_bool().unwrap();
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let unsat: BTreeSet<String> = value["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| short_name(v.as_str().unwrap()))
        .filter(|s| s != "Thing" && s != "Nothing")
        .collect();
    let mut edges: Vec<(String, String)> = Vec::new();
    if let Some(arr) = value["subsumptions"].as_array() {
        for pair in arr {
            let p = pair.as_array().unwrap();
            edges.push((
                short_name(p[0].as_str().unwrap()),
                short_name(p[1].as_str().unwrap()),
            ));
        }
    } else if let Some(obj) = value["subsumptions"].as_object() {
        for (a, bs) in obj {
            let sa = short_name(a);
            for b in bs.as_array().unwrap() {
                edges.push((sa.clone(), short_name(b.as_str().unwrap())));
            }
        }
    }
    let subs = transitive_closure(&edges, &unsat);
    (true, subs, unsat)
}

fn normalise_types(value: &serde_json::Value) -> BTreeSet<(String, String)> {
    let mut types = BTreeSet::new();
    if let Some(arr) = value.get("types").and_then(|v| v.as_array()) {
        for pair in arr {
            if let Some(p) = pair.as_array() {
                if p.len() == 2 {
                    let i = short_name(p[0].as_str().unwrap());
                    let c = short_name(p[1].as_str().unwrap());
                    if c != "Thing" && c != "Nothing" {
                        types.insert((i, c));
                    }
                }
            }
        }
    } else if let Some(obj) = value.get("types").and_then(|v| v.as_object()) {
        for (ind, clss) in obj {
            let si = short_name(ind);
            for c in clss.as_array().unwrap() {
                let sc = short_name(c.as_str().unwrap());
                if sc != "Thing" && sc != "Nothing" {
                    types.insert((si.clone(), sc));
                }
            }
        }
    }
    types
}

fn run_km_status(
    name: &str,
    body: &str,
    extra_args: &[&str],
    env: &[(&str, &str)],
) -> (Option<i32>, Vec<u8>, String) {
    let f = TempOfn::new(name, body);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    if !extra_args.contains(&"--realize") {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    cmd.env("KM_THREADS", "1");
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.arg("classify");
    for a in extra_args {
        cmd.arg(a);
    }
    cmd.arg(f.path());
    let out = cmd.output().expect("run km classify");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (out.status.code(), out.stdout, stderr)
}

fn run_km_raw(
    name: &str,
    body: &str,
    extra_args: &[&str],
    env: &[(&str, &str)],
) -> (serde_json::Value, String) {
    let (code, stdout, stderr) = run_km_status(name, body, extra_args, env);
    assert_eq!(
        code,
        Some(0),
        "{name} ({extra_args:?}, {env:?}) failed with {code:?}: {stderr}"
    );
    let val: serde_json::Value = serde_json::from_slice(&stdout).unwrap_or_else(|e| {
        panic!(
            "{name}: invalid JSON ({e}): {}",
            String::from_utf8_lossy(&stdout)
        )
    });
    assert_eq!(val["dropped"], 0, "{name}: unexpected dropped axioms: {val}");
    (val, stderr)
}

fn classify_ofn(name: &str, body: &str, env: &[(&str, &str)]) -> Answer {
    let (val, _) = run_km_raw(name, body, &[], env);
    normalise(&val)
}

fn realize_ofn(name: &str, body: &str, extra_args: &[&str], env: &[(&str, &str)]) -> RealizeAnswer {
    let mut args: Vec<&str> = extra_args.to_vec();
    args.push("--realize");
    let (val, _) = run_km_raw(name, body, &args, env);
    let (cons, subs, unsat) = normalise(&val);
    let types = if cons {
        normalise_types(&val)
    } else {
        BTreeSet::new()
    };
    (cons, subs, unsat, types)
}

fn pair_set(pairs: &[(&str, &str)]) -> BTreeSet<(String, String)> {
    pairs
        .iter()
        .map(|(a, b)| ((*a).to_string(), (*b).to_string()))
        .collect()
}

fn name_set(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|s| (*s).to_string()).collect()
}

fn wrap_ofn(body: &str, n_ors: usize, seed: &str) -> String {
    let mut s = String::from(
        "Prefix(:=<http://example.org/a85#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a85>\n",
    );
    s.push_str(body);
    for i in 0..n_ors {
        s.push_str(&format!(
            "  Declaration(Class(:P{i})) Declaration(Class(:Q{i}))\n\
               SubClassOf({seed} ObjectUnionOf(:P{i} :Q{i}))\n"
        ));
    }
    s.push_str(")\n");
    s
}

/// Checks `auto`, forced `ht_bridge`, `ht_bridge` without saturation,
/// `ht_bridge` without retained leaf, and `--realize` against an exact ground
/// truth. When `require_ht` is false (e.g. rules / HasKey / unsupported
/// datatype gate on direct `ht_bridge`), direct `ht_bridge` is allowed to
/// defer with exit code 3, but if it returns 0 it must still match exactly.
fn check_exact(
    tag: &str,
    ofn: &str,
    expected_cons: bool,
    expected_unsat: &[&str],
    expected_subs: &[(&str, &str)],
    expected_types: Option<&[(&str, &str)]>,
    require_ht: bool,
) {
    let exp_u = name_set(expected_unsat);
    let exp_s = pair_set(expected_subs);
    let ans_auto = classify_ofn(&format!("{tag}_auto"), ofn, &[("KM_ROUTE", "auto")]);
    assert_eq!(ans_auto.0, expected_cons, "{tag} auto consistency mismatch");
    assert_eq!(ans_auto.2, exp_u, "{tag} auto unsat mismatch");
    assert_eq!(ans_auto.1, exp_s, "{tag} auto subs mismatch");

    for (sub_tag, env) in [
        ("ht", &[("KM_ROUTE", "ht_bridge")][..]),
        (
            "ht_nosat",
            &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_NO_SATURATION", "1")][..],
        ),
        (
            "ht_noleaf",
            &[
                ("KM_ROUTE", "ht_bridge"),
                ("KM_BRIDGE_NO_RETAINED_LEAF", "1"),
            ][..],
        ),
    ] {
        if require_ht {
            let got = classify_ofn(&format!("{tag}_{sub_tag}"), ofn, env);
            assert_eq!(got, ans_auto, "{tag}_{sub_tag} mismatch vs auto");
        } else {
            let (code, stdout, stderr) = run_km_status(&format!("{tag}_{sub_tag}"), ofn, &[], env);
            if code == Some(0) {
                let val: serde_json::Value =
                    serde_json::from_slice(&stdout).expect("valid json on ht_bridge");
                assert_eq!(normalise(&val), ans_auto, "{tag}_{sub_tag} mismatch vs auto");
            } else {
                assert_eq!(
                    code,
                    Some(3),
                    "{tag}_{sub_tag} unexpected exit code {code:?}: {stderr}"
                );
            }
        }
    }

    if let Some(exp_t_pairs) = expected_types {
        let (r_cons, r_subs, r_unsat, r_types) = realize_ofn(&format!("{tag}_realize"), ofn, &[], &[]);
        assert_eq!(r_cons, expected_cons, "{tag} realize consistency mismatch");
        assert_eq!(r_unsat, exp_u, "{tag} realize unsat mismatch");
        assert_eq!(r_subs, exp_s, "{tag} realize subs mismatch");
        assert_eq!(r_types, pair_set(exp_t_pairs), "{tag} realize types mismatch");
    }
}

// ============================================================================
// 1. Round-1 witness neighbours: id 1, id last, positive {n0}, behind roles
// ============================================================================

#[test]
fn f11_rework_nominal_index_neighbours_and_polarity() {
    // Neighbour targeting nominal id 1 (:n1)
    let id1 = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n1))))\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n0))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           ClassAssertion(:C :n0)\n\
           ClassAssertion(:B :n2)\n\
           DisjointClasses(:B :C)\n",
        0,
        ":Seed",
    );
    check_exact(
        "nom_id1",
        &id1,
        true,
        &[],
        &[("B", "Target"), ("R0", "C")],
        Some(&[
            ("n0", "C"),
            ("n0", "R0"),
            ("n1", "C"),
            ("n1", "R0"),
            ("n2", "B"),
            ("n2", "Target"),
        ]),
        true,
    );

    // Neighbour targeting last nominal (:n4)
    let id_last = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           Declaration(NamedIndividual(:n2)) Declaration(NamedIndividual(:n3)) Declaration(NamedIndividual(:n4))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n4))))\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n0))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           ClassAssertion(:C :n0)\n\
           ClassAssertion(:B :n1)\n\
           DisjointClasses(:B :C)\n",
        0,
        ":Seed",
    );
    check_exact(
        "nom_id_last",
        &id_last,
        true,
        &[],
        &[("B", "Target"), ("R0", "C")],
        Some(&[
            ("n0", "C"),
            ("n0", "R0"),
            ("n1", "B"),
            ("n1", "Target"),
            ("n4", "C"),
            ("n4", "R0"),
        ]),
        true,
    );

    // Positive nominal {n0} in Target: SAT control
    let pos_sat = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectOneOf(:n0)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:C :n0)\n\
           ClassAssertion(:B :n1)\n\
           ClassAssertion(:Block :n1)\n\
           DisjointClasses(:B :C)\n",
        8,
        ":Seed",
    );
    check_exact(
        "pos_nom0_sat",
        &pos_sat,
        true,
        &[],
        &[("Target", "C"), ("Target", "Seed")],
        Some(&[
            ("n0", "C"),
            ("n0", "Seed"),
            ("n0", "Target"),
            ("n1", "B"),
            ("n1", "Block"),
        ]),
        true,
    );

    // Positive nominal {n0} in Target with Block(n0): INCONSISTENT
    let pos_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1) ObjectOneOf(:n0)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n",
        10,
        ":Seed",
    );
    check_exact("pos_nom0_incons", &pos_incons, false, &[], &[], Some(&[]), true);

    // ¬{n0} behind both forward role :p and inverse role ObjectInverseOf(:p)
    let behind_roles = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:p))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:p ObjectComplementOf(ObjectOneOf(:n0)))\n\
             ObjectAllValuesFrom(ObjectInverseOf(:p) ObjectComplementOf(ObjectOneOf(:n0)))))\n\
           DisjointClasses(:Target :Block)\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n1))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           ClassAssertion(:C :n1)\n\
           ClassAssertion(:B :n2)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ObjectPropertyAssertion(:p :n0 :n1)\n\
           DisjointClasses(:B :C)\n",
        8,
        ":Seed",
    );
    check_exact(
        "nom0_behind_roles",
        &behind_roles,
        true,
        &[],
        &[],
        Some(&[("n0", "Block"), ("n0", "Seed"), ("n1", "C"), ("n2", "B")]),
        true,
    );
}

// ============================================================================
// 2. Anonymous individuals, TBox-only nominals, and Same/DifferentIndividuals
// ============================================================================

#[test]
fn f11_rework_anonymous_individuals_tbox_only_and_same_diff_nom0() {
    // Nominals in TBox ONLY (no ABox assertions)
    let tbox_nom = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Good))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n1))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           SubClassOf(ObjectOneOf(:n1) :C)\n\
           SubClassOf(:B :Seed)\n\
           DisjointClasses(:B :C)\n",
        8,
        ":Seed",
    );
    check_exact(
        "nom_tbox_only",
        &tbox_nom,
        true,
        &[],
        &[("B", "Seed"), ("B", "Target"), ("R0", "C")],
        Some(&[("n0", "C"), ("n1", "C")]),
        true,
    );

    // Anonymous individuals ONLY: INCONSISTENT
    let anon_incons = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed _:b0)\n\
           ClassAssertion(:Block _:b0)\n",
        12,
        ":Seed",
    );
    check_exact("anon_only_incons", &anon_incons, false, &[], &[], Some(&[]), true);

    // Anonymous individuals ONLY: CONSISTENT control
    let anon_sat = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:p))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           DisjointClasses(:Target :Block)\n\
           DisjointClasses(:A :B)\n\
           ClassAssertion(:Seed _:b0)\n\
           ClassAssertion(:Block _:b0)\n\
           ClassAssertion(:A _:b1)\n\
           ObjectPropertyAssertion(:p _:b0 _:b1)\n",
        10,
        ":Seed",
    );
    check_exact("anon_only_sat", &anon_sat, true, &[], &[], Some(&[]), true);

    // Anonymous individual _:b0 declared BEFORE named individual :n0
    let anon_before_n0 = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed))\n\
           Declaration(ObjectProperty(:r0))\n\
           ClassAssertion(:Seed _:b0)\n\
           ClassAssertion(:B _:b0)\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n1))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           ClassAssertion(:C :n1)\n\
           DisjointClasses(:B :C)\n",
        8,
        ":Seed",
    );
    check_exact(
        "anon_before_n0",
        &anon_before_n0,
        true,
        &[],
        &[("B", "Target"), ("R0", "C")],
        Some(&[("n0", "C"), ("n0", "R0"), ("n1", "C"), ("n1", "R0")]),
        true,
    );

    // SameIndividual(:n0 :n1) + DifferentIndividuals(:n1 :n2) with ¬{n0}
    let same_n0_n1 = wrap_ofn(
        "  Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:R0)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n1))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           SameIndividual(:n0 :n1)\n\
           DifferentIndividuals(:n1 :n2)\n\
           ClassAssertion(:C :n1)\n\
           ClassAssertion(:B :n2)\n\
           ClassAssertion(:Seed :n2)\n\
           DisjointClasses(:B :C)\n",
        8,
        ":Seed",
    );
    check_exact(
        "same_n0_n1",
        &same_n0_n1,
        true,
        &[],
        &[("B", "Target"), ("R0", "C")],
        Some(&[
            ("n0", "C"),
            ("n0", "R0"),
            ("n1", "C"),
            ("n1", "R0"),
            ("n2", "B"),
            ("n2", "Seed"),
            ("n2", "Target"),
        ]),
        true,
    );

    // SameIndividual(:n0 :n1) + DifferentIndividuals(:n0 :n1): INCONSISTENT
    let same_diff_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SameIndividual(:n0 :n1)\n\
           DifferentIndividuals(:n0 :n1)\n\
           ClassAssertion(:Seed :n0)\n",
        8,
        ":Seed",
    );
    check_exact("same_diff_incons", &same_diff_incons, false, &[], &[], Some(&[]), true);
}

// ============================================================================
// 3. Cardinality on nominals, AtMostMerge/Qualify, universal role, role chains
// ============================================================================

#[test]
fn f11_rework_cardinality_on_nominals_and_atmost_probe_isolation() {
    // <=1 f.{n0,n1} SAT when n0 and n1 can merge
    let card_sat = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectMaxCardinality(1 :f ObjectOneOf(:n0 :n1))))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f ObjectOneOf(:n0)))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f ObjectOneOf(:n1)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n2)\n\
           ClassAssertion(:Block :n2)\n",
        8,
        ":Seed",
    );
    check_exact(
        "card_nom_sat",
        &card_sat,
        true,
        &[],
        &[],
        Some(&[("n2", "Block"), ("n2", "Seed")]),
        true,
    );

    // DifferentIndividuals(:n0 :n1) makes Seed <= Target inconsistent even
    // though the ABox-less witness probe cannot see DifferentIndividuals.
    let card_diff_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectMaxCardinality(1 :f ObjectOneOf(:n0 :n1))))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f ObjectOneOf(:n0)))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f ObjectOneOf(:n1)))\n\
           SubClassOf(:Seed :Target)\n\
           DifferentIndividuals(:n0 :n1)\n\
           ClassAssertion(:Seed :n2)\n",
        8,
        ":Seed",
    );
    check_exact("card_nom_diff_incons", &card_diff_incons, false, &[], &[], Some(&[]), true);

    // SameIndividual(:n0 :n1) makes >=2 f.{n0,n1} UNSAT so owl:Thing <= Target
    let card_same = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:A))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectComplementOf(ObjectMinCardinality(2 :f ObjectOneOf(:n0 :n1)))))\n\
           SameIndividual(:n0 :n1)\n\
           SubClassOf(:Seed ObjectUnionOf(:Target :A))\n\
           ClassAssertion(:Seed :n2)\n",
        4,
        ":Seed",
    );
    let (cons, subs, unsat, types) = realize_ofn("card_min2_same", &card_same, &[], &[]);
    assert!(cons && unsat.is_empty());
    assert!(subs.contains(&("Seed".into(), "Target".into())));
    assert!(subs.contains(&("A".into(), "Target".into())));
    assert!(types.contains(&("n0".into(), "Target".into())));
    assert!(types.contains(&("n2".into(), "Target".into())));
    assert_eq!(
        classify_ofn("card_min2_same_ht", &card_same, &[("KM_ROUTE", "ht_bridge")]),
        classify_ofn("card_min2_same_auto", &card_same, &[("KM_ROUTE", "auto")]),
    );

    // AtMostMerge (Tunsat) and AtMostQualify (Tsat) both inside witness probe
    let atmost_probe = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Tunsat)) Declaration(Class(:Tsat))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(Class(:C)) Declaration(Class(:D))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:g))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           DisjointClasses(:A :B)\n\
           EquivalentClasses(:Tunsat ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectMaxCardinality(1 :f :C)\n\
             ObjectSomeValuesFrom(:f ObjectIntersectionOf(:A :C))\n\
             ObjectSomeValuesFrom(:f ObjectIntersectionOf(:B :C))))\n\
           EquivalentClasses(:Tsat ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectMaxCardinality(1 :g :C)\n\
             ObjectSomeValuesFrom(:g :A)\n\
             ObjectSomeValuesFrom(:g :B)))\n\
           SubClassOf(:Seed ObjectUnionOf(:Tunsat :Tsat :D))\n\
           DisjointClasses(:Tsat :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ClassAssertion(:D :n1)\n",
        8,
        ":Seed",
    );
    check_exact(
        "atmost_probe",
        &atmost_probe,
        true,
        &["Tunsat"],
        &[],
        Some(&[("n0", "Block"), ("n0", "D"), ("n0", "Seed"), ("n1", "D")]),
        true,
    );
}

#[test]
fn f11_rework_universal_role_and_role_chains_with_nom0() {
    // Universal role + nominals: Target is UNSAT because B(n1) refutes ∀U.A
    let univ_sat = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           DisjointClasses(:A :B)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectAllValuesFrom(owl:topObjectProperty :A)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ClassAssertion(:B :n1)\n",
        8,
        ":Seed",
    );
    check_exact(
        "univ_role_sat",
        &univ_sat,
        true,
        &["Target"],
        &[],
        Some(&[("n0", "Block"), ("n0", "Seed"), ("n1", "B")]),
        true,
    );

    // Universal role forcing global inconsistency via ABox
    let univ_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           DisjointClasses(:A :B)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectSomeValuesFrom(owl:topObjectProperty :A)))\n\
           SubClassOf(:Seed ObjectAllValuesFrom(owl:topObjectProperty :B))\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Target :n1)\n",
        8,
        ":Seed",
    );
    check_exact("univ_role_incons", &univ_incons, false, &[], &[], Some(&[]), true);

    // Universal role with NO user individuals (synthetic hub nominal at tag 0)
    let univ_no_inds = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           DisjointClasses(:A :B)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectAllValuesFrom(owl:topObjectProperty :A)))\n\
           DisjointClasses(:Target :Block)\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(owl:topObjectProperty :B))\n\
           SubClassOf(:Block :Seed)\n",
        10,
        ":Seed",
    );
    check_exact(
        "univ_no_inds",
        &univ_no_inds,
        true,
        &[],
        &[("Block", "Seed"), ("Target", "A")],
        None,
        true,
    );

    // Role chain + transitivity + ¬{n0}: SAT
    let chain_sat = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Rc)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:Bad))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:p))\n\
           Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:ch))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           SubObjectPropertyOf(ObjectPropertyChain(:p :q) :ch)\n\
           TransitiveObjectProperty(:ch)\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:ch :Rc)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:ch :Rc)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           DisjointClasses(:Rc :Bad)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ObjectPropertyAssertion(:p :n0 :n1)\n\
           ObjectPropertyAssertion(:q :n1 :n2)\n",
        10,
        ":Seed",
    );
    check_exact(
        "chain_nom0_sat",
        &chain_sat,
        true,
        &[],
        &[("Block", "Seed")],
        Some(&[("n0", "Block"), ("n0", "Seed"), ("n2", "Rc")]),
        true,
    );

    // Role chain making nested disjunction UNSAT behind 12 ORs: INCONSISTENT
    let chain_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Rc)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:p))\n\
           Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:ch))\n\
           Declaration(NamedIndividual(:n0))\n\
           SubObjectPropertyOf(ObjectPropertyChain(:p :q) :ch)\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:ch :Rc)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:p ObjectAllValuesFrom(:q :Rc))))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n",
        12,
        ":Seed",
    );
    check_exact("chain_incons", &chain_incons, false, &[], &[], Some(&[]), true);
}

// ============================================================================
// 4. Datatypes, DL-safe rules, and HasKey with nominal 0 and witness probes
// ============================================================================

#[test]
fn f11_rework_datatypes_dlsafe_rules_and_haskey_with_nom0() {
    // Rich datatypes + nom0: DataUnionOf, DataHasValue, FunctionalDataProperty, DisjointDataProperties
    let dt_rich = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(DataProperty(:dp)) Declaration(DataProperty(:dq))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           FunctionalDataProperty(:dp)\n\
           DisjointDataProperties(:dp :dq)\n\
           DataPropertyRange(:dp DataUnionOf(xsd:integer xsd:string))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             DataAllValuesFrom(:dp DataUnionOf(xsd:integer xsd:string))\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           SubClassOf(:A DataHasValue(:dp \"1\"^^xsd:integer))\n\
           SubClassOf(:B DataHasValue(:dp \"2\"^^xsd:integer))\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           DataPropertyAssertion(:dp :n0 \"1\"^^xsd:integer)\n\
           DataPropertyAssertion(:dq :n0 \"2\"^^xsd:integer)\n\
           ClassAssertion(:A :n1)\n",
        8,
        ":Seed",
    );
    check_exact(
        "dt_rich_sat",
        &dt_rich,
        true,
        &[],
        &[("B", "Target"), ("Block", "Seed")],
        Some(&[("n0", "Block"), ("n0", "Seed"), ("n1", "A")]),
        false,
    );

    // DataPropertyRange making Target universal -> Block(n0) INCONSISTENT
    let dt_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(DataProperty(:dp))\n\
           Declaration(NamedIndividual(:n0))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           DataPropertyRange(:dp xsd:integer)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             DataAllValuesFrom(:dp xsd:integer)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n",
        12,
        ":Seed",
    );
    check_exact("dt_range_incons", &dt_incons, false, &[], &[], Some(&[]), false);

    // xsd:boolean finite cardinality (DataMinCardinality 3 unsat, 2 sat) + nom0
    let dt_bool = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(Class(:Impossible)) Declaration(Class(:OkBool))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(DataProperty(:dp))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           DataPropertyRange(:dp xsd:boolean)\n\
           SubClassOf(:Impossible DataMinCardinality(3 :dp xsd:boolean))\n\
           SubClassOf(:OkBool DataMinCardinality(2 :dp xsd:boolean))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectComplementOf(:Impossible)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:OkBool :n1)\n\
           DataPropertyAssertion(:dp :n0 \"true\"^^xsd:boolean)\n",
        8,
        ":Seed",
    );
    check_exact(
        "dt_bool_card",
        &dt_bool,
        true,
        &["Impossible"],
        &[("Block", "Seed")],
        Some(&[("n0", "Seed"), ("n1", "OkBool")]),
        false,
    );

    // Unknown datatype under --lenient --unknown-datatypes=free + nom0
    let dt_unknown = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(DataProperty(:dp))\n\
           Declaration(Datatype(:CustomDT))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           DataPropertyRange(:dp :CustomDT)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             DataAllValuesFrom(:dp :CustomDT)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           DataPropertyAssertion(:dp :n1 \"abc\"^^:CustomDT)\n",
        8,
        ":Seed",
    );
    let (val, _) = run_km_raw(
        "dt_unknown_lenient",
        &dt_unknown,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_ROUTE", "auto")],
    );
    let (cons, subs, unsat) = normalise(&val);
    assert!(cons && unsat.is_empty());
    assert_eq!(subs, pair_set(&[("Block", "Seed")]));

    // DL-safe rule + nominal 0 (SAT)
    let rule_sat = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:p))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           DisjointClasses(:A :B)\n\
           DLSafeRule(Body(ObjectPropertyAtom(:p Variable(:x) Variable(:y)) ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:y))))\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ClassAssertion(:A :n0)\n\
           ObjectPropertyAssertion(:p :n0 :n1)\n\
           ClassAssertion(:Seed :n2)\n",
        8,
        ":Seed",
    );
    check_exact(
        "dlsafe_nom0_sat",
        &rule_sat,
        true,
        &[],
        &[("B", "Target"), ("Block", "A"), ("Block", "Seed")],
        Some(&[
            ("n0", "A"),
            ("n0", "Block"),
            ("n0", "Seed"),
            ("n1", "B"),
            ("n1", "Target"),
            ("n2", "Seed"),
        ]),
        false,
    );

    // DL-safe rule deriving Block(n1) -> INCONSISTENT
    let rule_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:p))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)))\n\
           DisjointClasses(:Target :Block)\n\
           DLSafeRule(Body(ObjectPropertyAtom(:p Variable(:x) Variable(:y))) Head(ClassAtom(:Block Variable(:y))))\n\
           ClassAssertion(:Seed :n0)\n\
           ObjectPropertyAssertion(:p :n0 :n1)\n",
        10,
        ":Seed",
    );
    check_exact("dlsafe_incons", &rule_incons, false, &[], &[], Some(&[]), false);

    // HasKey (object key) merging n0 and n1: SAT
    let haskey_sat = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:Keyed)) Declaration(Class(:A))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:k))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           HasKey(:Keyed (:k) ())\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Keyed :n0)\n\
           ClassAssertion(:Keyed :n1)\n\
           ClassAssertion(:A :n1)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ObjectPropertyAssertion(:k :n0 :n2)\n\
           ObjectPropertyAssertion(:k :n1 :n2)\n",
        8,
        ":Seed",
    );
    check_exact(
        "haskey_obj_sat",
        &haskey_sat,
        true,
        &[],
        &[("Block", "A"), ("Block", "Keyed"), ("Block", "Seed")],
        Some(&[
            ("n0", "A"),
            ("n0", "Block"),
            ("n0", "Keyed"),
            ("n0", "Seed"),
            ("n1", "A"),
            ("n1", "Block"),
            ("n1", "Keyed"),
            ("n1", "Seed"),
        ]),
        false,
    );

    // HasKey (object key) + DifferentIndividuals(:n0 :n1): INCONSISTENT
    let haskey_incons = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:Keyed))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:k))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           HasKey(:Keyed (:k) ())\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           ClassAssertion(:Keyed :n0)\n\
           ClassAssertion(:Keyed :n1)\n\
           ClassAssertion(:Seed :n0)\n\
           ObjectPropertyAssertion(:k :n0 :n2)\n\
           ObjectPropertyAssertion(:k :n1 :n2)\n\
           DifferentIndividuals(:n0 :n1)\n",
        8,
        ":Seed",
    );
    check_exact("haskey_obj_incons", &haskey_incons, false, &[], &[], Some(&[]), false);

    // HasKey (data key) + nominal 0: SAT
    let haskey_data = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:Seed))\n\
           Declaration(Class(:Block)) Declaration(Class(:Keyed)) Declaration(Class(:A))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(DataProperty(:kd))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           HasKey(:Keyed () (:kd))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Keyed :n0)\n\
           ClassAssertion(:Keyed :n1)\n\
           ClassAssertion(:A :n1)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           DataPropertyAssertion(:kd :n0 \"7\"^^xsd:integer)\n\
           DataPropertyAssertion(:kd :n1 \"7\"^^xsd:integer)\n",
        8,
        ":Seed",
    );
    check_exact(
        "haskey_data_sat",
        &haskey_data,
        true,
        &[],
        &[("Block", "A"), ("Block", "Keyed"), ("Block", "Seed")],
        Some(&[
            ("n0", "A"),
            ("n0", "Block"),
            ("n0", "Keyed"),
            ("n0", "Seed"),
            ("n1", "A"),
            ("n1", "Block"),
            ("n1", "Keyed"),
            ("n1", "Seed"),
        ]),
        false,
    );
}

// ============================================================================
// 5. Sparse component, delayed nominal tag 0, multi-probe reuse, elided ABox
// ============================================================================

#[test]
fn f11_rework_sparse_component_delayed_nom0_and_multi_probe_reuse() {
    // Sparse ABox component omitting :n0 (exercises u35.rs & bridge.rs sparse batch)
    let sparse = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:R0))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:p))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           SubClassOf(:Target ObjectComplementOf(ObjectOneOf(:n0)))\n\
           SubClassOf(:A ObjectSomeValuesFrom(:p :Target))\n\
           ClassAssertion(:B :n0)\n\
           ClassAssertion(:A :n1)\n\
           ClassAssertion(:A :n2)\n\
           ObjectPropertyAssertion(:p :n1 :n2)\n",
        6,
        ":A",
    );
    check_exact(
        "sparse_omit_n0",
        &sparse,
        true,
        &[],
        &[],
        Some(&[("n0", "B"), ("n1", "A"), ("n2", "A")]),
        true,
    );

    // Delayed nominal tag 0 under card_nominal_profile
    let delayed = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Target))\n\
           Declaration(Class(:Seed)) Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           Declaration(NamedIndividual(:n2)) Declaration(NamedIndividual(:n3))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           DisjointClasses(:A :B)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Seed ObjectMaxCardinality(1 :f owl:Thing))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f :A))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f :C))\n\
           ClassAssertion(:A :n0)\n\
           ClassAssertion(:Seed :n1)\n\
           ClassAssertion(:C :n2)\n\
           ClassAssertion(:B :n3)\n\
           ObjectPropertyAssertion(:f :n1 :n2)\n\
           DifferentIndividuals(:n0 :n3)\n",
        8,
        ":Seed",
    );
    check_exact(
        "delayed_nom0_card",
        &delayed,
        true,
        &[],
        &[("B", "Target")],
        Some(&[
            ("n0", "A"),
            ("n1", "Seed"),
            ("n2", "A"),
            ("n2", "C"),
            ("n3", "B"),
            ("n3", "Target"),
        ]),
        true,
    );

    // Sequential multi-probe env reuse (mix of 3 UNSAT, 3 SAT, ¬{n0}, at-most)
    let multi_probe = wrap_ofn(
        "  Declaration(Class(:Seed)) Declaration(Class(:Block)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:R2)) Declaration(Class(:R3))\n\
           Declaration(Class(:R4)) Declaration(Class(:R5)) Declaration(Class(:Target))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))\n\
           Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:r4)) Declaration(ObjectProperty(:r5))\n\
           Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r2 :R2)\n\
           ObjectPropertyRange(:r4 :R4)\n\
           DisjointClasses(:A :B)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0)\n\
             ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectAllValuesFrom(:r2 :R2)\n\
             ObjectAllValuesFrom(:r3 :R3)\n\
             ObjectAllValuesFrom(:r4 :R4)\n\
             ObjectAllValuesFrom(:r5 :R5)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Seed ObjectMaxCardinality(1 :f owl:Thing))\n\
           SubClassOf(:Seed ObjectSomeValuesFrom(:f :A))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ClassAssertion(:B :n1)\n\
           ObjectPropertyAssertion(:f :n0 :n2)\n",
        10,
        ":Seed",
    );
    check_exact(
        "seq_multi_probe_reuse",
        &multi_probe,
        true,
        &[],
        &[],
        Some(&[("n0", "Block"), ("n0", "Seed"), ("n1", "B"), ("n2", "A")]),
        true,
    );

    // Multi-component elided ABox: UNSAT and SAT pair
    let elided_incons = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Good))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Good :n0)\n\
           ClassAssertion(:Seed :n1)\n\
           ClassAssertion(:Block :n1)\n\
           ClassAssertion(:Good :n2)\n",
        12,
        ":Seed",
    );
    check_exact("elided_abox_incons", &elided_incons, false, &[], &[], Some(&[]), true);

    let elided_sat = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:Good))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Good :n0)\n\
           ClassAssertion(:Seed :n1)\n\
           ClassAssertion(:Block :n1)\n\
           ClassAssertion(:Good :n2)\n",
        12,
        ":Seed",
    );
    check_exact(
        "elided_abox_sat",
        &elided_sat,
        true,
        &[],
        &[],
        Some(&[("n0", "Good"), ("n1", "Block"), ("n1", "Seed"), ("n2", "Good")]),
        true,
    );
}

// ============================================================================
// 6. Completeness, fallback caps, SELF legacy loop, closed domain, deep induction
// ============================================================================

#[test]
fn f11_rework_fallback_caps_self_legacy_closed_domain_and_deep_induction() {
    // 6 consecutive SAT operands hitting consec_no_true >= 4 cap
    let consec_cap = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1))\n\
           Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:r3))\n\
           Declaration(ObjectProperty(:r4)) Declaration(ObjectProperty(:r5))\n\
           Declaration(ObjectProperty(:r6)) Declaration(ObjectProperty(:r7))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:R2)) Declaration(Class(:R3))\n\
           Declaration(Class(:R4)) Declaration(Class(:R5)) Declaration(Class(:R6)) Declaration(Class(:R7))\n\
           Declaration(NamedIndividual(:n0))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r7 :R7)\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectAllValuesFrom(:r2 :R2) ObjectAllValuesFrom(:r3 :R3)\n\
             ObjectAllValuesFrom(:r4 :R4) ObjectAllValuesFrom(:r5 :R5)\n\
             ObjectAllValuesFrom(:r6 :R6) ObjectAllValuesFrom(:r7 :R7)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n",
        10,
        ":Seed",
    );
    check_exact(
        "consec_false_cap",
        &consec_cap,
        true,
        &[],
        &[],
        Some(&[("n0", "Block"), ("n0", "Seed")]),
        true,
    );

    // SELF forcing legacy completion-only nominal consistency loop: INCONSISTENT
    let self_incons = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:S))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:sr))\n\
           Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           SubClassOf(:S ObjectHasSelf(:sr))\n\
           SubClassOf(:Seed ObjectMaxCardinality(1 :f owl:Thing))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           DisjointClasses(:Target :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n\
           ClassAssertion(:S :n1)\n",
        14,
        ":Seed",
    );
    check_exact("self_legacy_incons", &self_incons, false, &[], &[], Some(&[]), true);

    // SELF forcing legacy completion-only nominal consistency loop: SAT control with ¬{n0}
    let self_sat = wrap_ofn(
        "  Declaration(Class(:Target)) Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:S))\n\
           Declaration(Class(:B)) Declaration(Class(:C))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:sr))\n\
           Declaration(ObjectProperty(:f))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1)) Declaration(NamedIndividual(:n2))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           ObjectPropertyRange(:r1 :R1)\n\
           SubClassOf(:S ObjectHasSelf(:sr))\n\
           SubClassOf(:Seed ObjectMaxCardinality(1 :f owl:Thing))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)\n\
             ObjectComplementOf(ObjectOneOf(:n0))))\n\
           SubClassOf(:Target ObjectHasValue(:r0 :n1))\n\
           SubClassOf(:Target ObjectComplementOf(:R0))\n\
           DisjointClasses(:B :C)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:S :n0)\n\
           ClassAssertion(:C :n1)\n\
           ClassAssertion(:B :n2)\n",
        10,
        ":Seed",
    );
    check_exact(
        "self_legacy_sat",
        &self_sat,
        true,
        &[],
        &[("B", "Target"), ("R0", "C"), ("R0", "S"), ("R0", "Seed")],
        Some(&[
            ("n0", "C"),
            ("n0", "R0"),
            ("n0", "S"),
            ("n0", "Seed"),
            ("n1", "C"),
            ("n1", "R0"),
            ("n1", "S"),
            ("n1", "Seed"),
            ("n2", "B"),
            ("n2", "Target"),
        ]),
        true,
    );

    // Closed domain with 2 nominals {n0, n1} -> B == Target
    let closed_2 = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0)) Declaration(NamedIndividual(:n1))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           SubClassOf(owl:Thing ObjectOneOf(:n0 :n1))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))\n\
           ClassAssertion(:A :n0)\n\
           ClassAssertion(:B :n1)\n\
           DisjointClasses(:A :B)\n",
        6,
        ":A",
    );
    check_exact(
        "closed_2nom",
        &closed_2,
        true,
        &[],
        &[("B", "Target"), ("Target", "B")],
        Some(&[("n0", "A"), ("n1", "B"), ("n1", "Target")]),
        true,
    );

    // Closed domain with 1 nominal {n0} -> Target genuinely UNSAT
    let closed_1 = wrap_ofn(
        "  Declaration(Class(:R0)) Declaration(Class(:Target)) Declaration(Class(:A))\n\
           Declaration(ObjectProperty(:r0))\n\
           Declaration(NamedIndividual(:n0))\n\
           ObjectPropertyRange(:r0 :R0)\n\
           SubClassOf(owl:Thing ObjectOneOf(:n0))\n\
           EquivalentClasses(:Target ObjectIntersectionOf(\n\
             ObjectAllValuesFrom(:r0 :R0) ObjectComplementOf(ObjectOneOf(:n0))))\n\
           ClassAssertion(:A :n0)\n",
        0,
        ":A",
    );
    check_exact(
        "closed_1nom",
        &closed_1,
        true,
        &["Target"],
        &[("R0", "A")],
        Some(&[("n0", "A")]),
        true,
    );

    // Deep 5-level inductive empty-alternative elimination: UNSAT
    let deep_incons = wrap_ofn(
        "  Declaration(Class(:T0)) Declaration(Class(:T1)) Declaration(Class(:T2))\n\
           Declaration(Class(:T3)) Declaration(Class(:T4))\n\
           Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:R2))\n\
           Declaration(Class(:R3)) Declaration(Class(:R4)) Declaration(Class(:R5))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))\n\
           Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:r4)) Declaration(ObjectProperty(:r5))\n\
           Declaration(NamedIndividual(:n0))\n\
           ObjectPropertyRange(:r0 :R0) ObjectPropertyRange(:r1 :R1)\n\
           ObjectPropertyRange(:r2 :R2) ObjectPropertyRange(:r3 :R3)\n\
           ObjectPropertyRange(:r4 :R4) ObjectPropertyRange(:r5 :R5)\n\
           EquivalentClasses(:T0 ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           EquivalentClasses(:T1 ObjectIntersectionOf(:T0 ObjectAllValuesFrom(:r2 :R2)))\n\
           EquivalentClasses(:T2 ObjectIntersectionOf(:T1 ObjectAllValuesFrom(:r3 :R3)))\n\
           EquivalentClasses(:T3 ObjectIntersectionOf(:T2 ObjectAllValuesFrom(:r4 :R4)))\n\
           EquivalentClasses(:T4 ObjectIntersectionOf(:T3 ObjectAllValuesFrom(:r5 :R5)))\n\
           DisjointClasses(:T4 :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n",
        14,
        ":Seed",
    );
    check_exact("deep_5lvl_incons", &deep_incons, false, &[], &[], Some(&[]), true);

    // Deep 5-level inductive empty-alternative elimination: SAT control (missing Range(r0, R0))
    let deep_sat = wrap_ofn(
        "  Declaration(Class(:T0)) Declaration(Class(:T1)) Declaration(Class(:T2))\n\
           Declaration(Class(:T3)) Declaration(Class(:T4))\n\
           Declaration(Class(:Block)) Declaration(Class(:Seed))\n\
           Declaration(Class(:R0)) Declaration(Class(:R1)) Declaration(Class(:R2))\n\
           Declaration(Class(:R3)) Declaration(Class(:R4)) Declaration(Class(:R5))\n\
           Declaration(ObjectProperty(:r0)) Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))\n\
           Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:r4)) Declaration(ObjectProperty(:r5))\n\
           Declaration(NamedIndividual(:n0))\n\
           ObjectPropertyRange(:r1 :R1)\n\
           ObjectPropertyRange(:r2 :R2) ObjectPropertyRange(:r3 :R3)\n\
           ObjectPropertyRange(:r4 :R4) ObjectPropertyRange(:r5 :R5)\n\
           EquivalentClasses(:T0 ObjectIntersectionOf(ObjectAllValuesFrom(:r0 :R0) ObjectAllValuesFrom(:r1 :R1)))\n\
           EquivalentClasses(:T1 ObjectIntersectionOf(:T0 ObjectAllValuesFrom(:r2 :R2)))\n\
           EquivalentClasses(:T2 ObjectIntersectionOf(:T1 ObjectAllValuesFrom(:r3 :R3)))\n\
           EquivalentClasses(:T3 ObjectIntersectionOf(:T2 ObjectAllValuesFrom(:r4 :R4)))\n\
           EquivalentClasses(:T4 ObjectIntersectionOf(:T3 ObjectAllValuesFrom(:r5 :R5)))\n\
           DisjointClasses(:T4 :Block)\n\
           ClassAssertion(:Seed :n0)\n\
           ClassAssertion(:Block :n0)\n",
        14,
        ":Seed",
    );
    let mut deep_sat_subs = Vec::new();
    let ts = ["T0", "T1", "T2", "T3", "T4"];
    for a in ts {
        for b in ts {
            if a != b {
                deep_sat_subs.push((a, b));
            }
        }
    }
    check_exact(
        "deep_5lvl_sat",
        &deep_sat,
        true,
        &[],
        &deep_sat_subs,
        Some(&[("n0", "Block"), ("n0", "Seed")]),
        true,
    );
}
