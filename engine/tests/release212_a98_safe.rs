//! Step A (`agent-a98-safe`) integration tests covering the three separately
//! mergeable components ported onto v2.1.2 (`b60016e97`):
//! - Component (4): concurrent-RSS shedding in `race_cb_vs_ht` with read-only
//!   limit detection helpers (`mem.rs`, `engine_run.rs`, `race.rs`) — no
//!   watchdog, no `CleanOomAlloc`, no Protégé changes.
//! - Component (5): linear internal data structures with no group encodings
//!   (`DataOneOf`, `Equivalent*Properties` chains, `HasKey` hash-join,
//!   `flat_nf1`, `abox_rows`, `data_abox`, `rule_certificate`, `mirror`,
//!   `properties`, `bottom_prepass`, `closed_enumerations`).
//! - Component (2a): streaming `--lines` output (`JsonClassification::write_lines`),
//!   without `TaxonomyRows` budget changes.
//!
//! Includes every applicable test from reviewers `a101` (`b7b4b79ba`) and
//! `a106` (`15c6d5478`). Tests for excluded components (disjoint/different group
//! encodings, deleted `equiv_quotient`, `TaxonomyRows`/realize budgets, and
//! `HardMemoryWatchdog`/`CleanOomAlloc`) are intentionally omitted here and
//! enumerated in `REPORT4A.md`.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::Path;
use std::process::Command;

use kobayashi_marust::orchestrate::tmpfile::TempPath;

const HDR: &str = "Prefix(:=<http://example.org/a98safe#>)\n\
    Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
    Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
    Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
    Ontology(<http://example.org/a98safe>\n";

fn clean_cmd() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd
}

fn run_km_path(path: &Path, args: &[&str], env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = clean_cmd();
    cmd.arg("classify").args(args).arg(path);
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn km classify")
}

fn run_km(subcmd: &str, ofn: &str, args: &[&str], env: &[(&str, &str)]) -> std::process::Output {
    let tmp = TempPath::new("-a98safe.ofn");
    std::fs::write(tmp.path(), ofn).expect("write temp ofn");
    let mut cmd = clean_cmd();
    cmd.arg(subcmd).args(args).arg(tmp.path());
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("spawn km")
}

fn run_km_ofn(ofn: &str, args: &[&str], env: &[(&str, &str)]) -> std::process::Output {
    run_km("classify", ofn, args, env)
}

fn classify_json_ofn(ofn: &str, args: &[&str], env: &[(&str, &str)]) -> serde_json::Value {
    let out = run_km_ofn(ofn, args, env);
    assert!(
        out.status.success(),
        "km classify {:?} failed (rc={:?}): stderr={}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid json from km classify {:?}: {e}\nstdout={}",
            args,
            String::from_utf8_lossy(&out.stdout)
        )
    })
}

fn str_set(val: &serde_json::Value, key: &str) -> BTreeSet<String> {
    val[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing array {key} in {val}"))
        .iter()
        .map(|x| x.as_str().expect("string").to_string())
        .collect()
}

fn pair_set(val: &serde_json::Value, key: &str) -> BTreeSet<(String, String)> {
    val[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing array {key} in {val}"))
        .iter()
        .map(|pair| {
            let a = pair.as_array().expect("pair");
            (a[0].as_str().unwrap().to_string(), a[1].as_str().unwrap().to_string())
        })
        .collect()
}

fn decls(nc: usize, nop: usize, ndp: usize, ni: usize) -> String {
    let mut s = String::from(
        "Prefix(:=<http://example.org/a106#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a106>\n",
    );
    for i in 0..nc {
        s.push_str(&format!("Declaration(Class(:C{i}))\n"));
    }
    for i in 0..nop {
        s.push_str(&format!("Declaration(ObjectProperty(:r{i}))\n"));
    }
    for i in 0..ndp {
        s.push_str(&format!("Declaration(DataProperty(:d{i}))\n"));
    }
    for i in 0..ni {
        s.push_str(&format!("Declaration(NamedIndividual(:a{i}))\n"));
    }
    s
}

// ============================================================================
// Applicable reviewer a101 tests (commit b7b4b79ba)
// ============================================================================

#[test]
fn equiv_properties_linear_chains_and_mixed_inverse_data_abox() {
    // 1. EquivalentObjectProperties chain of length 21: verify last link :p19 <-> :p20 (kills M12).
    let n = 21usize;
    let mut op = String::from(HDR);
    op.push_str(
        "Declaration(Class(:Dom))\nDeclaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\n",
    );
    for i in 0..n {
        op.push_str(&format!("Declaration(ObjectProperty(:p{i}))\n"));
    }
    let plist: String = (0..n).map(|i| format!(":p{i}")).collect::<Vec<_>>().join(" ");
    op.push_str(&format!(
        "EquivalentObjectProperties({plist})\n\
         ObjectPropertyDomain(:p0 :Dom)\n\
         ObjectPropertyAssertion(:p20 :a :b)\n)\n"
    ));
    let v_op = classify_json_ofn(&op, &["--properties", "--realize"], &[]);
    assert_eq!(v_op["consistent"], true);
    let sp = pair_set(&v_op, "subproperties");
    assert!(sp.contains(&(":p0".into(), ":p20".into())), "missing p0 <= p20");
    assert!(sp.contains(&(":p20".into(), ":p0".into())), "missing p20 <= p0");
    assert!(sp.contains(&(":p19".into(), ":p20".into())), "missing p19 <= p20");
    assert!(sp.contains(&(":p20".into(), ":p19".into())), "missing p20 <= p19");
    let types = pair_set(&v_op, "types");
    assert!(
        types.contains(&(":a".into(), ":Dom".into())),
        "a must be typed :Dom via :p20 -> :p0, got {types:?}"
    );

    // 2. EquivalentDataProperties chain of length 21: verify last link :d19 <-> :d20 (kills M13).
    let mut dp = String::from(HDR);
    dp.push_str("Declaration(Class(:DDom))\nDeclaration(NamedIndividual(:a))\n");
    for i in 0..n {
        dp.push_str(&format!("Declaration(DataProperty(:d{i}))\n"));
    }
    let dlist: String = (0..n).map(|i| format!(":d{i}")).collect::<Vec<_>>().join(" ");
    dp.push_str(&format!(
        "EquivalentDataProperties({dlist})\n\
         DataPropertyDomain(:d0 :DDom)\n\
         DataPropertyAssertion(:d20 :a \"9\"^^xsd:integer)\n)\n"
    ));
    let v_dp = classify_json_ofn(&dp, &["--data-properties", "--realize"], &[]);
    assert_eq!(v_dp["consistent"], true);
    let sdp = pair_set(&v_dp, "subdataproperties");
    assert!(sdp.contains(&(":d0".into(), ":d20".into())));
    assert!(sdp.contains(&(":d20".into(), ":d0".into())));
    assert!(sdp.contains(&(":d19".into(), ":d20".into())));
    assert!(sdp.contains(&(":d20".into(), ":d19".into())));

    // 3. Mixed plain + ObjectInverseOf in EquivalentObjectProperties feeding data_abox (kills M14).
    let mixed_unsat = format!(
        "{HDR}\
         Declaration(ObjectProperty(:p0))\nDeclaration(ObjectProperty(:p1))\n\
         Declaration(ObjectProperty(:q0))\nDeclaration(ObjectProperty(:q1))\n\
         Declaration(DataProperty(:dp))\n\
         Declaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\n\
         EquivalentObjectProperties(:p0 :p1 ObjectInverseOf(:q0) ObjectInverseOf(:q1))\n\
         ObjectPropertyAssertion(:p0 :a :b)\n\
         DataPropertyAssertion(:dp :a \"5\"^^xsd:integer)\n\
         ClassAssertion(ObjectAllValuesFrom(:q1 DataAllValuesFrom(:dp DataOneOf(\"6\"^^xsd:integer))) :b)\n)\n"
    );
    assert_eq!(
        classify_json_ofn(&mixed_unsat, &[], &[])["consistent"],
        false,
        "mixed plain+inverse EquivalentObjectProperties must propagate p0(a,b) -> q1(b,a)"
    );
    let mixed_sat = mixed_unsat.replace("\"6\"^^xsd:integer", "\"5\"^^xsd:integer");
    assert_eq!(
        classify_json_ofn(&mixed_sat, &[], &[])["consistent"],
        true,
        "consistent mixed plain+inverse EquivalentObjectProperties"
    );

    // Direct data_abox precheck verification for mixed plain+inverse EquivalentObjectProperties (kills M14).
    let mixed_data_abox = format!(
        "{HDR}\
         Declaration(ObjectProperty(:p0))\nDeclaration(ObjectProperty(:p1))\n\
         Declaration(ObjectProperty(:q0))\nDeclaration(ObjectProperty(:q1))\n\
         Declaration(DataProperty(:dp))\n\
         Declaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\nDeclaration(NamedIndividual(:c))\n\
         EquivalentObjectProperties(:p0 :p1 ObjectInverseOf(:q0) ObjectInverseOf(:q1))\n\
         FunctionalObjectProperty(:q1)\n\
         FunctionalDataProperty(:dp)\n\
         ObjectPropertyAssertion(:p0 :a :b)\n\
         ObjectPropertyAssertion(:p0 :c :b)\n\
         DataPropertyAssertion(:dp :a \"1\"^^xsd:integer)\n\
         DataPropertyAssertion(:dp :c \"2\"^^xsd:integer)\n)\n"
    );
    let mda_front = kobayashi_marust::frontend::ofn_to_clauses(&mixed_data_abox)
        .expect("ofn_to_clauses mixed_data_abox");
    assert!(
        mda_front.abox_inconsistent,
        "data_abox must follow mixed plain+inverse EquivalentObjectProperties link (p0, q0) to detect functional merge clash (kills M14)"
    );
}

#[test]
fn has_key_hash_join_exactness_mismatched_keys_lexical_aliases_and_cascade() {
    // 1. Distinct keys must NOT merge (kills M15).
    let distinct = format!(
        "{HDR}\
         Declaration(Class(:K))\nDeclaration(DataProperty(:id))\n\
         Declaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\n\
         HasKey(:K () (:id))\n\
         ClassAssertion(:K :a)\nClassAssertion(:K :b)\n\
         DataPropertyAssertion(:id :a \"1\"^^xsd:integer)\n\
         DataPropertyAssertion(:id :b \"2\"^^xsd:integer)\n\
         DifferentIndividuals(:a :b)\n)\n"
    );
    assert_eq!(
        classify_json_ofn(&distinct, &[], &[])["consistent"],
        true,
        "distinct HasKey values must not merge (kills M15)"
    );

    // 2. Lexically distinct equal values MUST merge and clash (kills M16).
    let alias = format!(
        "{HDR}\
         Declaration(Class(:K))\nDeclaration(DataProperty(:id))\n\
         Declaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\n\
         HasKey(:K () (:id))\n\
         ClassAssertion(:K :a)\nClassAssertion(:K :b)\n\
         DataPropertyAssertion(:id :a \"01\"^^xsd:integer)\n\
         DataPropertyAssertion(:id :b \"+1\"^^xsd:integer)\n\
         DifferentIndividuals(:a :b)\n)\n"
    );
    assert_eq!(
        classify_json_ofn(&alias, &[], &[])["consistent"],
        false,
        "lexical alias HasKey values must merge (kills M16)"
    );

    // 3. Cascading multi-key merge: k1 merges a=b (bringing c into K2), k2 merges a=c.
    let cascade = format!(
        "{HDR}\
         Declaration(Class(:K1))\nDeclaration(Class(:K2))\nDeclaration(Class(:Mark))\n\
         Declaration(DataProperty(:k1))\nDeclaration(DataProperty(:k2))\n\
         Declaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\nDeclaration(NamedIndividual(:c))\n\
         HasKey(:K1 () (:k1))\nHasKey(:K2 () (:k2))\n\
         ClassAssertion(:K1 :a)\nClassAssertion(:K1 :b)\n\
         ClassAssertion(:K2 :b)\nClassAssertion(:K2 :c)\n\
         ClassAssertion(:Mark :c)\n\
         DataPropertyAssertion(:k1 :a \"10\"^^xsd:integer)\n\
         DataPropertyAssertion(:k1 :b \"10\"^^xsd:integer)\n\
         DataPropertyAssertion(:k2 :a \"20\"^^xsd:integer)\n\
         DataPropertyAssertion(:k2 :c \"20\"^^xsd:integer)\n)\n"
    );
    let v = classify_json_ofn(&cascade, &["--realize"], &[]);
    assert_eq!(v["consistent"], true);
    let same = pair_set(&v, "same");
    assert!(same.contains(&(":a".into(), ":b".into())), "a = b");
    assert!(same.contains(&(":a".into(), ":c".into())), "cascaded a = c");
    assert!(same.contains(&(":b".into(), ":c".into())), "cascaded b = c");
}

#[test]
fn data_one_of_boundary_128_129_opaque_literal_and_lexical_dedup() {
    // 1. Opaque literal inside DataOneOf with >128 explicit values: directly
    //    exercise IndexedRange::OneOf::contains() in linear_value_relation_clauses().
    let lits130: String = (0..130)
        .map(|i| format!("\"{i}\"^^xsd:integer"))
        .collect::<Vec<_>>()
        .join(" ");
    let val_tok = "__dt__val__\"999\"^^xsd:integer".to_string();
    let open_oneof = format!("__dt__c__DataOneOf({lits130} \"<a/>\"^^rdf:XMLLiteral)");
    let closed_oneof = format!("__dt__c__DataOneOf({lits130})");

    let mut open_names: BTreeSet<String> = (0..130)
        .map(|i| format!("__dt__val__\"{i}\"^^xsd:integer"))
        .collect();
    open_names.insert(val_tok.clone());
    open_names.insert(open_oneof.clone());
    let open_clauses =
        kobayashi_marust::frontend::datatypes::datatype_relation_clauses(&open_names, 256);
    let has_clash = |clauses: &[kobayashi_marust::frontend::clauses::DLClause], rng: &str| {
        clauses.iter().any(|c| {
            c.head.is_empty()
                && c.body.iter().any(|a| {
                    matches!(a, kobayashi_marust::frontend::clauses::Atom::Concept(n, _) if n == &val_tok)
                })
                && c.body.iter().any(|a| {
                    matches!(a, kobayashi_marust::frontend::clauses::Atom::Concept(n, _) if n == rng)
                })
        })
    };
    assert!(
        !has_clash(&open_clauses, &open_oneof),
        "DataOneOf with opaque literal must NOT emit a clash for an unrelated value (kills M17)"
    );
    let mut closed_names: BTreeSet<String> = (0..130)
        .map(|i| format!("__dt__val__\"{i}\"^^xsd:integer"))
        .collect();
    closed_names.insert(val_tok.clone());
    closed_names.insert(closed_oneof.clone());
    let closed_clauses =
        kobayashi_marust::frontend::datatypes::datatype_relation_clauses(&closed_names, 256);
    assert!(
        has_clash(&closed_clauses, &closed_oneof),
        "closed DataOneOf(0..129) MUST emit a clash for 999"
    );

    // End-to-end CLI boundary check at 128 vs 129 literals.
    for n in [128usize, 129] {
        let lits: String = (0..n)
            .map(|i| format!("\"{i}\"^^xsd:integer"))
            .collect::<Vec<_>>()
            .join(" ");
        let prefix = format!(
            "{HDR}\
             Declaration(DataProperty(:dp))\n\
             Declaration(NamedIndividual(:a))\n\
             DataPropertyRange(:dp DataOneOf({lits}))\n"
        );
        let sat_ofn = format!("{prefix}DataPropertyAssertion(:dp :a \"127\"^^xsd:integer)\n)\n");
        assert_eq!(classify_json_ofn(&sat_ofn, &[], &[])["consistent"], true, "n={n} sat");
        let unsat_ofn = format!("{prefix}DataPropertyAssertion(:dp :a \"999\"^^xsd:integer)\n)\n");
        assert_eq!(classify_json_ofn(&unsat_ofn, &[], &[])["consistent"], false, "n={n} unsat");
    }

    // 2. 135 distinct lexical spellings of the SAME integer 1: semantic cardinality is 1.
    let alias_lits: String = (0..135)
        .map(|k| format!("\"{}1\"^^xsd:integer", "0".repeat(k)))
        .collect::<Vec<_>>()
        .join(" ");
    let dedup_ofn = format!(
        "{HDR}\
         Declaration(Class(:MinTwo))\n\
         Declaration(DataProperty(:dp))\n\
         SubClassOf(:MinTwo DataMinCardinality(2 :dp DataOneOf({alias_lits})))\n)\n"
    );
    let v_dedup = classify_json_ofn(&dedup_ofn, &[], &[]);
    assert_eq!(v_dedup["consistent"], true);
    assert!(
        str_set(&v_dedup, "unsatisfiable").contains(":MinTwo"),
        "135 lexical spellings of 1 have semantic cardinality 1 -> DataMinCardinality(2) must be unsat"
    );
    let simp_ofn = format!(
        "{HDR}\
         Declaration(Class(:A))\nDeclaration(DataProperty(:dp))\n\
         SubClassOf(:A DataSomeValuesFrom(:dp DataOneOf(\"01\"^^xsd:integer \"1\"^^xsd:integer)))\n)\n"
    );
    let simp_front =
        kobayashi_marust::frontend::ofn_to_clauses(&simp_ofn).expect("ofn_to_clauses simp_oneof");
    let has_redundant_alias = simp_front.clauses.iter().any(|c| {
        c.body.iter().chain(&c.head).any(|a| {
            matches!(a, kobayashi_marust::json_io::JAtom::Concept { concept, .. } if concept.contains("\"01\""))
        })
    });
    assert!(
        !has_redundant_alias,
        "simplify_one_of must deduplicate value-equal lexical aliases (\"01\", \"1\") via by_key to keep only canonical \"1\" (kills M18)"
    );
}

/// Part 2 of `a101`'s `realize_budget_inconsistent_preservation_and_disjoint_role_groups_different`
/// (part 1 exercises the realize output budget, excluded from Step A).
#[test]
fn abox_rows_linear_disjoint_role_groups_and_2hop_merge() {
    let mut dr = String::from(HDR);
    dr.push_str(
        "Declaration(NamedIndividual(:u))\n\
         Declaration(NamedIndividual(:v1))\n\
         Declaration(NamedIndividual(:v2))\n",
    );
    for i in 0..17 {
        dr.push_str(&format!("Declaration(ObjectProperty(:r{i}))\n"));
    }
    let rlist: String = (0..17).map(|i| format!(":r{i}")).collect::<Vec<_>>().join(" ");
    dr.push_str(&format!(
        "DisjointObjectProperties({rlist})\n\
         ObjectPropertyAssertion(:r0 :u :v1)\n\
         ObjectPropertyAssertion(:r16 :u :v2)\n)\n"
    ));
    let v_dr = classify_json_ofn(&dr, &["--realize", "--different"], &[]);
    assert_eq!(v_dr["consistent"], true);
    let diffs = pair_set(&v_dr, "different");
    assert!(
        diffs.contains(&(":v1".into(), ":v2".into()))
            || diffs.contains(&(":v2".into(), ":v1".into())),
        "DisjointObjectProperties(17) must entail v1 != v2: {diffs:?}"
    );

    let mut dr_2hop = String::from(HDR);
    dr_2hop.push_str(
        "Declaration(ObjectProperty(:f))\nDeclaration(ObjectProperty(:g))\n\
         Declaration(NamedIndividual(:a))\nDeclaration(NamedIndividual(:b))\n\
         Declaration(NamedIndividual(:u1))\nDeclaration(NamedIndividual(:u2))\n\
         Declaration(NamedIndividual(:v1))\nDeclaration(NamedIndividual(:v2))\n",
    );
    for i in 0..17 {
        dr_2hop.push_str(&format!("Declaration(ObjectProperty(:r{i}))\n"));
    }
    dr_2hop.push_str(&format!(
        "DisjointObjectProperties({rlist})\n\
         FunctionalObjectProperty(:f)\nFunctionalObjectProperty(:g)\n\
         ObjectPropertyAssertion(:f :a :u1)\nObjectPropertyAssertion(:f :b :u2)\n\
         ObjectPropertyAssertion(:g :a :v1)\nObjectPropertyAssertion(:g :b :v2)\n\
         ObjectPropertyAssertion(:r0 :u1 :v1)\nObjectPropertyAssertion(:r16 :u2 :v2)\n)\n"
    ));
    let v_dr2 = classify_json_ofn(&dr_2hop, &["--realize", "--different"], &[]);
    assert_eq!(v_dr2["consistent"], true);
    let diffs2 = pair_set(&v_dr2, "different");
    assert!(
        diffs2.contains(&(":a".into(), ":b".into()))
            || diffs2.contains(&(":b".into(), ":a".into())),
        "2-hop functional merge colliding r0/r16 in DisjointObjectProperties(17) must entail a != b (kills M32): {diffs2:?}"
    );
}

/// Part 2 of `a101`'s `abox_consistency_and_flat_nf1_disjoint_groups`
/// (part 1 exercises `Axiom::DisjointClassesGroup`, excluded from Step A).
#[test]
fn flat_nf1_disjoint_groups_reverse_bfs() {
    let tmp = TempPath::new("-a98safe-flatnf1.ofn");
    {
        let f = std::fs::File::create(tmp.path()).expect("create flat_nf1 temp");
        let mut w = std::io::BufWriter::new(f);
        writeln!(w, "Ontology(<http://example.org/flatnf1>").unwrap();
        let pad = "p".repeat(960);
        for i in 0..35_000usize {
            writeln!(
                w,
                "Declaration(Class(<http://example.org/flatnf1/{pad}/C{i}>))"
            )
            .unwrap();
        }
        writeln!(w, "Declaration(Class(<http://example.org/flatnf1/X>))").unwrap();
        writeln!(
            w,
            "SubClassOf(<http://example.org/flatnf1/X> <http://example.org/flatnf1/{pad}/C0>)"
        )
        .unwrap();
        writeln!(
            w,
            "SubClassOf(<http://example.org/flatnf1/X> <http://example.org/flatnf1/{pad}/C16>)"
        )
        .unwrap();
        write!(w, "DisjointClasses(").unwrap();
        for i in 0..17usize {
            if i > 0 {
                write!(w, " ").unwrap();
            }
            write!(w, "<http://example.org/flatnf1/{pad}/C{i}>").unwrap();
        }
        writeln!(w, ")").unwrap();
        writeln!(w, ")").unwrap();
        w.flush().unwrap();
    }
    let out = run_km_path(tmp.path(), &["--json-edges"], &[]);
    assert!(
        out.status.success(),
        "flat_nf1 disjoint group test failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(val["consistent"], true);
    let unsat = str_set(&val, "unsatisfiable");
    assert!(
        unsat.contains("http://example.org/flatnf1/X"),
        "flat_nf1 must catch n-ary DisjointClasses common descendant X (kills M30): unsat={unsat:?}"
    );
}

// ============================================================================
// Applicable reviewer a106 tests (commit 15c6d5478)
// ============================================================================

/// Kills M106_15, M106_17, M106_18: `--lines` streaming (`write_lines`) must
/// stream full transitive closure (not just direct graph edges), `UNSAT` lines,
/// and `LENIENT` lines identically to expanded JSON.
#[test]
fn streaming_lines_emits_transitive_closure_unsat_and_lenient() {
    // 1. Deep SubClassOf chain (>= 1050 classes so flat_nf1 reachability_graph activates)
    let mut ofn = String::from("Ontology(<http://example.org/a106-chain>\n");
    for i in 0..1050 {
        ofn.push_str(&format!("Declaration(Class(<http://example.org/C{i:04}>))\n"));
    }
    for i in 0..5 {
        ofn.push_str(&format!(
            "SubClassOf(<http://example.org/C{i:04}> <http://example.org/C{:04}>)\n",
            i + 1
        ));
    }
    ofn.push_str(")\n");
    let out = run_km("classify", &ofn, &["--lines"], &[]);
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.lines().any(|l| l == "SUB\t<http://example.org/C0000>\t<http://example.org/C0005>"
            || l == "SUB\thttp://example.org/C0000\thttp://example.org/C0005"),
        "--lines must emit transitive pair C0000 -> C0005, not just direct edges"
    );

    // 2. UNSAT lines
    let mut ofn_u = decls(3, 0, 0, 0);
    ofn_u.push_str("DisjointClasses(:C0 :C1)\nSubClassOf(:C2 :C0)\nSubClassOf(:C2 :C1)\n)\n");
    let out_u = run_km("classify", &ofn_u, &["--lines"], &[]);
    assert!(out_u.status.success());
    let text_u = String::from_utf8_lossy(&out_u.stdout);
    assert!(
        text_u.lines().any(|l| l == "UNSAT\t:C2"),
        "--lines must emit UNSAT\\t:C2, got:\n{text_u}"
    );

    // 3. LENIENT lines (punning / undeclared class repaired under --lenient)
    let ofn_l = "Prefix(:=<http://example.org/a106#>)\n\
        Ontology(<http://example.org/a106>\n\
        SubClassOf(:UndeclaredA :UndeclaredB)\n)\n";
    let out_l = run_km("classify", ofn_l, &["--lines", "--lenient"], &[]);
    assert!(out_l.status.success());
    let text_l = String::from_utf8_lossy(&out_l.stdout);
    let json_l = classify_json_ofn(ofn_l, &["--lenient"], &[]);
    if json_l["lenient"].as_array().is_some_and(|a| !a.is_empty()) {
        assert!(
            text_l.lines().any(|l| l.starts_with("LENIENT\t")),
            "--lines must emit LENIENT notes whenever JSON emits lenient notes"
        );
    }
    let ofn_pun = format!(
        "{}DatatypeDefinition(:C0 xsd:integer)\nSubClassOf(:C0 :C1)\n)\n",
        decls(2, 0, 0, 0)
    );
    let out_p = run_km("classify", &ofn_pun, &["--lines", "--lenient"], &[]);
    assert!(out_p.status.success());
    let text_p = String::from_utf8_lossy(&out_p.stdout);
    assert!(
        text_p.lines().any(|l| l.starts_with("LENIENT\t")),
        "--lines must emit LENIENT line for DatatypeDefinition punning under --lenient:\n{text_p}"
    );
}

/// Kills M106_23: concurrent-RSS shedding in `race_cb_vs_ht` triggers at 72% of
/// `KM_MAX_MEMORY_GB` when CB and HT race concurrently (`KM_HT_FIRST_S=0`),
/// shedding the secondary arm cleanly.
///
/// Adapted from `a106` for Step A (where `HardMemoryWatchdog` is absent): reads
/// stderr live and stops the process group once the shedding log arrives so the
/// surviving arm does not run unboundedly on the synthetic 220-class benchmark.
#[test]
fn race_cb_vs_ht_sheds_secondary_arm_at_72_percent_limit() {
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    let mut ofn = decls(220, 4, 0, 0);
    ofn.push_str("InverseObjectProperties(:r0 :r1)\nInverseObjectProperties(:r2 :r3)\n");
    for i in 0..210 {
        ofn.push_str(&format!(
            "SubClassOf(:C{i} ObjectSomeValuesFrom(:r0 ObjectUnionOf(:C{} :C{})))\n\
             SubClassOf(:C{i} ObjectAllValuesFrom(:r1 ObjectUnionOf(:C{} :C{})))\n\
             SubClassOf(:C{i} ObjectSomeValuesFrom(:r2 :C{}))\n\
             SubClassOf(:C{i} ObjectAllValuesFrom(:r3 :C{}))\n",
            (i + 1) % 210,
            (i + 2) % 210,
            (i + 3) % 210,
            (i + 4) % 210,
            (i + 5) % 210,
            (i + 6) % 210,
        ));
    }
    ofn.push_str(")\n");

    let tmp = TempPath::new("-a98safe-shed.ofn");
    std::fs::write(tmp.path(), &ofn).expect("write temp ofn");

    let mut cmd = clean_cmd();
    cmd.arg("classify")
        .arg(tmp.path())
        .env("KM_TIMING", "1")
        .env("KM_NO_INPROC_ENGINE", "1")
        .env("KM_NO_INPROC_HT", "1")
        .env("KM_HT_FIRST_S", "0")
        .env("KM_MAX_MEMORY_GB", "0.125")
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let pid = child.id();
    let stderr = child.stderr.take().expect("piped stderr");
    let (tx, rx) = mpsc::channel::<String>();
    let reader_handle = std::thread::spawn(move || {
        for line in BufReader::new(stderr).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });

    let mut seen_lines = Vec::new();
    let mut saw_shed = false;
    let deadline = Instant::now() + Duration::from_secs(30);
    while Instant::now() < deadline {
        let rem = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(rem.min(Duration::from_millis(200))) {
            Ok(line) => {
                if line.contains("KM_TIMING race: combined RSS") && line.contains("shedding ") {
                    saw_shed = true;
                    seen_lines.push(line);
                    break;
                }
                seen_lines.push(line);
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                if child.try_wait().ok().flatten().is_some() {
                    break;
                }
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }

    #[cfg(unix)]
    {
        let _ = Command::new("kill")
            .args(["-KILL", &format!("-{pid}")])
            .status();
    }
    let _ = child.kill();
    let _ = child.wait();
    let _ = reader_handle.join();

    assert!(
        saw_shed,
        "expected concurrent-RSS shedding log in race_cb_vs_ht within 30s, stderr:\n{}",
        seen_lines.join("\n")
    );
}

/// Library / embedded consumer safety: `orchestrate::classify_json` +
/// `write_lines` work cleanly in-process without CLI state.
#[test]
fn library_api_classify_json_works_without_cli_watchdog() {
    let g0: String = (0..17).map(|i| format!(":C{i}")).collect::<Vec<_>>().join(" ");
    let mut ofn = decls(18, 0, 0, 0);
    ofn.push_str(&format!(
        "DisjointClasses({g0})\nSubClassOf(:C17 :C0)\nSubClassOf(:C17 :C1)\n)\n"
    ));
    let tmp = TempPath::new("-a98safe-lib.ofn");
    std::fs::write(tmp.path(), &ofn).unwrap();
    let cfg = kobayashi_marust::orchestrate::Config::from_env();
    let res = kobayashi_marust::orchestrate::classify_json(&cfg, tmp.path())
        .expect("in-process library classify_json");
    let mut buf = Vec::new();
    res.write_lines(&mut buf).expect("write_lines");
    let lines = String::from_utf8(buf).unwrap();
    assert!(lines.contains("CONSISTENT 1\n"));
    assert!(lines.contains("UNSAT\t:C17\n"));
}

// ============================================================================
// Additional Step A linear-internal coverage (`data_range`, `data_abox`,
// `rule_certificate`, `bottom_prepass`, `closed_enumerations`)
// ============================================================================

#[test]
fn data_range_disjoint_oneof_and_data_abox_linear_disjoint_properties() {
    // 1. Pre-indexed DataOneOf disjointness in data_range.rs: two disjoint
    //    large DataOneOf ranges on the same data property make DataSomeValuesFrom unsat.
    let left: String = (0..150)
        .map(|i| format!("\"{i}\"^^xsd:integer"))
        .collect::<Vec<_>>()
        .join(" ");
    let right: String = (150..300)
        .map(|i| format!("\"{i}\"^^xsd:integer"))
        .collect::<Vec<_>>()
        .join(" ");
    let dr_ofn = format!(
        "{HDR}\
         Declaration(Class(:Bad))\n\
         Declaration(DataProperty(:dp))\n\
         DataPropertyRange(:dp DataOneOf({left}))\n\
         DataPropertyRange(:dp DataOneOf({right}))\n\
         SubClassOf(:Bad DataSomeValuesFrom(:dp xsd:integer))\n)\n"
    );
    let v_dr = classify_json_ofn(&dr_ofn, &[], &[]);
    assert_eq!(v_dr["consistent"], true);
    assert!(
        str_set(&v_dr, "unsatisfiable").contains(":Bad"),
        "disjoint DataOneOf ranges must make :Bad unsatisfiable"
    );

    // 2. Linear epoch-marked DisjointDataProperties clash in data_abox.rs.
    let mut da = String::from(HDR);
    da.push_str("Declaration(NamedIndividual(:a))\n");
    for i in 0..25 {
        da.push_str(&format!("Declaration(DataProperty(:dp{i}))\n"));
    }
    let dplist: String = (0..25).map(|i| format!(":dp{i}")).collect::<Vec<_>>().join(" ");
    da.push_str(&format!(
        "DisjointDataProperties({dplist})\n\
         DataPropertyAssertion(:dp0 :a \"42\"^^xsd:integer)\n\
         DataPropertyAssertion(:dp24 :a \"42\"^^xsd:integer)\n)\n"
    ));
    let da_front = kobayashi_marust::frontend::ofn_to_clauses(&da).expect("data_abox clash");
    assert!(
        da_front.abox_inconsistent,
        "data_abox must detect DisjointDataProperties(25) value clash linearly"
    );
    assert_eq!(classify_json_ofn(&da, &[], &[])["consistent"], false);
}

#[test]
fn rule_certificate_linear_groups_detect_exact_one_clash() {
    // Exercises RuleCertificateScan's linear disjoint_class_groups / different_ind_groups.
    let mut ofn = String::from(
        "Prefix(:=<http://example.org/rc#>)\n\
         Prefix(swrl:=<http://www.w3.org/2003/11/swrl#>)\n\
         Ontology(<http://example.org/rc>\n\
         Declaration(Class(:A))\n\
         Declaration(ObjectProperty(:r))\n\
         Declaration(NamedIndividual(:s))\n",
    );
    for i in 0..25 {
        ofn.push_str(&format!("Declaration(NamedIndividual(:t{i}))\n"));
    }
    let inds: String = (0..25).map(|i| format!(":t{i}")).collect::<Vec<_>>().join(" ");
    ofn.push_str(&format!(
        "DifferentIndividuals({inds})\n\
         ClassAssertion(ObjectExactCardinality(1 :r) :s)\n\
         ObjectPropertyAssertion(:r :s :t0)\n\
         ClassAssertion(:A :t24)\n\
         DLSafeRule(Body(ClassAtom(:A Variable(<urn:swrl#y>))) Head(ObjectPropertyAtom(:r :s Variable(<urn:swrl#y>))))\n)\n"
    ));
    assert_eq!(
        classify_json_ofn(&ofn, &[], &[])["consistent"],
        false,
        "rule_certificate must detect exact-1 clash via linear different_ind_groups"
    );
}

// ============================================================================
// Addendum 4 (a108 review) defect regression tests (Defects #1-#4, Finding #5)
// ============================================================================

#[test]
fn defect3_data_one_of_complement_128_and_140_solve_fast() {
    use std::time::{Duration, Instant};
    for n in [128usize, 140] {
        let lits: String = (0..n)
            .map(|i| format!("\"{i}\"^^xsd:integer"))
            .collect::<Vec<_>>()
            .join(" ");
        let ofn = format!(
            "{HDR}\
             Declaration(Class(:C0))\n\
             Declaration(DataProperty(:d0))\n\
             DataPropertyRange(:d0 DataComplementOf(DataOneOf({lits})))\n\
             SubClassOf(:C0 DataSomeValuesFrom(:d0 DataOneOf(\"0\"^^xsd:integer)))\n)\n"
        );
        let t0 = Instant::now();
        let v = classify_json_ofn(&ofn, &[], &[]);
        assert!(
            t0.elapsed() < Duration::from_secs(10),
            "DataComplementOf(DataOneOf({n})) took {:?}",
            t0.elapsed()
        );
        assert_eq!(v["consistent"], true);
        assert!(
            str_set(&v, "unsatisfiable").contains(":C0"),
            "expected :C0 unsatisfiable for N={n}, got {v}"
        );
    }
}

#[test]
fn defect4_km_max_memory_gb_isolated_from_process_memory_limit() {
    let prev = std::env::var_os(kobayashi_marust::mem::MAX_MEMORY_ENV);
    std::env::remove_var(kobayashi_marust::mem::MAX_MEMORY_ENV);
    let base_limit = kobayashi_marust::mem::process_memory_limit_bytes();
    std::env::set_var(kobayashi_marust::mem::MAX_MEMORY_ENV, "0.02");
    let env_limit = kobayashi_marust::mem::process_memory_limit_bytes();
    match prev {
        Some(v) => std::env::set_var(kobayashi_marust::mem::MAX_MEMORY_ENV, v),
        None => std::env::remove_var(kobayashi_marust::mem::MAX_MEMORY_ENV),
    }
    assert_eq!(
        base_limit, env_limit,
        "KM_MAX_MEMORY_GB must not alter process_memory_limit_bytes()"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn finding5_streaming_lines_broken_pipe_and_enospc_consistency() {
    use std::io::Read;
    use std::process::Stdio;

    // Small ontology (output << 8 KiB BufWriter buffer) and large chain (output >> 16 KiB).
    let small_ofn = format!("{HDR}Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B))\n");
    let mut big_ofn = decls(120, 0, 0, 0);
    for i in 0..119 {
        big_ofn.push_str(&format!("SubClassOf(:C{i} :C{})\n", i + 1));
    }
    big_ofn.push_str(")\n");

    for (label, ofn) in [("small", small_ofn.as_str()), ("large", big_ofn.as_str())] {
        let tmp = TempPath::new(&format!("-finding5-{label}.ofn"));
        std::fs::write(tmp.path(), ofn).expect("write ofn");

        // 1. /dev/full (ENOSPC) must fail non-zero regardless of output size.
        let dev_full = std::fs::OpenOptions::new()
            .write(true)
            .open("/dev/full")
            .expect("open /dev/full");
        let out_full = clean_cmd()
            .args(["classify", "--lines"])
            .arg(tmp.path())
            .stdout(Stdio::from(dev_full))
            .output()
            .expect("spawn km /dev/full");
        assert!(
            !out_full.status.success(),
            "finding5 ({label}): --lines must exit non-zero on /dev/full"
        );

        // 2. Closed downstream pipe (BrokenPipe, e.g. `| head -n 1`) must exit 0 silently.
        let mut child = clean_cmd()
            .args(["classify", "--lines"])
            .arg(tmp.path())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn km broken pipe");
        let mut stdout = child.stdout.take().expect("piped stdout");
        let mut first = [0u8; 16];
        let _ = stdout.read(&mut first);
        drop(stdout);
        let out_pipe = child.wait_with_output().expect("wait km broken pipe");
        assert!(
            out_pipe.status.success(),
            "finding5 ({label}): --lines on BrokenPipe must exit 0, got rc={:?} stderr={}",
            out_pipe.status.code(),
            String::from_utf8_lossy(&out_pipe.stderr)
        );
        assert!(
            out_pipe.stderr.is_empty(),
            "finding5 ({label}): --lines on BrokenPipe must be silent, got stderr={}",
            String::from_utf8_lossy(&out_pipe.stderr)
        );
    }
}

#[test]
fn defect1_and_2_cb_shed_and_cancel_finishes_fast_without_hang() {
    use std::time::{Duration, Instant};

    // Acyclic non-EL ontology (inverse + disjunction) that solves quickly in
    // both CB and HT (~0.1s) while exceeding KM_MAX_MEMORY_GB=0.01 (7.2 MiB)
    // when racing concurrently under KM_HT_FIRST_S=0 KM_NO_INPROC_ENGINE=1.
    // Repeated runs stress the cancel/spawn window and verify zero hang and
    // exact answer parity with baseline.
    let mut ofn = decls(250, 2, 0, 0);
    ofn.push_str("InverseObjectProperties(:r0 :r1)\n");
    for i in 0..240 {
        ofn.push_str(&format!(
            "SubClassOf(:C{i} ObjectSomeValuesFrom(:r0 :C{}))\n\
             SubClassOf(:C{i} :C{})\n",
            i + 1,
            i + 2,
        ));
    }
    ofn.push_str(
        "SubClassOf(:C0 ObjectUnionOf(:C245 :C246))\n\
         SubClassOf(:C245 :C247)\n\
         SubClassOf(:C246 :C247)\n\
         SubClassOf(:C10 ObjectAllValuesFrom(:r1 :C248))\n)\n",
    );
    let baseline = classify_json_ofn(&ofn, &[], &[]);

    let tmp = TempPath::new("-defect12-shed.ofn");
    std::fs::write(tmp.path(), &ofn).expect("write ofn");
    for run in 0..8 {
        let t0 = Instant::now();
        let out = clean_cmd()
            .arg("classify")
            .arg(tmp.path())
            .env("KM_HT_FIRST_S", "0")
            .env("KM_NO_INPROC_ENGINE", "1")
            .env("KM_MAX_MEMORY_GB", "0.01")
            .output()
            .expect("spawn km");
        assert!(
            t0.elapsed() < Duration::from_secs(15),
            "run {run}: hung for {:?} under CB shedding",
            t0.elapsed()
        );
        assert!(
            out.status.success(),
            "run {run}: failed rc={:?} stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let parsed: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("valid JSON");
        assert_eq!(parsed, baseline, "run {run}: answer mismatch vs baseline");
    }
}
