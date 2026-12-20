//! Independent adversarial review regression tests for release 2.1.1 F7 (agent a79).
//!
//! Covers commit `2b3d6763d` (base `49087be6a`):
//! 1. **Blocker 1 (`i128::MIN` unparseable integral cell synthesis)**:
//!    `integral_cell_covers_checked` (`datatypes.rs:4718-4731`) checks `hi.checked_add(1)`
//!    at `+i128::MAX` (fail-closed `rc=3`), but `cut.checked_sub(1)` succeeds at
//!    `cut == -i128::MAX` (`-170141183460469231731687303715884105727`), producing
//!    `Some(i128::MIN)`. `integral_cell_name(None, Some(i128::MIN))` emits an
//!    unparseable `xsd:maxInclusive "-170141183460469231731687303715884105728"^^xsd:integer`
//!    after `vocabulary::expand` has already run, so `datatype_relation_clauses_prepared`
//!    silently drops all relations for that cell and publishes wrong `rc=0` answers
//!    (wrong consistency, missed unsatisfiability, missed subsumption, missed `--realize` type).
//!    The Blocker 1 tests enforce the OWL 2 sound-or-fail-closed contract (`rc=3` OR exact
//!    OWL 2 answer with `dropped=0`): they FAIL on `2b3d6763d` and PASS once fixed.
//! 2. **Mutation-gap killers** (all pass on `2b3d6763d` and kill the 5 mutants that survived
//!    the author's test suite: `M_F7_04`, `M_F7_06`, `M_F7_12`, `M_F7_16`, and `M_F2_06`).
//! 3. **Adversarial soundness & boundary checks** across numeric-tower strata, IEEE floats,
//!    `DataOneOf` lexical aliases, and `DisjointDataProperties` subproperty exhaustion.

use kobayashi_marust::frontend::clauses::Atom;
use kobayashi_marust::frontend::datatypes::{datatype_relation_clauses, datatype_relations_decidable};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

const HDR: &str = "\
Prefix(:=<http://example.org/a79#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a79/review>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:D))
  Declaration(Class(:S))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:q))
  Declaration(DataProperty(:r1))
  Declaration(DataProperty(:r2))
  Declaration(DataProperty(:s))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
";

fn wrap(body: &str) -> String {
    format!("{HDR}{body}\n)\n")
}

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn km_binary() -> String {
    std::env::var("KM_TEST_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_km").to_string())
}

fn run_km(name: &str, ofn: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let dir = std::env::temp_dir().join(format!("km-rel211-a79-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}.ofn"));
    std::fs::write(&path, ofn).expect("write test ontology");

    let bin = km_binary();
    let mut cmd = Command::new(&bin);
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(&key);
        }
    }
    cmd.arg("classify")
        .args(extra_args)
        .arg(&path)
        .env("KM_THREADS", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if !extra_args.contains(&"--realize") {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        match child.try_wait().expect("poll km classify") {
            Some(_) => break,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("km classify on `{name}` exceeded 30s");
            }
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    }
    let out = child.wait_with_output().expect("collect km output");
    let _ = std::fs::remove_file(&path);
    out
}

fn parse_ans(out: &Output, name: &str) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse JSON");
    assert_eq!(v["dropped"].as_u64().unwrap_or(0), 0, "{name} dropped axioms");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    if !consistent {
        return (false, BTreeSet::new(), BTreeSet::new());
    }
    let unsat: BTreeSet<String> = v["unsatisfiable"]
        .as_array()
        .expect("unsatisfiable array")
        .iter()
        .filter_map(|x| x.as_str())
        .filter(|&c| !is_top_or_bot(c))
        .map(String::from)
        .collect();
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut nodes: HashSet<String> = HashSet::new();
    for pair in v["subsumptions"].as_array().expect("subsumptions array") {
        let a = pair[0].as_str().expect("sub");
        let b = pair[1].as_str().expect("sup");
        if a == b || is_top_or_bot(a) || is_top_or_bot(b) || unsat.contains(a) || unsat.contains(b)
        {
            continue;
        }
        adj.entry(a.to_string()).or_default().push(b.to_string());
        nodes.insert(a.to_string());
        nodes.insert(b.to_string());
    }
    let mut closed = BTreeSet::new();
    for start in &nodes {
        let mut seen = HashSet::new();
        let mut stack = vec![start.as_str()];
        seen.insert(start.as_str());
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(cur) {
                for nxt in nexts {
                    if seen.insert(nxt.as_str()) {
                        stack.push(nxt.as_str());
                    }
                }
            }
        }
        seen.remove(start.as_str());
        for sup in seen {
            closed.insert((start.clone(), sup.to_string()));
        }
    }
    (true, unsat, closed)
}

fn parse_types(out: &Output, name: &str) -> (bool, BTreeSet<(String, String)>) {
    assert!(
        out.status.success(),
        "{name} failed (status={:?}):\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse JSON");
    assert_eq!(v["dropped"].as_u64().unwrap_or(0), 0, "{name} dropped axioms");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    if !consistent {
        return (false, BTreeSet::new());
    }
    let mut types = BTreeSet::new();
    if let Some(arr) = v["types"].as_array() {
        for pair in arr {
            if let (Some(ind), Some(cls)) = (pair[0].as_str(), pair[1].as_str()) {
                if !is_top_or_bot(cls) {
                    types.insert((ind.to_string(), cls.to_string()));
                }
            }
        }
    }
    (true, types)
}

// ---------------------------------------------------------------------------
// 1. Blocker 1 witnesses: cut == -i128::MAX synthesizes unparseable i128::MIN
//    integral cell -> silent wrong rc=0 answers (FAILS on 2b3d6763d).
// ---------------------------------------------------------------------------

#[test]
fn blocker1_b03_neg_i128max_cut_inconsistent_must_not_publish_consistent() {
    // M = -i128::MAX = -170141183460469231731687303715884105727.
    // :a : :A forces a p-value y <= M+20, y not in [M, M+20] (so y <= M-1 < M+10),
    // contradicting not (y <= M+10). Semantically INCONSISTENT.
    let m: i128 = -i128::MAX;
    let m10 = m + 10;
    let m20 = m + 20;
    let ofn = wrap(&format!(
        r#"
  ClassAssertion(:A :a)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
"#
    ));
    for &(mode, args) in &[
        ("strict", &[][..]),
        ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
        ("realize", &["--realize"][..]),
    ] {
        let out = run_km(&format!("b03_{mode}"), &ofn, args, &[("KM_ROUTE", "auto")]);
        if out.status.code() != Some(3) {
            let (cons, _, _) = parse_ans(&out, &format!("b03_{mode}"));
            assert!(
                !cons,
                "Blocker 1 (B03, {mode}): ontology is inconsistent; KM must either fail closed (rc=3) or report consistent=false, got rc=0 consistent=true"
            );
        }
    }
}

#[test]
fn blocker1_b02_b05_neg_i128max_cut_unsat_must_not_publish_sat() {
    let m: i128 = -i128::MAX;
    let m10 = m + 10;
    let m20 = m + 20;
    let b02 = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
"#
    ));
    let b05 = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxExclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxExclusive "{m20}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxExclusive "{m10}"^^xsd:integer))))
"#
    ));
    for &(tag, ofn) in &[("b02", &b02), ("b05", &b05)] {
        for &route in &["auto", "cb_plain1", "nominals"] {
            let label = format!("{tag}_{route}");
            let out = run_km(&label, ofn, &[], &[("KM_ROUTE", route)]);
            if out.status.code() != Some(3) {
                let (cons, unsat, _) = parse_ans(&out, &label);
                assert!(
                    cons && unsat.contains(":A"),
                    "Blocker 1 ({label}): :A is unsatisfiable; KM must fail closed (rc=3) or report :A unsat, got cons={cons} unsat={unsat:?}"
                );
            }
        }
    }
}

#[test]
fn blocker1_b01_neg_i128max_cut_subsumption_and_realization_must_not_be_incomplete() {
    // :A forces y <= M+20 and y not in [M, M+20], hence y <= M-1 <= M+10, so :A <= :D and :a : :D.
    let m: i128 = -i128::MAX;
    let m10 = m + 10;
    let m20 = m + 20;
    let ofn = wrap(&format!(
        r#"
  ClassAssertion(:A :a)
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m}"^^xsd:integer xsd:maxInclusive "{m20}"^^xsd:integer))))
  EquivalentClasses(:D DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer)))
"#
    ));
    let cls = run_km("b01_cls", &ofn, &[], &[("KM_ROUTE", "auto")]);
    if cls.status.code() != Some(3) {
        let (cons, unsat, subs) = parse_ans(&cls, "b01_cls");
        assert!(
            cons && unsat.is_empty() && subs.contains(&(":A".to_string(), ":D".to_string())),
            "Blocker 1 (B01 classify): missing :A <= :D (must fail closed rc=3 or entail :A <= :D); got cons={cons} unsat={unsat:?} subs={subs:?}"
        );
    }
    let real = run_km("b01_real", &ofn, &["--realize"], &[("KM_ROUTE", "auto")]);
    if real.status.code() != Some(3) {
        let (cons, types) = parse_types(&real, "b01_real");
        assert!(
            cons && types.contains(&(":a".to_string(), ":D".to_string())),
            "Blocker 1 (B01 realize): missing type (:a, :D) (must fail closed rc=3 or entail (:a, :D)); got cons={cons} types={types:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// 2. Mutation-gap killers (all PASS on 2b3d6763d and kill M_F7_04, M_F7_06,
//    M_F7_12, M_F7_16, and M_F2_06).
// ---------------------------------------------------------------------------

#[test]
fn f7_disjoint_top_vs_empty_integral_emits_disjointness_kills_mf7_04() {
    // `__dt__Literal` sorts lexicographically before `__dt__c__DatatypeRestriction(...)`,
    // so `range_disjoint(DRange::Top, empty_integral)` hits the `d2` empty-DecimalInterval guard.
    let top = "__dt__Literal".to_string();
    let empty_int =
        "__dt__c__DatatypeRestriction(xsd:integer xsd:minExclusive \"5\"^^xsd:integer xsd:maxExclusive \"6\"^^xsd:integer)"
            .to_string();
    assert!(top < empty_int);
    let names: BTreeSet<String> = [top.clone(), empty_int.clone()].into_iter().collect();
    let clauses = datatype_relation_clauses(&names, 8);
    let has_disj = clauses.iter().any(|c| {
        c.head.is_empty()
            && c.body.len() == 2
            && c.body.iter().any(|a| matches!(a, Atom::Concept(n, _) if n == &top))
            && c.body.iter().any(|a| matches!(a, Atom::Concept(n, _) if n == &empty_int))
    });
    assert!(
        has_disj,
        "range_disjoint(rdfs:Literal, integer(5,6)) must emit pairwise disjointness (kills M_F7_04)"
    );
}

#[test]
fn f7_unbounded_gt_i128max_relations_are_decided_kills_mf7_06() {
    // `integer(minExclusive i128::MAX)` is unbounded above (`hi = None`): without the
    // `self.lo.is_none() || self.hi.is_none()` fast path in `DecimalInterval::is_empty`,
    // `i128::MAX.checked_add(1)` returns `None`, leaving `disjoint` with `xsd:positiveInteger`
    // undecided.
    let gt_max = format!(
        "__dt__c__DatatypeRestriction(xsd:integer xsd:minExclusive \"{}\"^^xsd:integer)",
        i128::MAX
    );
    let names: BTreeSet<String> = [gt_max, "__dt__positiveInteger".to_string()]
        .into_iter()
        .collect();
    datatype_relations_decidable(&names)
        .expect("unbounded integer(> i128::MAX) vs positiveInteger must be decided (kills M_F7_06)");
}

#[test]
fn f7_pos_i128max_integral_cell_overflow_fails_closed_kills_mf7_12() {
    // Uses `+i128::MAX`, which parses cleanly in `parse_decimal` (so `vocabulary.undecided`
    // is empty) and exercises BOTH overflow checks inside `integral_cell_covers_checked`:
    //   (a) `minExclusive +i128::MAX` -> `integral_interval` returns `None` (Block 1, M_F7_12);
    //   (b) `maxInclusive +i128::MAX` -> `hi.checked_add(1)` returns `None` (Block 2).
    // Author's `fail_closed_overflow` used `10^39` which failed earlier in `parse_decimal`.
    let m: i128 = i128::MAX;
    let m20 = m - 20;
    let m15 = m - 15;
    let m10 = m - 10;
    let b04_block1 = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m20}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m20}"^^xsd:integer xsd:maxInclusive "{m}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minExclusive "{m}"^^xsd:integer))))
"#
    ));
    let b04_block2 = wrap(&format!(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m20}"^^xsd:integer xsd:maxInclusive "{m}"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m20}"^^xsd:integer xsd:maxInclusive "{m10}"^^xsd:integer))))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "{m15}"^^xsd:integer))))
"#
    ));
    for &(tag, ofn) in &[("b04_blk1", &b04_block1), ("b04_blk2", &b04_block2)] {
        for &(mode, args) in &[
            ("strict", &[][..]),
            ("lenient", &["--lenient", "--unknown-datatypes=free"][..]),
        ] {
            let label = format!("{tag}_{mode}");
            let out = run_km(&label, ofn, args, &[("KM_ROUTE", "auto")]);
            if out.status.code() != Some(3) {
                let (cons, unsat, _) = parse_ans(&out, &label);
                assert!(
                    cons && unsat.contains(":A"),
                    "{label} (+i128::MAX overflow) must fail closed (rc=3) or prove :A unsat (kills M_F7_12), got cons={cons} unsat={unsat:?}"
                );
            }
        }
    }
}

#[test]
fn f7_disjoint_data_cover_only_sensitive_oneof_defers_ht_bridge_kills_mf7_16_and_mf2_06() {
    // Exact witness exercising `group_finite_vals` retention under `DisjointDataProperties`
    // when `cover_only` drops `1..8` from `literals`:
    // - `:S <= exists :s integer[1,8]` gives `integer[1,8]` an exact enumerated cover, putting
    //   `"1".."8"` (not directly mentioned/sensitive as individual tokens) into `cover_only`.
    // - `:A <= exists :p integer[1,20]` & `:A <= not exists :p DataOneOf("1".."8")` makes
    //   `DataOneOf("1".."8")` body-sensitive (`group_finite_vals` contains `1..8`).
    // - `:B <= exists :q xsd:string` + 8 string `DataHasValue`s on `:q` raise `bound` to 12
    //   (`required = 14`) while keeping numeric `distinct_literals = 8` and `data_count_bound = 11`
    //   (`8 + 11 = 19 < 20`, so `integer[1,20]` stays uncovered).
    // Without `group_finite_vals` in `group_literals`, `free = 20 >= 14` (wrongly admits);
    // with it, `free = 20 - 8 = 12 < 14` -> `ht_bridge` defers (exit 3).
    let mut body = String::from(
        r#"
  DisjointDataProperties(:p :q)
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "20"^^xsd:integer))
  DataPropertyRange(:q xsd:string)
  SubClassOf(:S DataSomeValuesFrom(:s DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "8"^^xsd:integer)))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "20"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer "4"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer))))
  SubClassOf(:B DataSomeValuesFrom(:q xsd:string))
"#,
    );
    for i in 1..=8 {
        body.push_str(&format!(
            "  SubClassOf(:B DataHasValue(:q \"s{i}\"^^xsd:string))\n"
        ));
    }
    let ofn = wrap(&body);
    let br = run_km("b10_coveronly_htb", &ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
    assert_eq!(
        br.status.code(),
        Some(3),
        "cover_only + sensitive DataOneOf under DisjointDataProperties must defer in ht_bridge (kills M_F7_16 and M_F2_06); stderr:\n{}",
        String::from_utf8_lossy(&br.stderr)
    );
    let auto = run_km("b10_coveronly_auto", &ofn, &[], &[("KM_ROUTE", "auto")]);
    let (cons, unsat, _) = parse_ans(&auto, "b10_coveronly_auto");
    assert!(cons && unsat.is_empty(), "ontology is satisfiable; got cons={cons} unsat={unsat:?}");
}

// ---------------------------------------------------------------------------
// 3. Adversarial soundness & completeness checks across F7 surface area
// ---------------------------------------------------------------------------

#[test]
fn f7_disjoint_subproperty_oneof_exhaustion_and_numeric_tower_soundness() {
    // 1. DisjointDataProperties(:p :r1 :r2), all subproperties of :q, each in integer[1,10],
    //    with DataAllValuesFrom(:q DataComplementOf(DataOneOf(1..8))): only {9, 10} remain
    //    for 3 mutually disjoint properties -> :A unsat!
    let ofn_disj = wrap(
        r#"
  DisjointDataProperties(:p :r1 :r2)
  SubDataPropertyOf(:p :q)
  SubDataPropertyOf(:r1 :q)
  SubDataPropertyOf(:r2 :q)
  SubClassOf(:S DataSomeValuesFrom(:s DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "8"^^xsd:integer)))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer)))
  SubClassOf(:A DataSomeValuesFrom(:r1 DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer)))
  SubClassOf(:A DataSomeValuesFrom(:r2 DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer)))
  SubClassOf(:A DataAllValuesFrom(:q DataComplementOf(DataOneOf("1"^^xsd:integer "2"^^xsd:integer "3"^^xsd:integer "4"^^xsd:integer "5"^^xsd:integer "6"^^xsd:integer "7"^^xsd:integer "8"^^xsd:integer))))
"#,
    );
    let out = run_km("b08_disj_subprop", &ofn_disj, &[], &[("KM_ROUTE", "auto")]);
    let (cons, unsat, _) = parse_ans(&out, "b08_disj_subprop");
    assert!(cons && unsat.contains(":A"), "expected :A unsat, got {unsat:?}");

    // 2. Cross-partition DataOneOf ("1"^^integer, "1.0"^^decimal, "1"^^float):
    //    xsd:float is disjoint from xsd:decimal/xsd:integer, so integer[1,9] minus
    //    {"1"^^float.."9"^^float} leaves ALL 9 integers -> :A MUST stay satisfiable!
    let ofn_flt_oneof = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "9"^^xsd:integer)))
  SubClassOf(:A ObjectComplementOf(DataSomeValuesFrom(:p DataOneOf("1"^^xsd:float "2"^^xsd:float "3"^^xsd:float "4"^^xsd:float "5"^^xsd:float "6"^^xsd:float "7"^^xsd:float "8"^^xsd:float "9"^^xsd:float))))
"#,
    );
    let out_f = run_km("flt_oneof_disj", &ofn_flt_oneof, &[], &[("KM_ROUTE", "auto")]);
    let (cons_f, unsat_f, _) = parse_ans(&out_f, "flt_oneof_disj");
    assert!(cons_f && !unsat_f.contains(":A"), "float literals cannot exhaust integer[1,9], got {unsat_f:?}");

    // 3. owl:rational vs xsd:decimal vs xsd:integer:
    //    1/3 is in owl:rational[1/3, 2/3] but not in xsd:decimal, so :A (owl:rational[1/3,2/3] \ decimal)
    //    is SATISFIABLE, while :B (xsd:integer ∩ owl:rational[1/3,2/3]) is UNSATISFIABLE.
    let ofn_rat = wrap(
        r#"
  SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(DatatypeRestriction(owl:rational xsd:minInclusive "1/3"^^owl:rational xsd:maxInclusive "2/3"^^owl:rational) DataComplementOf(xsd:decimal))))
  SubClassOf(:B DataSomeValuesFrom(:q DataIntersectionOf(xsd:integer DatatypeRestriction(owl:rational xsd:minInclusive "1/3"^^owl:rational xsd:maxInclusive "2/3"^^owl:rational))))
"#,
    );
    let out_r = run_km("rat_vs_dec_int", &ofn_rat, &[], &[("KM_ROUTE", "auto")]);
    let (cons_r, unsat_r, _) = parse_ans(&out_r, "rat_vs_dec_int");
    assert!(
        cons_r && !unsat_r.contains(":A") && unsat_r.contains(":B"),
        "expected :A sat and :B unsat, got {unsat_r:?}"
    );
}
