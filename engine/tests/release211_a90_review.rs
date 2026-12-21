//! Third-round adversarial review witnesses, edge-case coverage, and
//! mutant-killing tests for release 2.1.1 F18 repair (`e53922cbf` +
//! `e98d011b8` atop `b074953e9` / `c96e0a313`) (agent a90).
//!
//! All tests pass on `e98d011b8` in both release and debug-assertions +
//! overflow-checks builds and cover:
//! 1. Soundness attack vectors against `DataNodeAudit::UnconditionallyInconsistent`
//!    and `DatatypeBridgeGate::UnconditionallyInconsistent`:
//!    - local / sub-domain reflexivity (`C <= HasSelf(r)`, `not C <= HasSelf(r)`,
//!      `Thing <= C or HasSelf(r)`), reserved class local name `:__data__`;
//!    - wrong-direction role hierarchy / inverse contrasts (`sub <= refl` +
//!      `Asymmetric(sub)` / `Disjoint(sub, refl)`), duplicate disjoint operands
//!      (`Disjoint(r, r)`), disjoint with only one reflexive role, top/bottom roles;
//!    - zero-individual vs named-individual DL-safe rules (`F09_guarded_clashes_0007`)
//!      and concept-guarded clashes;
//!    - non-simple transitive / chain / `owl:topObjectProperty` roles in strict
//!      mode (`rc=2`) vs `--lenient` mode (non-simple axiom dropped -> consistent);
//!    - punned ObjectProperty / DataProperty in strict mode (`rc=2`) vs
//!      `--lenient` mode (minority-kind dropped -> consistent);
//!    - chain-derived inverse-super-role clash (`F01_chain_refl_0100`: `ht_bridge`
//!      fail-closed, `auto` exact `consistent=false`);
//!    - strict `rc=2` / `Import` `rc=3` boundary preservation and annotations-only
//!      / declarations-only ontologies;
//!    - exact JSON output-field parity (`consistent`, `unsatisfiable`, `subsumptions`,
//!      `types`, `data_values`, `same_individuals`, `approximate`) between the
//!      `UnconditionallyInconsistent` fast path (`ht_bridge`) and the CB slow path
//!      across classify, `--realize`, `--realize --values` (strict & lenient), plus
//!      `KM_GROUND_RULE_COMPILED` zero-rules mode.
//! 2. Closing all 6 non-equivalent surviving mutants from the third-round
//!    28-mutant campaign (`M34..M61`):
//!    - `M50_uncond_disjoint_only_left_simple`
//!    - `M53_uncond_disjoint_early_return`
//!    - `M54_uncond_irrefl_early_return`
//!    - `M55_uncond_drop_ht_cert_defer`
//!    - `M56_uncond_drop_export_model_store`
//!    - `M60_bridge_lowering_drop_sort_rel_mode`

use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::Write;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use kobayashi_marust::frontend::syntax::{Concept as SourceConcept, Role as SourceRole};
use kobayashi_marust::json_io::{NominalIndividualMeta, SourceAxiomKind, SourceAxiomMeta};
use kobayashi_marust::konclude_ht::bridge::bridged_classify;
use kobayashi_marust::orchestrate::cb_to_ht::{HAtom, HtClause, TInput};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

static SEQ: AtomicU64 = AtomicU64::new(0);

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify_env(
    name: &str,
    ofn: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    timeout_secs: u64,
) -> Output {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("km-rel211-a90-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    let path = dir.join(format!("{name}-{seq}.ofn"));
    let out_path = dir.join(format!("{name}-{seq}.out"));
    let err_path = dir.join(format!("{name}-{seq}.err"));
    std::fs::write(&path, ofn).expect("write test ontology");
    let out_file = std::fs::File::create(&out_path).expect("create stdout temp file");
    let err_file = std::fs::File::create(&err_path).expect("create stderr temp file");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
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
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file));
    let has_realize_flag = extra_args
        .iter()
        .any(|a| matches!(*a, "--realize" | "--values" | "--data-properties" | "--properties"));
    if !has_realize_flag {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }

    let mut child = cmd.spawn().expect("spawn km classify");
    let deadline = Instant::now() + Duration::from_secs(timeout_secs);
    let status = loop {
        match child.try_wait().expect("poll km classify") {
            Some(status) => break status,
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = std::fs::remove_file(&path);
                let _ = std::fs::remove_file(&out_path);
                let _ = std::fs::remove_file(&err_path);
                panic!("km classify on `{name}` exceeded {timeout_secs}s");
            }
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    };
    let stdout = std::fs::read(&out_path).unwrap_or_default();
    let stderr = std::fs::read(&err_path).unwrap_or_default();
    let _ = std::fs::remove_file(&path);
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    Output {
        status,
        stdout,
        stderr,
    }
}

fn parse_closure(stdout: &[u8]) -> (bool, BTreeSet<String>, BTreeSet<(String, String)>) {
    let v: serde_json::Value = serde_json::from_slice(stdout).expect("parse km JSON output");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    let unsat: BTreeSet<String> = v["unsatisfiable"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(str::to_owned))
                .filter(|c| !is_top_or_bot(c))
                .collect()
        })
        .unwrap_or_default();
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut nodes: HashSet<String> = HashSet::new();
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            if let Some(items) = pair.as_array() {
                if items.len() == 2 {
                    if let (Some(a), Some(b)) = (items[0].as_str(), items[1].as_str()) {
                        if !is_top_or_bot(a)
                            && !is_top_or_bot(b)
                            && a != b
                            && !unsat.contains(a)
                            && !unsat.contains(b)
                        {
                            adj.entry(a.to_owned()).or_default().push(b.to_owned());
                            nodes.insert(a.to_owned());
                            nodes.insert(b.to_owned());
                        }
                    }
                }
            }
        }
    } else if let Some(obj) = v["subsumptions"].as_object() {
        for (a, bs) in obj {
            if let Some(arr) = bs.as_array() {
                for b in arr.iter().filter_map(|x| x.as_str()) {
                    if !is_top_or_bot(a)
                        && !is_top_or_bot(b)
                        && a != b
                        && !unsat.contains(a)
                        && !unsat.contains(b)
                    {
                        adj.entry(a.to_owned()).or_default().push(b.to_owned());
                        nodes.insert(a.to_owned());
                        nodes.insert(b.to_owned());
                    }
                }
            }
        }
    }
    let mut closure = BTreeSet::new();
    for start in &nodes {
        let mut seen = HashSet::new();
        let mut stack = vec![start.clone()];
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(&cur) {
                for nxt in nexts {
                    if seen.insert(nxt.clone()) {
                        if nxt != start {
                            closure.insert((start.clone(), nxt.clone()));
                        }
                        stack.push(nxt.clone());
                    }
                }
            }
        }
    }
    (consistent, unsat, closure)
}

fn exact_atomic_datatype_fixture() -> TInput {
    use SourceConcept as C;
    use SourceRole as R;

    let sub = |left: C, right: C| SourceAxiomMeta {
        kind: SourceAxiomKind::SubClass,
        left,
        right,
    };
    let concepts: Vec<String> = vec![
        "A".into(),
        "Q_guard".into(),
        "__dt__boolean".into(),
        "__dt__val__\"true\"^^xsd:boolean".into(),
        "__dt__val__\"false\"^^xsd:boolean".into(),
        "__dt__integer".into(),
        "__dt__val__\"23\"^^xsd:integer".into(),
        "__dt__val__\"46\"^^xsd:integer".into(),
        "__dt__string".into(),
        "__dt__val__\"McNeal\"^^xsd:string".into(),
        "__dt__val__\"Tisell_Salander\"^^xsd:string".into(),
        "__dt__float".into(),
    ];
    let roles = vec![
        "bool_value".into(),
        "integer_value".into(),
        "view".into(),
        "pressure_mmHg".into(),
        "slot_synonym".into(),
        "object_role".into(),
    ];
    let values = [3usize, 4, 6, 7, 9, 10];
    let mut clauses = Vec::new();
    for &value in &values {
        clauses.push(HtClause {
            body: vec![
                HAtom::Concept {
                    neg: false,
                    c: value,
                    t: 0,
                },
                HAtom::Concept {
                    neg: false,
                    c: value,
                    t: 1,
                },
            ],
            head: vec![HAtom::Eq { s: 0, t: 1 }],
        });
    }
    for (position, &left) in values.iter().enumerate() {
        for &right in values.iter().skip(position + 1) {
            clauses.push(HtClause {
                body: vec![
                    HAtom::Concept {
                        neg: false,
                        c: left,
                        t: 0,
                    },
                    HAtom::Concept {
                        neg: false,
                        c: right,
                        t: 0,
                    },
                ],
                head: vec![],
            });
        }
    }
    for (value, range) in [(3, 2), (4, 2), (6, 5), (7, 5), (9, 8), (10, 8)] {
        clauses.push(HtClause {
            body: vec![HAtom::Concept {
                neg: false,
                c: value,
                t: 0,
            }],
            head: vec![HAtom::Concept {
                neg: false,
                c: range,
                t: 0,
            }],
        });
    }
    clauses.push(HtClause {
        body: vec![HAtom::Concept {
            neg: false,
            c: 2,
            t: 0,
        }],
        head: vec![
            HAtom::Concept {
                neg: false,
                c: 3,
                t: 0,
            },
            HAtom::Concept {
                neg: false,
                c: 4,
                t: 0,
            },
        ],
    });
    let source_axioms = vec![
        sub(
            C::Name("A".into()),
            C::Exists(
                R::Name("bool_value".into()),
                Box::new(C::Name(concepts[3].clone())),
            ),
        ),
        sub(
            C::Name("A".into()),
            C::Exists(
                R::Name("integer_value".into()),
                Box::new(C::Name(concepts[6].clone())),
            ),
        ),
        sub(
            C::Name("A".into()),
            C::Exists(R::Name("view".into()), Box::new(C::Name(concepts[9].clone()))),
        ),
        sub(
            C::Name("A".into()),
            C::Exists(
                R::Name("pressure_mmHg".into()),
                Box::new(C::Name(concepts[11].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("bool_value".into()),
                Box::new(C::Name(concepts[2].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("integer_value".into()),
                Box::new(C::Name(concepts[5].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("slot_synonym".into()),
                Box::new(C::Name(concepts[8].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(
                R::Name("pressure_mmHg".into()),
                Box::new(C::Name(concepts[11].clone())),
            ),
        ),
        sub(
            C::Top,
            C::Forall(R::Name("object_role".into()), Box::new(C::Name("A".into()))),
        ),
    ];
    TInput {
        concepts,
        roles,
        clauses,
        queries: vec![0],
        source_axioms,
        ..Default::default()
    }
}

/// Consistent traps that MUST NEVER trigger `UnconditionallyInconsistent` or
/// falsely make unrelated classes unsatisfiable.
#[test]
fn f18_r3_consistent_traps_never_falsely_inconsistent() {
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "local_hasself_asym",
            r#"Declaration(Class(:Loc)) Declaration(Class(:B))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               SubClassOf(:Loc ObjectHasSelf(:r))
               AsymmetricObjectProperty(:r)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
               ClassAssertion(:B :a)"#,
            &["Loc"],
        ),
        (
            "comp_local_hasself_asym",
            r#"Declaration(Class(:Loc)) Declaration(Class(:B))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               SubClassOf(ObjectComplementOf(:Loc) ObjectHasSelf(:r))
               AsymmetricObjectProperty(:r)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
               ClassAssertion(:B :a)"#,
            &[],
        ),
        (
            "reserved_data_class_local_hasself",
            r#"Declaration(Class(:__data__)) Declaration(Class(:B))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               SubClassOf(ObjectComplementOf(:__data__) ObjectHasSelf(:r))
               AsymmetricObjectProperty(:r)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
               ClassAssertion(:__data__ :a)"#,
            &[],
        ),
        (
            "wrong_dir_sub_and_inv_sub_asym",
            r#"Declaration(Class(:B))
               Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
               Declaration(ObjectProperty(:t)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:r)
               SubObjectPropertyOf(:s :r)
               SubObjectPropertyOf(ObjectInverseOf(:t) :r)
               AsymmetricObjectProperty(:s)
               IrreflexiveObjectProperty(:t)
               DisjointObjectProperties(:s :r)
               DataPropertyRange(:dp xsd:int)
               DataPropertyAssertion(:dp :a "7"^^xsd:int)"#,
            &[],
        ),
        (
            "disjoint_dup_self_and_bottom_and_top",
            r#"Declaration(Class(:B))
               Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
               Declaration(DataProperty(:dp)) Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:r)
               ReflexiveObjectProperty(owl:topObjectProperty)
               DisjointObjectProperties(:r :r)
               DisjointObjectProperties(:r :s)
               DisjointObjectProperties(:r owl:bottomObjectProperty)
               AsymmetricObjectProperty(owl:bottomObjectProperty)
               IrreflexiveObjectProperty(owl:bottomObjectProperty)
               DataPropertyRange(:dp xsd:string)
               DataPropertyAssertion(:dp :a "ok"^^xsd:string)"#,
            &[],
        ),
        (
            "concept_guarded_clash_only_unsat_guard",
            r#"Declaration(Class(:A)) Declaration(Class(:B))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:r)
               SubClassOf(:A ObjectComplementOf(ObjectHasSelf(:r)))
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
               ClassAssertion(:B :a)"#,
            &["A"],
        ),
    ];

    for &(tag, body, expected_unsat_locals) in cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/a90_{tag}#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a90_{tag}>\n  {body}\n)\n"
        );
        let expected_unsat: BTreeSet<String> = expected_unsat_locals
            .iter()
            .map(|l| format!(":{l}"))
            .collect();
        for (mtag, args, env) in [
            ("auto_str", &[][..], &[][..]),
            ("auto_len", &["--lenient", "--unknown-datatypes=free"][..], &[][..]),
            ("real_vals", &["--realize", "--values"][..], &[][..]),
            ("ht_bridge", &[][..], &[("KM_ROUTE", "ht_bridge")][..]),
        ] {
            let out = run_km_classify_env(&format!("{tag}_{mtag}"), &ofn, args, env, 30);
            if mtag == "ht_bridge" && !out.status.success() {
                // Deferring ht_bridge (rc=3) is permitted; only a wrong answer is forbidden.
                assert_eq!(out.status.code(), Some(3), "{tag} ht_bridge unexpected rc");
                continue;
            }
            assert!(
                out.status.success(),
                "{tag} {mtag} failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let (cons, unsat, _) = parse_closure(&out.stdout);
            assert!(cons, "{tag} {mtag} falsely reported consistent=false");
            assert_eq!(unsat, expected_unsat, "{tag} {mtag} unsat mismatch");
        }
    }
}

/// Zero-individual DL-safe rules have no groundings and are vacuously satisfied;
/// with a named individual, `Reflexive(:r)` + `r(?x,?x) -> bot` is inconsistent
/// (`F09_guarded_clashes_0007` witness).
#[test]
fn f18_r3_zero_vs_nonzero_individual_dl_safe_rule_guard() {
    let zero_ind_cases = [
        (
            "zero_ind_irrefl_rule",
            r#"ReflexiveObjectProperty(:r)
               DLSafeRule(Body(ObjectPropertyAtom(:r Variable(<urn:v#x>) Variable(<urn:v#x>))) Head())"#,
        ),
        (
            "zero_ind_asym_rule",
            r#"ReflexiveObjectProperty(:r)
               DLSafeRule(Body(ObjectPropertyAtom(:r Variable(<urn:v#x>) Variable(<urn:v#y>))
                               ObjectPropertyAtom(:r Variable(<urn:v#y>) Variable(<urn:v#x>))) Head())"#,
        ),
        (
            "zero_ind_refl_rule",
            r#"AsymmetricObjectProperty(:r)
               DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:v#x>)))
                          Head(ObjectPropertyAtom(:r Variable(<urn:v#x>) Variable(<urn:v#x>))))"#,
        ),
    ];
    for (tag, extra) in zero_ind_cases {
        let ofn = format!(
            "Prefix(:=<http://example.org/a90_{tag}#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a90_{tag}>\n\
               Declaration(Class(:A))\n\
               Declaration(ObjectProperty(:r))\n\
               Declaration(DataProperty(:dp))\n\
               DataPropertyRange(:dp xsd:boolean)\n\
               SubClassOf(:A DataSomeValuesFrom(:dp xsd:boolean))\n\
               {extra}\n)\n"
        );
        let out = run_km_classify_env(tag, &ofn, &[], &[], 30);
        assert!(out.status.success(), "{tag} failed: {}", String::from_utf8_lossy(&out.stderr));
        let (cons, unsat, _) = parse_closure(&out.stdout);
        assert!(cons && unsat.is_empty(), "{tag} with 0 individuals must stay consistent");
    }

    // Named-individual contrast (`F09_guarded_clashes_0007`): inconsistent!
    let with_ind = r#"Prefix(:=<http://example.org/a90_f09_0007#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_f09_0007>
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:dp1))
  Declaration(NamedIndividual(:a))
  FunctionalDataProperty(:dp1)
  DataPropertyRange(:dp1 xsd:int)
  DataPropertyAssertion(:dp1 :a "3"^^xsd:int)
  ReflexiveObjectProperty(:r)
  ClassAssertion(:B :a)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(<urn:v#x>) Variable(<urn:v#x>))) Head())
)"#;
    let out = run_km_classify_env("f09_0007", with_ind, &[], &[], 30);
    assert!(out.status.success(), "f09_0007 failed: {}", String::from_utf8_lossy(&out.stderr));
    let (cons, _, _) = parse_closure(&out.stdout);
    assert!(!cons, "f09_0007 with named individual :a must be inconsistent");
}

/// Non-simple roles, punned properties, strict `rc=2` rejections, `Import` `rc=3`,
/// and annotations/declarations-only ontologies.
#[test]
fn f18_r3_non_simple_lenient_drop_and_strict_rc2_preservation() {
    // 1. Strict MUST exit rc=2; lenient MUST drop non-simple / minority punning -> consistent=true!
    let strict_rc2_lenient_sat = [
        (
            "trans_refl_asym",
            r#"Declaration(Class(:A)) Declaration(ObjectProperty(:r))
               Declaration(DataProperty(:dp)) Declaration(NamedIndividual(:a))
               TransitiveObjectProperty(:r)
               ReflexiveObjectProperty(:r)
               AsymmetricObjectProperty(:r)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)"#,
        ),
        (
            "chain_hier_refl_irrefl",
            r#"Declaration(Class(:A)) Declaration(ObjectProperty(:p1))
               Declaration(ObjectProperty(:p2)) Declaration(ObjectProperty(:m))
               Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               SubObjectPropertyOf(ObjectPropertyChain(:p1 :p2) :m)
               InverseObjectProperties(:m :r)
               ReflexiveObjectProperty(:r)
               IrreflexiveObjectProperty(:r)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)"#,
        ),
        (
            "top_sub_refl_asym",
            r#"Declaration(Class(:A)) Declaration(ObjectProperty(:s))
               Declaration(DataProperty(:dp)) Declaration(NamedIndividual(:a))
               SubObjectPropertyOf(owl:topObjectProperty :s)
               ReflexiveObjectProperty(:s)
               AsymmetricObjectProperty(:s)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)"#,
        ),
        (
            "punned_obj_majority_dp_bottom",
            r#"Declaration(Class(:A)) Declaration(ObjectProperty(:p))
               Declaration(DataProperty(:p)) Declaration(DataProperty(:dp))
               Declaration(NamedIndividual(:a))
               ReflexiveObjectProperty(:p)
               ObjectPropertyDomain(:p :A)
               ObjectPropertyRange(:p :A)
               SubDataPropertyOf(:p owl:bottomDataProperty)
               DataPropertyRange(:dp xsd:boolean)
               DataPropertyAssertion(:dp :a "true"^^xsd:boolean)"#,
        ),
        (
            "punned_dp_majority_obj_clash",
            r#"Declaration(Class(:A)) Declaration(ObjectProperty(:p))
               Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a))
               DataPropertyDomain(:p :A)
               DataPropertyRange(:p xsd:string)
               FunctionalDataProperty(:p)
               DataPropertyAssertion(:p :a "x"^^xsd:string)
               ReflexiveObjectProperty(:p)
               AsymmetricObjectProperty(:p)"#,
        ),
    ];

    for (tag, body) in strict_rc2_lenient_sat {
        let ofn = format!(
            "Prefix(:=<http://example.org/a90_{tag}#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a90_{tag}>\n  {body}\n)\n"
        );
        let strict = run_km_classify_env(&format!("{tag}_str"), &ofn, &[], &[], 30);
        assert_eq!(
            strict.status.code(),
            Some(2),
            "{tag}: strict mode must reject with rc=2 (never bypassed); stderr={}",
            String::from_utf8_lossy(&strict.stderr)
        );
        let lenient = run_km_classify_env(
            &format!("{tag}_len"),
            &ofn,
            &["--lenient", "--unknown-datatypes=free"],
            &[],
            30,
        );
        assert!(
            lenient.status.success(),
            "{tag}: lenient mode failed: {}",
            String::from_utf8_lossy(&lenient.stderr)
        );
        let (cons, unsat, _) = parse_closure(&lenient.stdout);
        assert!(
            cons && unsat.is_empty(),
            "{tag}: lenient mode after dropping non-simple/punned minority must be consistent (cons={cons} unsat={unsat:?})"
        );
    }

    // 2. Strict rc=2 & Import rc=3 MUST NOT be bypassed even beside simple reflexive clash.
    let rc2_undecl = r#"Prefix(:=<http://example.org/a90_undec#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_undec>
  Declaration(Class(:A)) Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:dp)) Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r) AsymmetricObjectProperty(:r)
  DataPropertyRange(:dp xsd:boolean) DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
  SubClassOf(:A :UndeclaredClass)
)"#;
    assert_eq!(
        run_km_classify_env("rc2_undec", rc2_undecl, &[], &[], 30).status.code(),
        Some(2)
    );

    let rc3_import = r#"Prefix(:=<http://example.org/a90_imp#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_imp>
  Import(<http://example.org/missing_import.owl>)
  Declaration(Class(:A)) Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:dp)) Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r) AsymmetricObjectProperty(:r)
  DataPropertyRange(:dp xsd:boolean) DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
)"#;
    assert_eq!(
        run_km_classify_env("rc3_import", rc3_import, &[], &[], 30).status.code(),
        Some(3)
    );

    // 3. Annotations-only & declarations-only ontologies stay consistent.
    let ann_only = r#"Prefix(:=<http://example.org/a90_ann#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_ann>
  Declaration(AnnotationProperty(:ann))
  Declaration(Class(:A))
  AnnotationAssertion(:ann :A "hello"^^xsd:string)
)"#;
    let out = run_km_classify_env("ann_only", ann_only, &[], &[], 30);
    assert!(out.status.success());
    let (cons, unsat, subs) = parse_closure(&out.stdout);
    assert!(cons && unsat.is_empty() && subs.is_empty());
}

/// Verifies `F01_chain_refl_0100` (3-hop chain into `ObjectInverseOf(:ch)` ->
/// `ObjectInverseOf(:sup)` -> `owl:bottomObjectProperty`), exact JSON output
/// field parity between `ht_bridge` fast path and `cb_plain1` slow path on
/// unconditionally inconsistent ontologies (classify, `--realize`, `--realize --values`),
/// and `KM_GROUND_RULE_COMPILED` zero-rules mode.
#[test]
fn f18_r3_chain_inverse_bottom_and_inconsistent_output_field_parity() {
    // 1. F01_chain_refl_0100 witness (KM & Konclude = false; HermiT & JFact wrongly say true)
    let f01_0100 = r#"Prefix(:=<http://example.org/a90_f01_0100#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_f01_0100>
  Declaration(Class(:C)) Declaration(DataProperty(:dp1)) Declaration(DataProperty(:dp2))
  Declaration(NamedIndividual(:a))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:ch))
  Declaration(ObjectProperty(:sup))
  DisjointDataProperties(:dp1 :dp2)
  DataPropertyRange(:dp1 xsd:integer) DataPropertyRange(:dp2 xsd:integer)
  SubClassOf(:C DataSomeValuesFrom(:dp1 xsd:integer))
  DataPropertyAssertion(:dp2 :a "7"^^xsd:integer)
  ReflexiveObjectProperty(ObjectInverseOf(:r1))
  ReflexiveObjectProperty(:r2)
  ReflexiveObjectProperty(:r3)
  SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3) ObjectInverseOf(:ch))
  SubObjectPropertyOf(:ch ObjectInverseOf(:sup))
  SubObjectPropertyOf(:sup owl:bottomObjectProperty)
)"#;
    let br_f01 = run_km_classify_env("f01_0100_br", f01_0100, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(!br_f01.status.success(), "chain-derived reflexivity clash must defer ht_bridge");
    let auto_f01 = run_km_classify_env("f01_0100_auto", f01_0100, &[], &[], 30);
    assert!(auto_f01.status.success());
    let (cons, _, _) = parse_closure(&auto_f01.stdout);
    assert!(!cons, "F01_chain_refl_0100 is unconditionally inconsistent in OWL 2 DL");

    // 2. Full output-field parity between ht_bridge UnconditionallyInconsistent and CB slow path
    let rich_uncond = r#"Prefix(:=<http://example.org/a90_fields#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_fields>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:E))
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:i1)) Declaration(NamedIndividual(:i2))
  SubClassOf(:A :B)
  ReflexiveObjectProperty(:r1)
  AsymmetricObjectProperty(:r1)
  ObjectPropertyDomain(:r1 :A)
  SubClassOf(:A ObjectOneOf(:i1 :i2))
  DataPropertyRange(:dp xsd:int)
  ClassAssertion(:A :i1)
  ClassAssertion(:E :i2)
  ObjectPropertyAssertion(:r2 :i1 :i2)
  DataPropertyAssertion(:dp :i1 "42"^^xsd:int)
)"#;

    let check_field_parity = |tag: &str, args: &[&str], is_realize: bool| {
        let mut fast_env = vec![("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")];
        let mut slow_env = vec![("KM_ROUTE", "nominals"), ("KM_BRIDGE_PROGRESS", "1")];
        if is_realize {
            fast_env.push(("KM_REALIZE_ANY_ROUTE", "1"));
            slow_env.push(("KM_REALIZE_ANY_ROUTE", "1"));
        }
        let fast = run_km_classify_env(
            &format!("fields_{tag}_fast"),
            rich_uncond,
            args,
            &fast_env,
            30,
        );
        assert!(
            fast.status.success(),
            "fast {tag} failed: {}",
            String::from_utf8_lossy(&fast.stderr)
        );
        assert!(
            String::from_utf8_lossy(&fast.stderr).contains("BRIDGE-UNCONDITIONAL-INCONSISTENCY"),
            "fast {tag} must take BRIDGE-UNCONDITIONAL-INCONSISTENCY"
        );
        let slow = run_km_classify_env(
            &format!("fields_{tag}_slow"),
            rich_uncond,
            args,
            &slow_env,
            30,
        );
        assert!(
            slow.status.success(),
            "slow {tag} failed: {}",
            String::from_utf8_lossy(&slow.stderr)
        );
        assert!(
            !String::from_utf8_lossy(&slow.stderr).contains("BRIDGE-UNCONDITIONAL-INCONSISTENCY"),
            "slow {tag} must bypass BRIDGE-UNCONDITIONAL-INCONSISTENCY"
        );
        let vf: serde_json::Value = serde_json::from_slice(&fast.stdout).expect("fast json");
        let vs: serde_json::Value = serde_json::from_slice(&slow.stdout).expect("slow json");
        assert_eq!(vf["consistent"], serde_json::Value::Bool(false));
        assert_eq!(vf["consistent"], vs["consistent"], "{tag} consistent mismatch");
        assert_eq!(vf["unsatisfiable"], vs["unsatisfiable"], "{tag} unsatisfiable mismatch");
        assert_eq!(vf["subsumptions"], vs["subsumptions"], "{tag} subsumptions mismatch");
        assert_eq!(vf["approximate"], vs["approximate"], "{tag} approximate mismatch");
        for key in ["types", "same_individuals", "data_values", "object_values"] {
            assert_eq!(vf[key], vs[key], "{tag} field `{key}` mismatch");
        }
        if is_realize {
            let auto_out = run_km_classify_env(
                &format!("fields_{tag}_auto"),
                rich_uncond,
                args,
                &[],
                30,
            );
            assert!(
                auto_out.status.success(),
                "auto {tag} failed: {}",
                String::from_utf8_lossy(&auto_out.stderr)
            );
            let va: serde_json::Value = serde_json::from_slice(&auto_out.stdout).expect("auto json");
            assert_eq!(va["consistent"], vs["consistent"], "{tag} auto consistent mismatch");
            assert_eq!(va["unsatisfiable"], vs["unsatisfiable"], "{tag} auto unsat mismatch");
            assert_eq!(va["subsumptions"], vs["subsumptions"], "{tag} auto subs mismatch");
            for key in ["types", "same_individuals", "data_values", "object_values"] {
                assert_eq!(va[key], vs[key], "{tag} auto field `{key}` mismatch");
            }
        }
    };
    check_field_parity("str_cls", &[], false);
    check_field_parity("len_cls", &["--lenient", "--unknown-datatypes=free"], false);
    check_field_parity("str_real", &["--realize"], true);
    check_field_parity(
        "len_real",
        &["--lenient", "--unknown-datatypes=free", "--realize"],
        true,
    );
    check_field_parity("str_vals", &["--realize", "--values"], true);
    check_field_parity(
        "len_vals",
        &["--lenient", "--unknown-datatypes=free", "--realize", "--values"],
        true,
    );

    // 3. KM_GROUND_RULE_COMPILED zero-rules mode: auto still returns exact consistent=false
    for gr in ["0", "1"] {
        let out = run_km_classify_env(
            &format!("fields_gr_{gr}"),
            rich_uncond,
            &[],
            &[("KM_GROUND_RULE_COMPILED", gr)],
            30,
        );
        assert!(out.status.success(), "KM_GROUND_RULE_COMPILED={gr} failed");
        let (cons, _, _) = parse_closure(&out.stdout);
        assert!(!cons);
    }
}

/// Kills `M50` (`is_simple_object_refl(l) && is_simple_object_refl(r)` dropping
/// the right-hand check when `l` is simple-reflexive and `r` is chain-derived),
/// `M53` (early return in `disjoint_role_pair_clause` skipping trailing clauses),
/// and `M54` (early return in irreflexive/empty-role arm skipping trailing clauses).
#[test]
fn f18_r3_kills_m50_m53_m54_disjoint_order_and_trailing_clause_audit() {
    struct EnvRestore(&'static str, Option<std::ffi::OsString>);
    impl Drop for EnvRestore {
        fn drop(&mut self) {
            match &self.1 {
                Some(v) => std::env::set_var(self.0, v),
                None => std::env::remove_var(self.0),
            }
        }
    }
    let _guard = EnvRestore("KM_TRIGGER_ABSORB", std::env::var_os("KM_TRIGGER_ABSORB"));
    std::env::set_var("KM_TRIGGER_ABSORB", "1");

    let make_base = || {
        let mut tin = exact_atomic_datatype_fixture();
        let r1 = tin.roles.len();
        tin.roles.push("r1_simple".into());
        let r2 = tin.roles.len();
        tin.roles.push("r2_simple".into());
        tin.clauses.push(HtClause {
            body: vec![],
            head: vec![HAtom::Role { r: r1, s: 0, t: 0 }],
        });
        tin.clauses.push(HtClause {
            body: vec![],
            head: vec![HAtom::Role { r: r2, s: 0, t: 0 }],
        });
        tin.concepts.push("__nom__a".into());
        tin.nominal_abox.complete = true;
        tin.nominal_abox.individuals.push(NominalIndividualMeta {
            individual: "a".into(),
            proxies: vec!["__nom__a".into()],
            assertions: vec![],
            assertion_markers: vec![],
        });
        (tin, r1, r2)
    };

    // Positive control: simple Disjoint(r1, r2) classifies directly as consistent=false.
    {
        let (mut t, r1, r2) = make_base();
        t.clauses.push(HtClause {
            body: vec![
                HAtom::Role { r: r1, s: 0, t: 1 },
                HAtom::Role { r: r2, s: 0, t: 1 },
            ],
            head: vec![],
        });
        let res = bridged_classify(&t).expect("positive control simple disjoint must classify");
        assert!(!res.consistent);
    }

    // M50: Disjoint(r1_simple, ch_chain) with simple role on LEFT and chain-derived on RIGHT.
    {
        let (mut t, r1, r2) = make_base();
        let ch = t.roles.len();
        t.roles.push("ch_chain_sup".into());
        t.chains.push((r1, r2, ch));
        t.clauses.push(HtClause {
            body: vec![
                HAtom::Role { r: r1, s: 0, t: 1 },
                HAtom::Role { r: ch, s: 0, t: 1 },
            ],
            head: vec![],
        });
        assert!(
            bridged_classify(&t).is_none(),
            "M50: Disjoint(simple_left, chain_right) must defer"
        );
    }

    // M53: simple Disjoint(r1, r2) followed by a trailing unrecognized clause `[Eq(0,1)] -> []`.
    {
        let (mut t, r1, r2) = make_base();
        t.clauses.push(HtClause {
            body: vec![
                HAtom::Role { r: r1, s: 0, t: 1 },
                HAtom::Role { r: r2, s: 0, t: 1 },
            ],
            head: vec![],
        });
        t.clauses.push(HtClause {
            body: vec![HAtom::Eq { s: 0, t: 1 }],
            head: vec![],
        });
        assert!(
            bridged_classify(&t).is_none(),
            "M53: trailing unrecognized clause after disjoint clash must defer"
        );
    }

    // M54: simple Irreflexive(r1) followed by a trailing unrecognized clause `[Eq(0,1)] -> []`.
    {
        let (mut t, r1, _) = make_base();
        t.clauses.push(HtClause {
            body: vec![HAtom::Role { r: r1, s: 0, t: 0 }],
            head: vec![],
        });
        t.clauses.push(HtClause {
            body: vec![HAtom::Eq { s: 0, t: 1 }],
            head: vec![],
        });
        assert!(
            bridged_classify(&t).is_none(),
            "M54: trailing unrecognized clause after irreflexive clash must defer"
        );
    }
}

/// Kills `M55` (`ht_cert_dir().is_some()` defer on `UnconditionallyInconsistent`)
/// and `M56` (`store_last_bridge_export_model(Ok(BridgeExportModel::inconsistent()))`
/// when `KM_EXPORT_MODEL_ACTIVE=1`).
#[test]
fn f18_r3_kills_m55_m56_ht_cert_defer_and_export_model_inconsistent() {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let base_dir = std::env::temp_dir().join(format!("km-rel211-a90-m5556-{}-{seq}", std::process::id()));
    let cert_dir = base_dir.join("cert");
    std::fs::create_dir_all(&cert_dir).expect("create cert temp dir");

    let uncond_ofn = r#"Prefix(:=<http://example.org/a90_m55#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_m55>
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  AsymmetricObjectProperty(:r)
  DataPropertyRange(:dp xsd:boolean)
  DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
  ClassAssertion(:C :a)
)"#;

    // Positive control without KM_HT_CERT_DIR: ht_bridge answers directly.
    let ok = run_km_classify_env(
        "m55_ctrl",
        uncond_ofn,
        &[],
        &[("KM_ROUTE", "ht_bridge"), ("KM_BRIDGE_PROGRESS", "1")],
        30,
    );
    assert!(ok.status.success());
    assert!(String::from_utf8_lossy(&ok.stderr).contains("BRIDGE-UNCONDITIONAL-INCONSISTENCY"));

    // M55: with KM_HT_CERT_DIR set, ht_bridge MUST defer instead of short-circuiting.
    let cert_str = cert_dir.to_string_lossy().to_string();
    let def = run_km_classify_env(
        "m55_cert",
        uncond_ofn,
        &[],
        &[
            ("KM_ROUTE", "ht_bridge"),
            ("KM_HT_CERT_DIR", &cert_str),
        ],
        30,
    );
    assert!(
        !def.status.success(),
        "M55: ht_bridge must defer UnconditionallyInconsistent when KM_HT_CERT_DIR is set"
    );

    // M56: direct `km tableau` bridge worker with KM_EXPORT_MODEL_ACTIVE=1 and
    // KM_WORKER_MODEL_OUT must write an `Ok` BridgeExportModel (inconsistent),
    // never `Err("bridge did not capture exported model")`.
    let mut tin = exact_atomic_datatype_fixture();
    let r1 = tin.roles.len();
    tin.roles.push("r_m56".into());
    tin.clauses.push(HtClause {
        body: vec![],
        head: vec![HAtom::Role { r: r1, s: 0, t: 0 }],
    });
    tin.clauses.push(HtClause {
        body: vec![
            HAtom::Role { r: r1, s: 0, t: 1 },
            HAtom::Role { r: r1, s: 1, t: 0 },
        ],
        head: vec![],
    });
    let payload_path = base_dir.join("worker_model.json");
    let tin_json = serde_json::to_vec(&tin).expect("serialize TInput");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            cmd.env_remove(&key);
        }
    }
    let mut child = cmd
        .arg("tableau")
        .env("KM_HT_BRIDGE", "1")
        .env("KM_HT_BRIDGE_ONLY", "1")
        .env("KM_HT_BRIDGE_OUTPUT_BINARY", "1")
        .env("KM_TRIGGER_ABSORB", "1")
        .env("KM_EXPORT_MODEL_ACTIVE", "1")
        .env("KM_WORKER_MODEL_OUT", &payload_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn km tableau");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(&tin_json)
        .expect("write TInput json");
    let out = child.wait_with_output().expect("wait km tableau");
    assert!(
        out.status.success(),
        "km tableau failed on M56 fixture: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let model_txt = std::fs::read_to_string(&payload_path).expect("read KM_WORKER_MODEL_OUT");
    assert!(
        !model_txt.contains("bridge did not capture exported model")
            && model_txt.contains("\"Ok\""),
        "M56: UnconditionallyInconsistent must store Ok(BridgeExportModel::inconsistent()); got {model_txt}"
    );
    let _ = std::fs::remove_dir_all(&base_dir);
}

/// Kills `M60` (`bridge_tinput_with_trigger_absorption_precomputed` dropping
/// `allow_sort_relativized` in `reflexive_role_clause_with_mode`):
/// on a CONSISTENT nominal+datatype ontology where `sorts.rs` relativizes
/// `ReflexiveObjectProperty(:r)` into `[] -> [__data__(x), :r(x,x)]`, `ht_bridge`
/// MUST lower that sort-relativized reflexivity and derive `:A` unsatisfiable
/// and `:C <= :B`.
#[test]
fn f18_r3_kills_m60_sort_relativized_reflexive_lowering_in_ht_bridge() {
    let ofn = r#"Prefix(:=<http://example.org/a90_m60#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a90_m60>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  SubClassOf(:A ObjectComplementOf(ObjectHasSelf(:r)))
  SubClassOf(ObjectHasSelf(:r) :B)
  DataPropertyRange(:dp xsd:boolean)
  DataPropertyAssertion(:dp :a "true"^^xsd:boolean)
  ClassAssertion(:C :a)
)"#;
    let br = run_km_classify_env("m60_bridge", ofn, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert!(
        br.status.success(),
        "M60 fixture must be admitted by ht_bridge; stderr={}",
        String::from_utf8_lossy(&br.stderr)
    );
    let (cons, unsat, subs) = parse_closure(&br.stdout);
    assert!(cons, "M60 fixture is consistent");
    assert!(
        unsat.contains(":A"),
        "M60: ht_bridge must lower sort-relativized ReflexiveObjectProperty(:r) so :A is unsat; got unsat={unsat:?}"
    );
    assert!(
        subs.contains(&(":C".into(), ":B".into())),
        "M60: ht_bridge must derive :C <= :B via sort-relativized ReflexiveObjectProperty(:r); got subs={subs:?}"
    );
}
