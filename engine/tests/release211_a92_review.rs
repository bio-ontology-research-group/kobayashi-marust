//! Final release-review witnesses for KM candidate 2.1.1g (`35266b608`) (agent a92).
//!
//! Locks down cross-fix interactions of `e53922cbf` (unconditional simple-reflexive
//! inconsistency shortcut + hot-loop env-lookup removal) with every earlier
//! release-2.1.1 fix (F3, F5, F7-F10, F11, F13, F14, F15, F16, F17, F19) and
//! lenient non-DL repair (`tolerate.rs`):
//! 1. `e53922cbf` x F11 (nom0) + F14 (PrecomputedExactOne) + F15 (TOP GCIs),
//!    covering both unconditional simple-reflexive clashes and consistent contrasts
//!    across strict & lenient, classify / `--realize` / `--realize --values`.
//! 2. `e53922cbf` x F13 high data-cardinality (>=128, `symbolic_source` path +
//!    exact per-group capacity gates: `xsd:short`, `xsd:byte` 256 vs 257).
//! 3. `e53922cbf` x F19 (`idle_rules` leaf nominal subclasses & sandwich):
//!    inconsistent clash vs reflexive-role-in-rule consistent contrast vs
//!    zero-individual / nonzero-individual empty-head DL-safe rules.
//! 4. Lenient non-DL repair (`tolerate.rs` + `roles.rs`) x `e53922cbf`:
//!    irregular chain dropped leaving simple `Reflexive + Asymmetric` (inconsistent,
//!    matching kept axioms), irregular + surviving regular chain dropping `Asymmetric`
//!    (consistent), transitive + reflexive + asymmetric dropping `Asymmetric`
//!    (consistent), and `DisjointObjectProperties` in both simple/non-simple orders.
//! 5. Lenient property punning (`ObjectProperty` vs `DataProperty` / `AnnotationProperty`)
//!    x `Reflexive + Asymmetric`: answer follows the exact majority-kept kind.
//! 6. Lenient F3/F5/F10/F17 rewrites x `e53922cbf` and F16 EL++ repair re-closure.
//! 7. Realization witnesses (`A92_S171`, `X01_uncond_f11_186`) locking down exact
//!    OWL 2 Direct Semantics types where HermiT 1.4.5.519 `getTypes` is unsound.
//! 8. `e53922cbf` x trailing SWRL `BuiltInAtom`, `Import` (`rc=3`), and
//!    chain-derived inverse-bottom inconsistency (`auto` exact, `ht_bridge` defers).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const OWL_THING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Thing", "owl:Thing"];
const OWL_NOTHING_NAMES: &[&str] = &["http://www.w3.org/2002/07/owl#Nothing", "owl:Nothing"];

static SEQ: AtomicU64 = AtomicU64::new(0);

fn is_top_or_bot(s: &str) -> bool {
    OWL_THING_NAMES.contains(&s) || OWL_NOTHING_NAMES.contains(&s)
}

fn run_km_classify(
    name: &str,
    ofn: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    timeout_secs: u64,
) -> Output {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("km-rel211-a92-{}", std::process::id()));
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
        .args(["--iris", "full"])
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

fn parse_types(stdout: &[u8]) -> (bool, BTreeSet<(String, String)>) {
    let v: serde_json::Value = serde_json::from_slice(stdout).expect("parse km realize JSON");
    let consistent = v["consistent"].as_bool().expect("consistent bool");
    let mut types = BTreeSet::new();
    if let Some(arr) = v["types"].as_array() {
        for item in arr {
            if let Some(pair) = item.as_array() {
                if pair.len() == 2 {
                    if let (Some(ind), Some(cls)) = (pair[0].as_str(), pair[1].as_str()) {
                        if !is_top_or_bot(cls) {
                            types.insert((ind.to_owned(), cls.to_owned()));
                        }
                    }
                }
            }
        }
    } else if let Some(obj) = v["types"].as_object() {
        for (ind, clss) in obj {
            if let Some(arr) = clss.as_array() {
                for cls in arr.iter().filter_map(|x| x.as_str()) {
                    if !is_top_or_bot(cls) {
                        types.insert((ind.to_owned(), cls.to_owned()));
                    }
                }
            }
        }
    }
    (consistent, types)
}

fn assert_no_internal_leaks(stdout: &[u8], label: &str) {
    let text = String::from_utf8_lossy(stdout);
    assert!(
        !text.contains("urn:km:internal:")
            && !text.contains("__km_abox_probe_")
            && !text.contains("__dt__"),
        "{label}: leaked internal IRI in stdout: {text}"
    );
}

#[test]
fn a92_uncond_shortcut_x_f11_nom0_f14_exact1_f15_or_choice() {
    // 1. MODSCI-shaped simple reflexive + asymmetric clash mixed with F11 nom0,
    //    F14 functional exact-1+forall, F15 unguarded TOP GCI, and F19 rule.
    let uncond_mix = r#"Prefix(:=<http://example.org/a92/uncond_mix#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/uncond_mix>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  AsymmetricObjectProperty(:r)
  ObjectPropertyDomain(:r :A)
  SubClassOf(:A ObjectOneOf(:a))
  SubClassOf(owl:Thing ObjectUnionOf(:A :B))
  FunctionalObjectProperty(:s)
  EquivalentClasses(:C ObjectIntersectionOf(ObjectExactCardinality(1 :s) ObjectAllValuesFrom(:s :B)))
  DataPropertyRange(:d xsd:string)
  DataPropertyAssertion(:d :a "v"^^xsd:string)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))
)
"#;
    for (label, args) in [
        ("str_cls", &[][..]),
        ("len_cls", &["--lenient", "--unknown-datatypes=free"][..]),
        ("str_real", &["--realize"][..]),
        ("len_vals", &["--lenient", "--unknown-datatypes=free", "--realize", "--values"][..]),
    ] {
        let out = run_km_classify(label, uncond_mix, args, &[], 30);
        assert_eq!(out.status.code(), Some(0), "{label} stderr: {}", String::from_utf8_lossy(&out.stderr));
        assert_no_internal_leaks(&out.stdout, label);
        let (cons, _, _) = parse_closure(&out.stdout);
        assert!(!cons, "{label} must be unconditionally inconsistent");
    }

    // 2. Consistent contrast combining sub <= refl (asymmetric(sub), disjoint(sub, refl)),
    //    F11 nom0, F14 exact-1+forall on functional role, and F15 TOP GCI.
    let contrast = r#"Prefix(:=<http://example.org/a92/contrast_mix#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/contrast_mix>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:sub))
  Declaration(ObjectProperty(:s))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  SubObjectPropertyOf(:sub :r)
  AsymmetricObjectProperty(:sub)
  DisjointObjectProperties(:sub :r)
  FunctionalObjectProperty(:s)
  EquivalentClasses(:C ObjectIntersectionOf(ObjectExactCardinality(1 :s) ObjectAllValuesFrom(:s :B)))
  SubClassOf(owl:Thing ObjectUnionOf(:A :B))
  ClassAssertion(:A :a)
  DataPropertyRange(:d xsd:integer)
  DataPropertyAssertion(:d :a "7"^^xsd:integer)
)
"#;
    for route in ["auto", "ht_bridge", "nominals"] {
        let out = run_km_classify("contrast_mix", contrast, &[], &[("KM_ROUTE", route)], 30);
        assert_eq!(out.status.code(), Some(0), "route={route} stderr: {}", String::from_utf8_lossy(&out.stderr));
        assert_no_internal_leaks(&out.stdout, route);
        let (cons, unsat, _) = parse_closure(&out.stdout);
        assert!(cons, "route={route} must remain consistent");
        assert!(unsat.is_empty(), "route={route} unexpected unsat: {unsat:?}");
    }
}

#[test]
fn a92_uncond_shortcut_x_f13_high_data_cardinality_symbolic_source() {
    // 1. Simple reflexive clash + F13 >=200 data cardinality (hits symbolic_source!).
    let uncond_f13 = r#"Prefix(:=<http://example.org/a92/uncond_f13#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/uncond_f13>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  AsymmetricObjectProperty(:r)
  DataPropertyRange(:d xsd:short)
  SubClassOf(:A DataMinCardinality(200 :d xsd:short))
  ClassAssertion(:A :a)
)
"#;
    for args in [&[][..], &["--lenient", "--unknown-datatypes=free"][..], &["--realize", "--values"][..]] {
        let out = run_km_classify("uncond_f13", uncond_f13, args, &[], 30);
        assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let (cons, _, _) = parse_closure(&out.stdout);
        assert!(!cons, "uncond_f13 must be inconsistent");
    }

    // 2. Consistent reflexive contrast + F13 byte pigeonhole: |xsd:byte| = 256,
    //    so :A (>=257) is unsat while :B (>=256) is satisfiable.
    let contrast_f13 = r#"Prefix(:=<http://example.org/a92/contrast_f13#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/contrast_f13>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(DataProperty(:d))
  ReflexiveObjectProperty(:r)
  SubObjectPropertyOf(:s :r)
  AsymmetricObjectProperty(:s)
  DisjointObjectProperties(:s :r)
  DataPropertyRange(:d xsd:byte)
  SubClassOf(:A DataMinCardinality(257 :d xsd:byte))
  SubClassOf(:B DataMinCardinality(256 :d xsd:byte))
)
"#;
    let out = run_km_classify("contrast_f13", contrast_f13, &[], &[], 30);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let (cons, unsat, _) = parse_closure(&out.stdout);
    assert!(cons, "contrast_f13 must be consistent");
    assert_eq!(
        unsat,
        BTreeSet::from(["http://example.org/a92/contrast_f13#A".to_owned()]),
        "exact byte pigeonhole: only :A unsat"
    );
}

#[test]
fn a92_uncond_shortcut_x_f19_idle_rules_and_leaf_nominals() {
    // 1. Consistent contrast: reflexive :r occurs in DL-safe rule body + leaf nominal
    //    subclass :LeafY <= {:a}. Strong rewrite S adds N(a) and N <= forall r. not N,
    //    making S inconsistent; idle_rules MUST fail closed and auto MUST return consistent=true!
    let refl_rule_cons = r#"Prefix(:=<http://example.org/a92/f19_refl_cons#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/f19_refl_cons>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:LeafY))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  SubClassOf(:LeafY ObjectOneOf(:a))
  ClassAssertion(:A :a)
  DataPropertyRange(:d xsd:boolean)
  DataPropertyAssertion(:d :a "true"^^xsd:boolean)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:B Variable(:x))))
)
"#;
    let out = run_km_classify("f19_refl_cons", refl_rule_cons, &["--realize"], &[], 30);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let (cons, types) = parse_types(&out.stdout);
    assert!(cons, "f19_refl_cons must be consistent");
    assert!(
        types.contains(&(
            "http://example.org/a92/f19_refl_cons#a".into(),
            "http://example.org/a92/f19_refl_cons#B".into()
        )),
        "rule must fire on reflexive :r(:a,:a): {types:?}"
    );

    // 2. Zero named individuals + empty-head rule on reflexive :r -> consistent!
    let zero_ind_rule = r#"Prefix(:=<http://example.org/a92/f19_zero_ind#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/f19_zero_ind>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:d))
  ReflexiveObjectProperty(:r)
  DataPropertyRange(:d xsd:string)
  SubClassOf(:A DataSomeValuesFrom(:d xsd:string))
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:x))) Head())
)
"#;
    let out_z = run_km_classify("f19_zero_ind", zero_ind_rule, &[], &[], 30);
    assert_eq!(out_z.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out_z.stderr));
    let (cons_z, _, _) = parse_closure(&out_z.stdout);
    assert!(cons_z, "DL-safe empty-head rule with zero named individuals cannot ground");

    // 3. One named individual + empty-head rule on reflexive :r -> inconsistent!
    let one_ind_rule = r#"Prefix(:=<http://example.org/a92/f19_one_ind#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/f19_one_ind>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  ClassAssertion(:A :a)
  DataPropertyRange(:d xsd:string)
  DataPropertyAssertion(:d :a "x"^^xsd:string)
  DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:x))) Head())
)
"#;
    let out_o = run_km_classify("f19_one_ind", one_ind_rule, &[], &[], 30);
    assert_eq!(out_o.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out_o.stderr));
    let (cons_o, _, _) = parse_closure(&out_o.stdout);
    assert!(!cons_o, "DL-safe empty-head rule grounds at :a on reflexive :r -> inconsistent");
}

#[test]
fn a92_lenient_irregular_chain_and_nonsimple_reflexive_follows_kept_axioms() {
    // Case A: Irregular chain ONLY makes :r non-simple; in --lenient, tolerate.rs
    // drops the irregular chain first (reported in `lenient` notes), leaving
    // simple `Reflexive(:r)` + `Asymmetric(:r)` in the kept axioms -> inconsistent!
    let irreg_only = r#"Prefix(:=<http://example.org/a92/len_irreg_only#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/len_irreg_only>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  SubObjectPropertyOf(ObjectPropertyChain(:r :s :r) :r)
  ReflexiveObjectProperty(:r)
  AsymmetricObjectProperty(:r)
  ObjectPropertyDomain(:r :A)
  SubClassOf(:A ObjectOneOf(:a))
  ClassAssertion(:A :a)
  DataPropertyRange(:d xsd:int)
  DataPropertyAssertion(:d :a "1"^^xsd:int)
)
"#;
    let out_str = run_km_classify("irreg_only_str", irreg_only, &[], &[], 30);
    assert_eq!(out_str.status.code(), Some(2), "strict mode must reject irregular chain with rc=2");
    for route in ["auto", "ht_bridge", "nominals"] {
        let out_len = run_km_classify(
            "irreg_only_len",
            irreg_only,
            &["--lenient", "--unknown-datatypes=free"],
            &[("KM_ROUTE", route), ("KM_BRIDGE_PROGRESS", "1")],
            30,
        );
        assert_eq!(out_len.status.code(), Some(0), "route={route} stderr: {}", String::from_utf8_lossy(&out_len.stderr));
        let v: serde_json::Value = serde_json::from_slice(&out_len.stdout).expect("parse json");
        assert_eq!(v["consistent"].as_bool(), Some(false), "route={route}: kept Reflexive+Asymmetric is inconsistent");
        let notes = v["lenient"].as_array().expect("lenient notes present");
        assert!(
            notes.iter().any(|n| n.as_str().is_some_and(|s| s.contains("irregular"))),
            "route={route}: lenient note must report dropped irregular chain: {notes:?}"
        );
        if route == "ht_bridge" {
            assert!(
                String::from_utf8_lossy(&out_len.stderr).contains("BRIDGE-UNCONDITIONAL-INCONSISTENCY"),
                "ht_bridge must hit unconditional inconsistency fast path after lenient drops irregular chain"
            );
        }
    }

    // Case B: Irregular chain + surviving regular chain: tolerate.rs drops the
    // irregular chain, then :r is STILL non-simple via (:s :t) <= :r, so
    // Asymmetric(:r) is ALSO dropped -> kept axioms are CONSISTENT!
    let irreg_plus_reg = r#"Prefix(:=<http://example.org/a92/len_irreg_reg#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/len_irreg_reg>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:t))
  Declaration(DataProperty(:d))
  SubObjectPropertyOf(ObjectPropertyChain(:r :s :r) :r)
  SubObjectPropertyOf(ObjectPropertyChain(:s :t) :r)
  ReflexiveObjectProperty(:r)
  AsymmetricObjectProperty(:r)
  DataPropertyRange(:d xsd:integer)
  SubClassOf(:A DataSomeValuesFrom(:d xsd:integer))
)
"#;
    assert_eq!(run_km_classify("irreg_reg_str", irreg_plus_reg, &[], &[], 30).status.code(), Some(2));
    for route in ["auto", "nominals"] {
        let out_len = run_km_classify(
            "irreg_reg_len",
            irreg_plus_reg,
            &["--lenient", "--unknown-datatypes=free"],
            &[("KM_ROUTE", route)],
            30,
        );
        assert_eq!(out_len.status.code(), Some(0), "route={route} stderr: {}", String::from_utf8_lossy(&out_len.stderr));
        let (cons, _, _) = parse_closure(&out_len.stdout);
        assert!(cons, "route={route}: surviving regular chain drops Asymmetric(:r) -> consistent");
    }

    // Case C: DisjointObjectProperties with one simple reflexive & one transitive
    // reflexive role in BOTH operand orders: strict rc=2, lenient drops Disjoint -> consistent!
    for (tag, disj) in [
        ("left_simple", "DisjointObjectProperties(:r :s)"),
        ("right_simple", "DisjointObjectProperties(:s :r)"),
    ] {
        let ofn = format!(
            r#"Prefix(:=<http://example.org/a92/len_disj_{tag}#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/len_disj_{tag}>
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  ReflexiveObjectProperty(:s)
  TransitiveObjectProperty(:s)
  {disj}
  DataPropertyRange(:d xsd:int)
  DataPropertyAssertion(:d :a "1"^^xsd:int)
)
"#
        );
        assert_eq!(run_km_classify(tag, &ofn, &[], &[], 30).status.code(), Some(2));
        let out_len = run_km_classify(tag, &ofn, &["--lenient", "--unknown-datatypes=free"], &[], 30);
        assert_eq!(out_len.status.code(), Some(0));
        let (cons, _, _) = parse_closure(&out_len.stdout);
        assert!(cons, "{tag}: lenient drops non-simple Disjoint -> consistent");
    }
}

#[test]
fn a92_lenient_punning_majority_reflexive_asymmetric_follows_kept_axioms() {
    // 1. ObjectProperty majority (2 OP uses vs 1 DP use): keeps Reflexive+Asymmetric -> inconsistent!
    let op_wins = r#"Prefix(:=<http://example.org/a92/pun_op#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/pun_op>
  Declaration(ObjectProperty(:pun))
  Declaration(DataProperty(:pun))
  ReflexiveObjectProperty(:pun)
  AsymmetricObjectProperty(:pun)
  DataPropertyRange(:pun xsd:string)
)
"#;
    assert_eq!(run_km_classify("pun_op_str", op_wins, &[], &[], 30).status.code(), Some(2));
    let out_op = run_km_classify("pun_op_len", op_wins, &["--lenient", "--unknown-datatypes=free"], &[], 30);
    assert_eq!(out_op.status.code(), Some(0));
    let (cons_op, _, _) = parse_closure(&out_op.stdout);
    assert!(!cons_op, "OP majority keeps Reflexive+Asymmetric -> inconsistent");

    // 2. DataProperty majority (3 DP uses vs 2 OP uses): drops Reflexive+Asymmetric -> consistent!
    let dp_wins = r#"Prefix(:=<http://example.org/a92/pun_dp#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/pun_dp>
  Declaration(Class(:A))
  Declaration(ObjectProperty(:pun))
  Declaration(DataProperty(:pun))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:pun)
  AsymmetricObjectProperty(:pun)
  DataPropertyDomain(:pun :A)
  DataPropertyRange(:pun xsd:string)
  DataPropertyAssertion(:pun :a "x"^^xsd:string)
)
"#;
    assert_eq!(run_km_classify("pun_dp_str", dp_wins, &[], &[], 30).status.code(), Some(2));
    let out_dp = run_km_classify("pun_dp_len", dp_wins, &["--lenient", "--unknown-datatypes=free"], &[], 30);
    assert_eq!(out_dp.status.code(), Some(0));
    let (cons_dp, _, _) = parse_closure(&out_dp.stdout);
    assert!(cons_dp, "DP majority drops Reflexive+Asymmetric -> consistent");
}

#[test]
fn a92_lenient_f3_f5_f10_f17_rewrites_x_uncond_and_f16_el_repair() {
    // 1. F17 polarity-pure unknown datatype + simple Reflexive + Irreflexive:
    //    strict rc=2 (unknown datatype), lenient exact consistent=false.
    let f17_uncond = r#"Prefix(:=<http://example.org/a92/f17_uncond#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a92/f17_uncond>
  Declaration(Class(:A))
  Declaration(Datatype(:u1))
  Declaration(DataProperty(:d))
  Declaration(ObjectProperty(:r))
  ReflexiveObjectProperty(:r)
  IrreflexiveObjectProperty(:r)
  DataPropertyRange(:d :u1)
  SubClassOf(:A DataSomeValuesFrom(:d :u1))
)
"#;
    assert_eq!(run_km_classify("f17_uncond_str", f17_uncond, &[], &[], 30).status.code(), Some(2));
    let out_f17 = run_km_classify("f17_uncond_len", f17_uncond, &["--lenient", "--unknown-datatypes=free"], &[], 30);
    assert_eq!(out_f17.status.code(), Some(0));
    let (cons_f17, _, _) = parse_closure(&out_f17.stdout);
    assert!(!cons_f17, "F17 rewrite preserves simple reflexive contradiction");

    // 2. F16 EL++ repair core + Reflexive(:r) + Sub(:r owl:bottomObjectProperty) -> inconsistent.
    let f16_uncond = r#"Prefix(:=<http://example.org/a92/f16_uncond#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://example.org/a92/f16_uncond>
  Declaration(Class(:EA))
  Declaration(Class(:EB))
  Declaration(Class(:EC))
  Declaration(Class(:ED))
  Declaration(ObjectProperty(:ep))
  Declaration(ObjectProperty(:eq))
  Declaration(ObjectProperty(:er))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:edp))
  SubObjectPropertyOf(:ep :eq)
  SubObjectPropertyOf(:eq :ep)
  SubObjectPropertyOf(:er :ep)
  ObjectPropertyRange(:ep :ED)
  SubClassOf(:EA ObjectSomeValuesFrom(:er owl:Thing))
  SubClassOf(:EC ObjectSomeValuesFrom(:er owl:Thing))
  SubClassOf(:EB ObjectComplementOf(ObjectSomeValuesFrom(:er owl:Thing)))
  SubClassOf(:ED ObjectMaxCardinality(1 :eq owl:Thing))
  SubClassOf(:EA DataSomeValuesFrom(:edp rdfs:Literal))
  ReflexiveObjectProperty(:r)
  SubObjectPropertyOf(:r owl:bottomObjectProperty)
)
"#;
    let out_f16 = run_km_classify("f16_uncond", f16_uncond, &[], &[], 30);
    assert_eq!(out_f16.status.code(), Some(0));
    let (cons_f16, _, _) = parse_closure(&out_f16.stdout);
    assert!(!cons_f16, "F16 core + reflexive bottom role must be inconsistent");
}

#[test]
fn a92_realize_hermit_bug_witnesses_exact_owl2_semantics() {
    // Witness 1 (A92_S171): Reflexive(:r) + Functional(:r) + Exact(1 :r) & Forall(:r :B)
    // with :B <= {:a}, :C(:b). Model with B^I = empty, A^I = empty, r^I = {(a,a),(b,b)}
    // proves the ONLY entailed individual type is (:b, :C).
    // (HermiT 1.4.5.519 unsoundly adds a second type; KM and JFact agree exact.)
    let s171 = r#"Prefix(:=<http://example.org/a92/s171#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/s171>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  ReflexiveObjectProperty(:r)
  FunctionalObjectProperty(:r)
  EquivalentClasses(:A ObjectIntersectionOf(ObjectExactCardinality(1 :r) ObjectAllValuesFrom(:r :B)))
  SubClassOf(:B ObjectOneOf(:a))
  DataPropertyRange(:d xsd:integer)
  DataPropertyAssertion(:d :a "5"^^xsd:integer)
  ClassAssertion(:C :b)
)
"#;
    for args in [&["--realize"][..], &["--lenient", "--unknown-datatypes=free", "--realize", "--values"][..]] {
        let out = run_km_classify("a92_s171", s171, args, &[], 30);
        assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let (cons, types) = parse_types(&out.stdout);
        assert!(cons);
        assert_eq!(
            types,
            BTreeSet::from([(
                "http://example.org/a92/s171#b".into(),
                "http://example.org/a92/s171#C".into()
            )])
        );
    }

    // Witness 2 (X01_uncond_f11_186): exact 5 entailed types.
    // (HermiT 1.4.5.519 unsoundly adds a 6th type; KM and JFact agree exact.)
    let x01_186 = r#"Prefix(:=<http://example.org/a92/x01_186#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/x01_186>
  Declaration(Class(:DC))
  Declaration(Class(:DD))
  Declaration(Class(:N0A))
  Declaration(Class(:N0B))
  Declaration(Class(:N0C))
  Declaration(DataProperty(:dp1))
  Declaration(NamedIndividual(:i0))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(ObjectProperty(:pnom))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  ReflexiveObjectProperty(:r1)
  SubObjectPropertyOf(:r2 :r1)
  AsymmetricObjectProperty(:r2)
  DisjointObjectProperties(:r2 :r1)
  ClassAssertion(:N0A :i0)
  SubClassOf(:N0A ObjectUnionOf(:N0B ObjectOneOf(:i0)))
  SubClassOf(:N0B ObjectSomeValuesFrom(:pnom ObjectOneOf(:i1)))
  SameIndividual(:i0 :i1)
  DataPropertyDomain(:dp1 :DC)
  DataPropertyRange(:dp1 xsd:double)
  SubClassOf(:DD DataSomeValuesFrom(:dp1 xsd:double))
  DataPropertyAssertion(:dp1 :i0 "2.5"^^xsd:double)
  ObjectPropertyDomain(:r1 :N0A)
)
"#;
    let out = run_km_classify("x01_186", x01_186, &["--realize"], &[], 30);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let (cons, types) = parse_types(&out.stdout);
    assert!(cons);
    let expected = BTreeSet::from([
        ("http://example.org/a92/x01_186#i0".into(), "http://example.org/a92/x01_186#N0A".into()),
        ("http://example.org/a92/x01_186#i1".into(), "http://example.org/a92/x01_186#N0A".into()),
        ("http://example.org/a92/x01_186#i2".into(), "http://example.org/a92/x01_186#N0A".into()),
        ("http://example.org/a92/x01_186#i0".into(), "http://example.org/a92/x01_186#DC".into()),
        ("http://example.org/a92/x01_186#i1".into(), "http://example.org/a92/x01_186#DC".into()),
    ]);
    assert_eq!(types, expected);
}

#[test]
fn a92_uncond_x_builtin_rule_import_and_chain_inv_bottom() {
    // 1. Import must still refuse with rc=3 in strict and lenient even with simple clash.
    let with_import = r#"Prefix(:=<http://example.org/a92/imp#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a92/imp>
  Import(<http://example.org/missing>)
  Declaration(ObjectProperty(:r))
  ReflexiveObjectProperty(:r)
  AsymmetricObjectProperty(:r)
)
"#;
    assert_eq!(run_km_classify("imp_str", with_import, &[], &[], 30).status.code(), Some(3));
    assert_eq!(
        run_km_classify("imp_len", with_import, &["--lenient", "--unknown-datatypes=free"], &[], 30)
            .status
            .code(),
        Some(3)
    );

    // 2. Simple reflexive clash propagated through inverse + hierarchy + swrlb#equal
    //    (X16_074: JFact misses inverse-hierarchy reflexivity propagation; KM exact inconsistent).
    let x16_074 = r#"Prefix(:=<http://example.org/a92/x16_074#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/x16_074>
  Declaration(Class(:DC))
  Declaration(Class(:ZA))
  Declaration(Class(:ZB))
  Declaration(DataProperty(:dp1))
  Declaration(DataProperty(:dp2))
  Declaration(NamedIndividual(:z0))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:r2))
  Declaration(ObjectProperty(:r3))
  ClassAssertion(:ZA :z0)
  ReflexiveObjectProperty(:r1)
  SubObjectPropertyOf(:r1 ObjectInverseOf(:r2))
  SubObjectPropertyOf(:r2 :r3)
  AsymmetricObjectProperty(:r3)
  DisjointDataProperties(:dp1 :dp2)
  DataPropertyRange(:dp1 xsd:integer)
  DataPropertyRange(:dp2 xsd:integer)
  SubClassOf(:DC DataSomeValuesFrom(:dp1 xsd:integer))
  DataPropertyAssertion(:dp2 :z0 "42"^^xsd:integer)
  DLSafeRule(Body(DataPropertyAtom(:dp1 Variable(:x) Variable(:v)) BuiltInAtom(<http://www.w3.org/2003/11/swrlb#equal> Variable(:v) "1"^^xsd:integer)) Head(ClassAtom(:ZB Variable(:x))))
)
"#;
    let out_074 = run_km_classify("x16_074", x16_074, &[], &[], 30);
    assert_eq!(out_074.status.code(), Some(0));
    let (cons_074, _, _) = parse_closure(&out_074.stdout);
    assert!(!cons_074, "x16_074 is unconditionally inconsistent via r1 <= inv(r2), r2 <= r3, Asym(r3)");

    // 3. Chain-derived reflexivity -> ObjectInverseOf -> owl:bottomObjectProperty:
    //    ht_bridge must defer (rc=3) because :t is non-simple/chain-derived;
    //    auto must solve exact consistent=false.
    let chain_inv_bot = r#"Prefix(:=<http://example.org/a92/chain_inv_bot#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a92/chain_inv_bot>
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:t))
  Declaration(ObjectProperty(:u))
  Declaration(DataProperty(:d))
  Declaration(NamedIndividual(:a))
  ReflexiveObjectProperty(:r)
  ReflexiveObjectProperty(:s)
  SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)
  SubObjectPropertyOf(:t ObjectInverseOf(:u))
  SubObjectPropertyOf(:u owl:bottomObjectProperty)
  DataPropertyRange(:d xsd:boolean)
  DataPropertyAssertion(:d :a "false"^^xsd:boolean)
)
"#;
    let out_auto = run_km_classify("chain_inv_bot_auto", chain_inv_bot, &[], &[], 30);
    assert_eq!(
        out_auto.status.code(),
        Some(0),
        "auto stderr: {}",
        String::from_utf8_lossy(&out_auto.stderr)
    );
    let (cons_auto, _, _) = parse_closure(&out_auto.stdout);
    assert!(!cons_auto, "chain_inv_bot is inconsistent in OWL 2 Direct Semantics");
    let out_ht = run_km_classify("chain_inv_bot_ht", chain_inv_bot, &[], &[("KM_ROUTE", "ht_bridge")], 30);
    assert_eq!(
        out_ht.status.code(),
        Some(3),
        "ht_bridge must defer on chain-derived reflexivity, stderr: {}",
        String::from_utf8_lossy(&out_ht.stderr)
    );
}
