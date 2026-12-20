//! Regression tests for BioPortal release 2.1.1 fixes.
//!
//! Each witness reproduces a real failure on a tiny self-contained input
//! (no network, no large files) and verifies soundness at the surrounding
//! logic boundaries.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::ofn_to_symbolic_frontend;
use kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn classify_with_env(source: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-{}-{stamp}-{seq}.ofn",
        std::process::id()
    ));
    std::fs::write(&input, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command
        .env("KM_THREADS", "1")
        .env("KM_JSON_GRAPH_EDGES", "1");
    for (key, value) in extra_env {
        command.env(key, value);
    }
    command
        .args(["classify", "--route", "auto"])
        .args(extra_args)
        .arg(&input);
    let result = command.output().unwrap();
    let _ = std::fs::remove_file(input);
    result
}

fn classify_auto(source: &str, extra_args: &[&str]) -> Output {
    classify_with_env(source, extra_args, &[])
}

fn classify_symbolic(source: &str, extra_args: &[&str]) -> Output {
    classify_with_env(source, extra_args, &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")])
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        )
    })
}

fn unsat_set(v: &serde_json::Value) -> BTreeSet<String> {
    v["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect()
}

fn sub_set(v: &serde_json::Value) -> BTreeSet<(String, String)> {
    v["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let arr = pair.as_array().unwrap();
            (
                arr[0].as_str().unwrap().to_string(),
                arr[1].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

/// Minimal witness for BioPortal CRENO: huge data cardinality bounds
/// (`DataMinCardinality(5000)`, `DataMaxCardinality(3300000)`) alongside an
/// idle DL-safe rule. Before the fix, automatic symbolic-source routing only
/// recognized `Object*Cardinality >= 128`, so normalise.rs attempted O(n^2)
/// Skolem expansion and OOMed at 68.7 GiB.
#[test]
fn creno_witness_large_data_cardinalities_with_idle_rule() {
    let source = r#"Prefix(:=<http://example.org/creno#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Period))
    Declaration(Class(:PreHistoric))
    Declaration(Class(:EarlyModern))
    Declaration(Class(:ImpossiblePeriod))
    Declaration(Class(:IdleRuleClass))
    Declaration(DataProperty(:has_time_period))
    Declaration(ObjectProperty(:idle_rel))
    SubClassOf(:PreHistoric :Period)
    SubClassOf(:PreHistoric DataMinCardinality(5000 :has_time_period))
    SubClassOf(:PreHistoric DataMaxCardinality(3300000 :has_time_period))
    SubClassOf(:EarlyModern :Period)
    SubClassOf(:EarlyModern DataMinCardinality(1500 :has_time_period xsd:integer))
    SubClassOf(:EarlyModern DataMaxCardinality(1800 :has_time_period xsd:integer))
    SubClassOf(:ImpossiblePeriod DataMinCardinality(5000 :has_time_period xsd:integer))
    SubClassOf(:ImpossiblePeriod DataMaxCardinality(4999 :has_time_period xsd:integer))
    DLSafeRule(
        Body(ObjectPropertyAtom(:idle_rel Variable(<urn:swrl#x>) Variable(<urn:swrl#y>)))
        Head(ClassAtom(:IdleRuleClass Variable(<urn:swrl#x>))))
)"#;
    let output = classify_auto(source, &["--lenient", "--unknown-datatypes=free"]);
    assert!(
        output.status.success(),
        "CRENO witness failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let v = parse_json(&output);
    assert_eq!(v["consistent"], true);
    assert_eq!(v["dropped"], 0);
    assert_eq!(
        unsat_set(&v),
        BTreeSet::from([":ImpossiblePeriod".to_string()])
    );
    let subs = sub_set(&v);
    assert!(subs.contains(&(":PreHistoric".into(), ":Period".into())));
    assert!(subs.contains(&(":EarlyModern".into(), ":Period".into())));
}

/// Minimal witness for BioPortal TAON: `DataExactCardinality(2021 ... xsd:dateTime)`,
/// `DataPropertyRange` with `DataUnionOf(xsd:float xsd:int)`, `DataExactCardinality`
/// with `xsd:int`, `DatatypeRestriction(xsd:int xsd:minInclusive ...)`, and
/// `ObjectUnionOf` forcing completion probes.
#[test]
fn taon_witness_large_data_exact_cardinality_with_union_range_and_disjunction() {
    let source = r#"Prefix(:=<http://example.org/taon#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Drug))
    Declaration(Class(:Approved2021))
    Declaration(Class(:BadApproval))
    Declaration(Class(:ComboA))
    Declaration(Class(:ComboB))
    Declaration(ObjectProperty(:in_combo))
    Declaration(DataProperty(:approved_date))
    Declaration(DataProperty(:strength))
    Declaration(DataProperty(:patient_age))
    DataPropertyRange(:approved_date xsd:dateTime)
    DataPropertyRange(:strength DataUnionOf(xsd:float xsd:int))
    DataPropertyRange(:patient_age xsd:int)
    SubClassOf(:Approved2021 :Drug)
    SubClassOf(:Approved2021 ObjectIntersectionOf(
        ObjectUnionOf(
            ObjectSomeValuesFrom(:in_combo :ComboA)
            ObjectAllValuesFrom(:in_combo :ComboB))
        DataExactCardinality(2021 :approved_date xsd:dateTime)
        DataExactCardinality(50 :strength xsd:int)
        DataSomeValuesFrom(:patient_age DatatypeRestriction(xsd:int xsd:minInclusive "18"^^xsd:int))))
    SubClassOf(:BadApproval ObjectIntersectionOf(
        DataExactCardinality(2021 :approved_date xsd:dateTime)
        DataMaxCardinality(2020 :approved_date xsd:dateTime)))
)"#;
    let output = classify_auto(source, &["--lenient", "--unknown-datatypes=free"]);
    assert!(
        output.status.success(),
        "TAON witness failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let v = parse_json(&output);
    assert_eq!(v["consistent"], true);
    assert_eq!(v["dropped"], 0);
    assert_eq!(
        unsat_set(&v),
        BTreeSet::from([":BadApproval".to_string()])
    );
    let subs = sub_set(&v);
    assert!(subs.contains(&(":Approved2021".into(), ":Drug".into())));
}

/// Exact finite-range capacity checks: `xsd:boolean` (2 values) and `DataOneOf`
/// (2 values) must clash at cardinality 3 and stay satisfiable at cardinality 2.
#[test]
fn finite_boolean_and_oneof_cardinality_three_clashes() {
    let source = r#"Prefix(:=<http://example.org/fin#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:BoolOk))
    Declaration(Class(:BoolOver))
    Declaration(Class(:EnumOk))
    Declaration(Class(:EnumOver))
    Declaration(DataProperty(:bp))
    Declaration(DataProperty(:ep))
    DataPropertyRange(:bp xsd:boolean)
    DataPropertyRange(:ep DataOneOf("a"^^xsd:string "b"^^xsd:string))
    SubClassOf(:BoolOk DataMinCardinality(2 :bp xsd:boolean))
    SubClassOf(:BoolOver DataMinCardinality(3 :bp xsd:boolean))
    SubClassOf(:EnumOk DataMinCardinality(2 :ep))
    SubClassOf(:EnumOver DataMinCardinality(3 :ep))
)"#;
    let output = classify_auto(source, &[]);
    assert!(
        output.status.success(),
        "finite cover test failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let v = parse_json(&output);
    assert_eq!(v["consistent"], true);
    assert_eq!(v["dropped"], 0);
    assert_eq!(
        unsat_set(&v),
        BTreeSet::from([":BoolOver".to_string(), ":EnumOver".to_string()])
    );
}

/// Uncovered finite datatypes exceeding their value space (`xsd:short` > 65536,
/// negative `DataMaxCardinality(65536)` on `xsd:short`, `xsd:float` > 4278190083,
/// and disjoint `xsd:short` properties summing above 65536) must never produce
/// an unsound satisfiable verdict: they must either refuse (`rc != 0`) or
/// return the exact OWL 2 unsatisfiability/entailment.
#[test]
fn uncovered_finite_datatype_over_capacity_never_answers_unsoundly() {
    let cases = [
        (
            "short_min_over",
            r#"Prefix(:=<http://example.org/cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:short)
    SubClassOf(:Over DataMinCardinality(65537 :p xsd:short))
)"#,
            ":Over",
        ),
        (
            "float_min_over",
            r#"Prefix(:=<http://example.org/cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:float)
    SubClassOf(:Over DataMinCardinality(4278190084 :p xsd:float))
)"#,
            ":Over",
        ),
        (
            "disjoint_short_sum_over",
            r#"Prefix(:=<http://example.org/cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 xsd:short)
    DataPropertyRange(:p2 xsd:short)
    SubClassOf(:Over ObjectIntersectionOf(
        DataMinCardinality(40000 :p1 xsd:short)
        DataMinCardinality(40000 :p2 xsd:short)))
)"#,
            ":Over",
        ),
    ];
    for (name, source, expected_unsat) in cases {
        let output = classify_symbolic(source, &[]);
        if output.status.success() {
            let v = parse_json(&output);
            assert!(
                unsat_set(&v).contains(expected_unsat),
                "{name}: answered rc=0 without marking {expected_unsat} unsatisfiable: {v}"
            );
        } else {
            assert_eq!(
                output.status.code(),
                Some(3),
                "{name}: expected rc=3 refusal, got {:?}: {}",
                output.status.code(),
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
    let left_over = r#"Prefix(:=<http://example.org/cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:short)
    SubClassOf(DataMaxCardinality(65536 :p xsd:short) :B)
)"#;
    let output = classify_symbolic(left_over, &[]);
    assert_eq!(
        output.status.code(),
        Some(3),
        "negative DataMaxCardinality(65536) on xsd:short must refuse in symbolic mode, got {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Unqualified high data cardinality beside a closed nominal object domain
/// (`owl:Thing <= {:a}`): data values are disjoint from objects in OWL 2, so
/// `:C` is satisfiable (200 data values do not collide with the single object
/// `:a`). Must never report `:C` unsatisfiable.
#[test]
fn unqualified_high_data_cardinality_beside_closed_nominal_domain_is_sound() {
    let source = r#"Prefix(:=<http://example.org/sort#>)
Ontology(
    Declaration(Class(:C))
    Declaration(DataProperty(:p))
    Declaration(NamedIndividual(:a))
    SubClassOf(owl:Thing ObjectOneOf(:a))
    SubClassOf(:C DataMinCardinality(200 :p))
)"#;
    let sym = classify_symbolic(source, &[]);
    assert_eq!(
        sym.status.code(),
        Some(3),
        "symbolic mode must defer on unqualified data cardinality beside closed nominal domain: {}",
        String::from_utf8_lossy(&sym.stderr)
    );
    let output = classify_auto(source, &[]);
    if output.status.success() {
        let v = parse_json(&output);
        assert_eq!(v["consistent"], true);
        assert!(
            !unsat_set(&v).contains(":C") && !unsat_set(&v).contains("http://example.org/sort#C"),
            "unsoundly treated data successors as objects in {{:a}}: {v}"
        );
    } else {
        assert_eq!(output.status.code(), Some(3));
    }
}

/// An inconsistent functional data-property ABox beside a high data
/// cardinality must not be silently dropped by the symbolic-source path.
#[test]
fn symbolic_source_never_ignores_contradictory_data_property_assertions() {
    let source = r#"Prefix(:=<http://example.org/abox#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A))
    Declaration(DataProperty(:big))
    Declaration(DataProperty(:func))
    Declaration(NamedIndividual(:a))
    FunctionalDataProperty(:func)
    SubClassOf(:A DataMinCardinality(200 :big xsd:string))
    DataPropertyAssertion(:func :a "one"^^xsd:string)
    DataPropertyAssertion(:func :a "two"^^xsd:string)
)"#;
    let sym = classify_symbolic(source, &[]);
    assert_eq!(
        sym.status.code(),
        Some(3),
        "symbolic mode must reject uncarried data assertions: {}",
        String::from_utf8_lossy(&sym.stderr)
    );
    let output = classify_auto(source, &[]);
    if output.status.success() {
        let v = parse_json(&output);
        assert_eq!(
            v["consistent"], false,
            "missed functional data-property ABox contradiction: {v}"
        );
    } else {
        assert_eq!(output.status.code(), Some(3));
    }
}

/// Complement capacity inside a finite datatype (`xsd:short \ xsd:byte` has
/// 65,536 - 256 = 65,280 values) must never report `>= 65281` satisfiable,
/// while a non-disjoint subproperty DAG sharing values over `xsd:short` stays
/// satisfiable at `40000` per subproperty.
#[test]
fn finite_complement_capacity_and_subproperty_sharing_are_sound() {
    let compl_over = r#"Prefix(:=<http://example.org/cap2#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:short)
    SubClassOf(:Over DataMinCardinality(65281 :p DataComplementOf(xsd:byte)))
)"#;
    let sym = classify_symbolic(compl_over, &[]);
    if sym.status.success() {
        let v = parse_json(&sym);
        assert!(
            unsat_set(&v).contains(":Over"),
            "short\\byte has 65280 values; >=65281 cannot be SAT: {v}"
        );
    } else {
        assert_eq!(sym.status.code(), Some(3));
    }

    let subprop_shared = r#"Prefix(:=<http://example.org/cap2#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Ok))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:q))
    SubDataPropertyOf(:p1 :q)
    SubDataPropertyOf(:p2 :q)
    DataPropertyRange(:q xsd:short)
    SubClassOf(:Ok ObjectIntersectionOf(
        DataMinCardinality(200 :p1)
        DataMinCardinality(200 :p2)
        DataMaxCardinality(250 :q)))
)"#;
    let out = classify_auto(subprop_shared, &[]);
    assert!(
        out.status.success(),
        "non-disjoint subproperties sharing 200 xsd:short values should classify: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty(), ":Ok must stay satisfiable: {v}");
}

/// Pairwise-disjoint data properties with distinct decimal ranges (`xsd:long`,
/// `xsd:nonNegativeInteger`, `xsd:positiveInteger`) must NOT merge their
/// node-label vocabularies (a single data node cannot carry two disjoint roles
/// from the same individual), while still summing capacity budgets across the
/// disjoint component (so finite-range pigeonhole stays fail-closed).
#[test]
fn disjoint_data_properties_separate_vocabularies_and_sum_capacities() {
    let bcio_shape = r#"Prefix(:=<http://example.org/bcio#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A))
    Declaration(Class(:B))
    Declaration(Class(:C))
    Declaration(ObjectProperty(:r))
    Declaration(DataProperty(:pLong))
    Declaration(DataProperty(:pNonNeg))
    Declaration(DataProperty(:pPos))
    Declaration(NamedIndividual(:a))
    DisjointDataProperties(:pLong :pNonNeg :pPos)
    FunctionalDataProperty(:pLong)
    FunctionalDataProperty(:pNonNeg)
    FunctionalDataProperty(:pPos)
    DataPropertyRange(:pLong xsd:long)
    DataPropertyRange(:pNonNeg xsd:nonNegativeInteger)
    DataPropertyRange(:pPos xsd:positiveInteger)
    SubClassOf(:A ObjectIntersectionOf(
        ObjectUnionOf(:B :C)
        ObjectMinCardinality(2 :r :B)
        DataExactCardinality(1 :pLong xsd:long)))
    SubClassOf(:B DataExactCardinality(1 :pNonNeg xsd:nonNegativeInteger))
    SubClassOf(:C DataExactCardinality(1 :pPos xsd:positiveInteger))
    ClassAssertion(:A :a)
)"#;
    let out = classify_auto(bcio_shape, &[]);
    assert!(
        out.status.success(),
        "disjoint decimal-range properties must classify: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());

    // Capacity sum across disjoint roles must still reject over-capacity finite ranges.
    let disjoint_over = r#"Prefix(:=<http://example.org/bcio#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 xsd:short)
    DataPropertyRange(:p2 xsd:short)
    SubClassOf(:Over ObjectIntersectionOf(
        DataMinCardinality(40000 :p1 xsd:short)
        DataMinCardinality(40000 :p2 xsd:short)))
)"#;
    let sym = classify_symbolic(disjoint_over, &[]);
    if sym.status.success() {
        let v = parse_json(&sym);
        assert!(
            unsat_set(&v).contains(":Over"),
            "disjoint 40000 + 40000 over xsd:short (65536 values) cannot be SAT: {v}"
        );
    } else {
        assert_eq!(sym.status.code(), Some(3));
    }
}

/// OM witness: combining `ObjectAllValuesFrom(r, D)` with `ObjectExactCardinality(1, r)`
/// inside `EquivalentClasses` folds cleanly to `ObjectSomeValuesFrom(r, D)` (plus
/// `ObjectMaxCardinality(1, r)` when `r` is not globally functional). Both
/// functional and non-functional directions must preserve exact semantics.
#[test]
fn om_witness_exact_one_forall_functional_and_non_functional() {
    let source = r#"Prefix(:=<http://example.org/om#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:Unit))
    Declaration(Class(:BaseUnit))
    Declaration(Class(:PrefixedUnit))
    Declaration(Class(:DivUnit))
    Declaration(Class(:SubFunc))
    Declaration(Class(:OneDenom))
    Declaration(Class(:TwoDenom))
    Declaration(ObjectProperty(:hasUnit))
    Declaration(ObjectProperty(:hasDenom))
    Declaration(NamedIndividual(:m))
    FunctionalObjectProperty(:hasUnit)
    ClassAssertion(:BaseUnit :m)
    EquivalentClasses(:PrefixedUnit ObjectIntersectionOf(
        :Unit
        ObjectAllValuesFrom(:hasUnit :BaseUnit)
        ObjectExactCardinality(1 :hasUnit)))
    EquivalentClasses(:DivUnit ObjectIntersectionOf(
        :Unit
        ObjectAllValuesFrom(:hasDenom :BaseUnit)
        ObjectExactCardinality(1 :hasDenom)))
    SubClassOf(:SubFunc ObjectIntersectionOf(:Unit ObjectHasValue(:hasUnit :m)))
    SubClassOf(:OneDenom ObjectIntersectionOf(
        :Unit
        ObjectSomeValuesFrom(:hasDenom :BaseUnit)
        ObjectMaxCardinality(1 :hasDenom)))
    SubClassOf(:TwoDenom ObjectIntersectionOf(
        :Unit
        ObjectMinCardinality(2 :hasDenom :BaseUnit)))
)"#;
    let out = classify_auto(source, &[]);
    assert!(
        out.status.success(),
        "OM witness failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty(), "all classes satisfiable: {v}");
    let subs = sub_set(&v);
    assert!(
        subs.contains(&(":SubFunc".into(), ":PrefixedUnit".into())),
        "functional hasUnit + BaseUnit witness must imply PrefixedUnit: {subs:?}"
    );
    assert!(
        subs.contains(&(":OneDenom".into(), ":DivUnit".into())),
        "non-functional =1 hasDenom.BaseUnit must imply DivUnit: {subs:?}"
    );
    assert!(
        !subs.contains(&(":TwoDenom".into(), ":DivUnit".into())),
        "non-functional >=2 hasDenom.BaseUnit must NOT imply DivUnit: {subs:?}"
    );
}

/// Soundness traps for exact-one conjunction folding:
/// 1. Qualified `ObjectMaxCardinality(1, r, Q)` MUST NOT fold `Forall(r, D)`.
/// 2. `Forall(r, D) ⊓ AtMost(1, r)` without an existential MUST still admit
///    individuals with 0 `r`-successors.
/// 3. `InverseFunctionalObjectProperty(inv)` with `ObjectInverseOf(inv)` folds
///    exact-one universal conjunctions soundly in both polarities.
#[test]
fn om_exact_one_soundness_traps_qualified_atmost_and_zero_successors() {
    let source = r#"Prefix(:=<http://example.org/omtrap#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:D))
    Declaration(Class(:Q))
    Declaration(Class(:QualDef))
    Declaration(Class(:Mixed))
    Declaration(Class(:AtMostDef))
    Declaration(Class(:ZeroSucc))
    Declaration(Class(:InvDef))
    Declaration(Class(:InvSub))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:inv))
    InverseFunctionalObjectProperty(:inv)
    EquivalentClasses(:QualDef ObjectIntersectionOf(
        ObjectAllValuesFrom(:r :D)
        ObjectSomeValuesFrom(:r :Q)
        ObjectMaxCardinality(1 :r :Q)))
    SubClassOf(:Mixed ObjectIntersectionOf(
        ObjectSomeValuesFrom(:r ObjectIntersectionOf(:Q :D))
        ObjectSomeValuesFrom(:r ObjectIntersectionOf(ObjectComplementOf(:Q) ObjectComplementOf(:D)))
        ObjectMaxCardinality(1 :r :Q)))
    EquivalentClasses(:AtMostDef ObjectIntersectionOf(
        ObjectAllValuesFrom(:r :D)
        ObjectMaxCardinality(1 :r)))
    SubClassOf(:ZeroSucc ObjectMaxCardinality(0 :r))
    EquivalentClasses(:InvDef ObjectIntersectionOf(
        ObjectAllValuesFrom(ObjectInverseOf(:inv) :D)
        ObjectExactCardinality(1 ObjectInverseOf(:inv))))
    SubClassOf(:InvSub ObjectSomeValuesFrom(ObjectInverseOf(:inv) :D))
)"#;
    let out = classify_auto(source, &[]);
    assert!(
        out.status.success(),
        "OM soundness traps failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty(), "all trap classes satisfiable: {v}");
    let subs = sub_set(&v);
    assert!(
        !subs.contains(&(":Mixed".into(), ":QualDef".into())),
        "qualified <=1 r.Q must NOT fold Forall(r, D): {subs:?}"
    );
    assert!(
        subs.contains(&(":ZeroSucc".into(), ":AtMostDef".into())),
        "Forall(r, D) and <=1 r without Exists must still subsume 0-successor class: {subs:?}"
    );
    assert!(
        subs.contains(&(":InvSub".into(), ":InvDef".into())),
        "InverseFunctional(inv) makes ObjectInverseOf(inv) functional: {subs:?}"
    );
}

/// Functional and non-functional `DataProperty` with `DataAllValuesFrom` and
/// `DataExactCardinality(1)` preserves exact entailments and counterexamples.
#[test]
fn om_exact_one_data_property_functional_and_non_functional() {
    let source = r#"Prefix(:=<http://example.org/omdata#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Measure))
    Declaration(Class(:FactorDouble))
    Declaration(Class(:SubDouble))
    Declaration(Class(:MultiTag))
    Declaration(Class(:SingleTag))
    Declaration(DataProperty(:hasFactor))
    Declaration(DataProperty(:hasTag))
    FunctionalDataProperty(:hasFactor)
    EquivalentClasses(:FactorDouble ObjectIntersectionOf(
        :Measure
        DataAllValuesFrom(:hasFactor xsd:double)
        DataExactCardinality(1 :hasFactor)))
    SubClassOf(:SubDouble ObjectIntersectionOf(
        :Measure
        DataHasValue(:hasFactor "2.5"^^xsd:double)))
    EquivalentClasses(:SingleTag ObjectIntersectionOf(
        DataAllValuesFrom(:hasTag xsd:string)
        DataExactCardinality(1 :hasTag)))
    SubClassOf(:MultiTag DataMinCardinality(2 :hasTag xsd:string))
)"#;
    let out = classify_auto(source, &[]);
    assert!(
        out.status.success(),
        "OM data property witness failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());
    let subs = sub_set(&v);
    assert!(
        subs.contains(&(":SubDouble".into(), ":FactorDouble".into())),
        "functional DataHasValue(double) must imply FactorDouble: {subs:?}"
    );
    assert!(
        !subs.contains(&(":MultiTag".into(), ":SingleTag".into())),
        "non-functional >=2 hasTag must NOT imply SingleTag: {subs:?}"
    );
}

/// BERO witness: a native-nominal ontology (`ObjectOneOf` + ABox assertions)
/// carrying an unguarded TOP fallback GCI from
/// `EquivalentClasses(:Eco, ObjectUnionOf(:EcoSub, ObjectAllValuesFrom(:partOf, :Env)))`.
/// Pure anonymous saturation nodes (and disjunct-choice passes) remain sound
/// under disjoint union with the verified ABox model, while nominal-connected
/// classes and 0-successor classes still derive exact consequences.
#[test]
fn bero_witness_native_nominal_with_unguarded_top_gci() {
    let source = r#"Prefix(:=<http://example.org/bero#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:Eco))
    Declaration(Class(:EcoSub))
    Declaration(Class(:Env))
    Declaration(Class(:Super))
    Declaration(Class(:Obs))
    Declaration(Class(:PureA))
    Declaration(Class(:PureB))
    Declaration(Class(:ZeroPart))
    Declaration(Class(:NomReach))
    Declaration(Class(:FromInd))
    Declaration(ObjectProperty(:partOf))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    Declaration(NamedIndividual(:c))
    ClassAssertion(:FromInd :a)
    ClassAssertion(:FromInd :b)
    ClassAssertion(:FromInd :c)
    EquivalentClasses(:Eco ObjectUnionOf(:EcoSub ObjectAllValuesFrom(:partOf :Env)))
    SubClassOf(:Eco :Super)
    SubClassOf(:Obs ObjectSomeValuesFrom(:p ObjectOneOf(:a :b :c)))
    SubClassOf(ObjectSomeValuesFrom(:p :FromInd) :PureB)
    SubClassOf(:PureA ObjectSomeValuesFrom(:q :PureB))
    SubClassOf(:ZeroPart ObjectMaxCardinality(0 :partOf))
    SubClassOf(:NomReach ObjectSomeValuesFrom(:p ObjectOneOf(:a)))
)"#;
    let out = classify_auto(source, &[]);
    assert!(
        out.status.success(),
        "BERO witness failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty(), "all classes satisfiable: {v}");
    let subs = sub_set(&v);
    assert!(
        subs.contains(&(":ZeroPart".into(), ":Eco".into())),
        "0 partOf-successors satisfies ∀partOf.Env hence :Eco: {subs:?}"
    );
    assert!(
        subs.contains(&(":ZeroPart".into(), ":Super".into())),
        ":ZeroPart <= :Eco <= :Super must hold: {subs:?}"
    );
    assert!(
        subs.contains(&(":Obs".into(), ":PureB".into())),
        ":Obs reaches {{a,b,c}} all of which are :FromInd, so :Obs <= :PureB: {subs:?}"
    );
    assert!(
        subs.contains(&(":NomReach".into(), ":PureB".into())),
        ":NomReach reaches {{a}} : :FromInd, so :NomReach <= :PureB: {subs:?}"
    );
    assert!(
        !subs.contains(&(":PureA".into(), ":Eco".into())),
        ":PureA need not be :Eco: {subs:?}"
    );
    assert!(
        !subs.contains(&(":PureA".into(), ":FromInd".into())),
        ":PureA must NOT inherit ABox assertions: {subs:?}"
    );
}

/// Soundness traps for lifting `unguarded_top_gcis == 0` on native-nominal
/// saturation and disjunct-choice refinement:
/// 1. `¬:B ⊑ {a}` with `:B ⊑ ⊥` (`TopFallback` GCI, `unguarded_top_gcis >= 1`)
///    forces `owl:Thing ⊑ {a}`, so every class must inherit `:a`'s asserted types.
/// 2. `¬:B ⊑ {a}` with `:B` satisfiable and `:a : ¬:PureSub` forces `:PureSub ⊑ :B`,
///    without forcing `:PureSub ⊑ :Forced`.
/// 3. Closed two-element domain `owl:Thing ⊑ {a, b}` forces shared types of `:a`
///    and `:b` onto every class, without forcing `:OnlyA`.
/// 4. Negated nominal GCI `¬{a} ⊑ :Other` with `:a : ¬:PureSub` forces `:PureSub ⊑ :Other`.
#[test]
fn bero_soundness_traps_nominal_top_disjunctions_and_closed_domains() {
    let trap1_forced_singleton = r#"Prefix(:=<http://example.org/btrap1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:PureSub))
    Declaration(Class(:B))
    Declaration(Class(:Forced))
    Declaration(NamedIndividual(:a))
    ClassAssertion(:Forced :a)
    SubClassOf(:B owl:Nothing)
    SubClassOf(ObjectComplementOf(:B) ObjectOneOf(:a))
)"#;
    let out1 = classify_auto(trap1_forced_singleton, &[]);
    assert!(out1.status.success(), "trap1 failed: {}", String::from_utf8_lossy(&out1.stderr));
    let v1 = parse_json(&out1);
    assert_eq!(v1["consistent"], true);
    let subs1 = sub_set(&v1);
    assert!(
        subs1.contains(&(":PureSub".into(), ":Forced".into())),
        "¬B <= {{a}} with B <= bot must force PureSub <= Forced: {subs1:?}"
    );

    let trap2_sat_disjunct = r#"Prefix(:=<http://example.org/btrap2#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:PureSub))
    Declaration(Class(:B))
    Declaration(Class(:Forced))
    Declaration(NamedIndividual(:a))
    ClassAssertion(:Forced :a)
    ClassAssertion(ObjectComplementOf(:PureSub) :a)
    SubClassOf(ObjectComplementOf(:B) ObjectOneOf(:a))
)"#;
    let out2 = classify_auto(trap2_sat_disjunct, &[]);
    assert!(out2.status.success(), "trap2 failed: {}", String::from_utf8_lossy(&out2.stderr));
    let v2 = parse_json(&out2);
    assert_eq!(v2["consistent"], true);
    let subs2 = sub_set(&v2);
    assert!(
        subs2.contains(&(":PureSub".into(), ":B".into())),
        "a : !PureSub and !B <= {{a}} must force PureSub <= B: {subs2:?}"
    );
    assert!(
        !subs2.contains(&(":PureSub".into(), ":Forced".into())),
        "anonymous PureSub in B must NOT be forced into Forced: {subs2:?}"
    );

    let trap3_closed_pair = r#"Prefix(:=<http://example.org/btrap3#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:PureSub))
    Declaration(Class(:Shared))
    Declaration(Class(:OnlyA))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    ClassAssertion(:Shared :a)
    ClassAssertion(:Shared :b)
    ClassAssertion(:OnlyA :a)
    ClassAssertion(ObjectComplementOf(:OnlyA) :b)
    SubClassOf(owl:Thing ObjectOneOf(:a :b))
)"#;
    let out3 = classify_auto(trap3_closed_pair, &[]);
    assert!(out3.status.success(), "trap3 failed: {}", String::from_utf8_lossy(&out3.stderr));
    let v3 = parse_json(&out3);
    assert_eq!(v3["consistent"], true);
    let subs3 = sub_set(&v3);
    assert!(
        subs3.contains(&(":PureSub".into(), ":Shared".into())),
        "Thing <= {{a, b}} with a,b : Shared must force PureSub <= Shared: {subs3:?}"
    );
    assert!(
        !subs3.contains(&(":PureSub".into(), ":OnlyA".into())),
        "b : !OnlyA refutes PureSub <= OnlyA: {subs3:?}"
    );

    let trap4_negated_nominal_gci = r#"Prefix(:=<http://example.org/btrap4#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:PureSub))
    Declaration(Class(:FreeSub))
    Declaration(Class(:Other))
    Declaration(NamedIndividual(:a))
    ClassAssertion(ObjectComplementOf(:PureSub) :a)
    SubClassOf(ObjectComplementOf(ObjectOneOf(:a)) :Other)
)"#;
    let out4 = classify_auto(trap4_negated_nominal_gci, &[]);
    assert!(out4.status.success(), "trap4 failed: {}", String::from_utf8_lossy(&out4.stderr));
    let v4 = parse_json(&out4);
    assert_eq!(v4["consistent"], true);
    let subs4 = sub_set(&v4);
    assert!(
        subs4.contains(&(":PureSub".into(), ":Other".into())),
        "a : !PureSub and !{{a}} <= Other must force PureSub <= Other: {subs4:?}"
    );
    assert!(
        !subs4.contains(&(":FreeSub".into(), ":Other".into())),
        "FreeSub can be realized at a without Other: {subs4:?}"
    );
}

/// Quarantine check: when an unguarded TOP disjunction triggers disjunct-choice
/// refinement on a native-ABox ontology, a nominal-connected class must NOT be
/// settled by disjunct-choice bounds and must still derive ABox consequences.
#[test]
fn bero_nominal_connected_quarantined_from_disjunct_choice() {
    let source = r#"Prefix(:=<http://example.org/bquar#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:NomSub))
    Declaration(Class(:PureSub))
    Declaration(Class(:FromA))
    Declaration(Class(:Alt1))
    Declaration(Class(:Alt2))
    Declaration(Class(:Guard))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:a))
    ClassAssertion(:FromA :a)
    SubClassOf(:NomSub ObjectOneOf(:a))
    SubClassOf(ObjectAllValuesFrom(:r :Guard) ObjectUnionOf(:Alt1 :Alt2))
)"#;
    let envs: [&[(&str, &str)]; 2] = [&[], &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")]];
    for extra in envs {
        let out = classify_with_env(source, &[], extra);
        assert!(
            out.status.success(),
            "quarantine test failed (env={extra:?}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":NomSub".into(), ":FromA".into())),
            "NomSub <= {{a}} with a : FromA must entail NomSub <= FromA (env={extra:?}): {subs:?}"
        );
        assert!(
            !subs.contains(&(":PureSub".into(), ":FromA".into())),
            "PureSub must NOT entail FromA (env={extra:?}): {subs:?}"
        );
    }
}

/// When an unguarded TOP disjunction has an unsatisfiable first disjunct, the
/// `first` disjunct-choice pass clashes every node (`settled == 0`, `blamed > 0`).
/// Disjunct-choice refinement must still proceed to `mixed` / `last+r` and
/// preserve exact semantics.
#[test]
fn bero_or_choice_recovers_when_first_pass_clashes_on_top() {
    let source = r#"Prefix(:=<http://example.org/bclash#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:Bad))
    Declaration(Class(:Good))
    Declaration(Class(:A))
    Declaration(Class(:B))
    Declaration(Class(:C))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:ind))
    ClassAssertion(:Good :ind)
    SubClassOf(:Bad owl:Nothing)
    SubClassOf(owl:Thing ObjectUnionOf(:Bad ObjectSomeValuesFrom(:r :Good) :C))
    SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:ind)))
    SubClassOf(ObjectSomeValuesFrom(:r :Good) :B)
)"#;
    let envs: [&[(&str, &str)]; 2] = [&[], &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")]];
    for extra in envs {
        let out = classify_with_env(source, &[], extra);
        assert!(
            out.status.success(),
            "first-pass TOP clash test failed (env={extra:?}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        let unsat = unsat_set(&v);
        assert!(
            unsat.contains(":Bad"),
            ":Bad must be unsatisfiable (env={extra:?}): {unsat:?}"
        );
        assert!(
            !unsat.contains(":A") && !unsat.contains(":C"),
            ":A and :C must stay satisfiable (env={extra:?}): {unsat:?}"
        );
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":A".into(), ":B".into())),
            ":A <= exists r.{{ind}} <= exists r.Good <= :B must hold (env={extra:?}): {subs:?}"
        );
        assert!(
            !subs.contains(&(":C".into(), ":B".into())),
            ":C satisfies the TOP disjunction via :C without needing exists r.Good (env={extra:?}): {subs:?}"
        );
    }
}

/// BERO-like idle-rules ontology combining closed enumerations with a pure
/// leaf nominal-bearing subclass (`SubClassOf(:Y exists r.{a, b})`): must take
/// the single-run exact path (no second sandwich pass) and preserve exact
/// subsumptions.
#[test]
fn idle_rules_leaf_nominal_single_run_exact_and_sound() {
    let source = r#"Prefix(:=<http://example.org/leafnom#>)
Ontology(
    Declaration(Class(:X))
    Declaration(Class(:XP))
    Declaration(Class(:Y))
    Declaration(Class(:YP))
    Declaration(Class(:YGrand))
    Declaration(Class(:Tag))
    Declaration(Class(:A))
    Declaration(Class(:B))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(NamedIndividual(:x1))
    Declaration(NamedIndividual(:x2))
    Declaration(NamedIndividual(:y1))
    Declaration(NamedIndividual(:y2))
    SubClassOf(:X :XP)
    EquivalentClasses(:X ObjectOneOf(:x1 :x2))
    DifferentIndividuals(:x1 :x2)
    SubClassOf(:YP :YGrand)
    SubClassOf(:Y :YP)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:y1 :y2)))
    ClassAssertion(:Tag :y1)
    ClassAssertion(:Tag :y2)
    SubClassOf(:A :B)
    DLSafeRule(
        Body(ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>)))
        Head(ObjectPropertyAtom(:q Variable(<urn:v#x>) Variable(<urn:v#y>)))
    )
)"#;
    let out = classify_with_env(
        source,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(
        out.status.success(),
        "leaf nominal single-run failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "expected single-run certificate on leaf nominal ontology, stderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("idle rules (sandwich):"),
        "must not fall through to the two-run sandwich, stderr:\n{stderr}"
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());
    let subs = sub_set(&v);
    assert!(subs.contains(&(":X".into(), ":XP".into())));
    assert!(subs.contains(&(":Y".into(), ":YP".into())));
    assert!(subs.contains(&(":Y".into(), ":YGrand".into())));
    assert!(subs.contains(&(":A".into(), ":B".into())));
}

/// Soundness trap for leaf-nominal idle rules: when `S`'s rule-blocking
/// constraint (`N <= not D`) would make a leaf nominal class `:Y` spuriously
/// unsatisfiable or give `:Y` a spurious superclass in `S`, the single-run
/// certificate must reject `S` and never publish the spurious entailment.
#[test]
fn idle_rules_leaf_nominal_spurious_unsat_and_super_fail_closed() {
    // Trap 1: `S` forces `a : not D` to block `D(?x) -> H(?x)`, making
    // `:Y <= exists r.{a} and forall r.D` unsatisfiable in `S`, even though in
    // `O` setting `a : D, H` keeps `:Y` satisfiable.
    let trap_unsat = r#"Prefix(:=<http://example.org/leaftrap1#>)
Ontology(
    Declaration(Class(:Y))
    Declaration(Class(:YP))
    Declaration(Class(:D))
    Declaration(Class(:H))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:a))
    SubClassOf(:Y :YP)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    SubClassOf(:Y ObjectAllValuesFrom(:r :D))
    DLSafeRule(
        Body(ClassAtom(:D Variable(<urn:v#x>)))
        Head(ClassAtom(:H Variable(<urn:v#x>)))
    )
)"#;
    let out1 = classify_with_env(trap_unsat, &["--lenient", "--unknown-datatypes=free"], &[]);
    if out1.status.success() {
        let v1 = parse_json(&out1);
        assert_eq!(v1["consistent"], true);
        let unsat1 = unsat_set(&v1);
        assert!(
            !unsat1.contains(":Y"),
            "must never publish spurious unsatisfiability of :Y from S: {unsat1:?}"
        );
    }

    // Trap 2: `S` forces `a : not D` which forces `a : E` from `a : D or E`,
    // spuriously entailing `:Y <= :Sup` in `S` while `O |/= :Y <= :Sup`.
    let trap_super = r#"Prefix(:=<http://example.org/leaftrap2#>)
Ontology(
    Declaration(Class(:Y))
    Declaration(Class(:YP))
    Declaration(Class(:D))
    Declaration(Class(:E))
    Declaration(Class(:H))
    Declaration(Class(:Sup))
    Declaration(ObjectProperty(:r))
    Declaration(NamedIndividual(:a))
    SubClassOf(:Y :YP)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    ClassAssertion(ObjectUnionOf(:D :E) :a)
    SubClassOf(ObjectSomeValuesFrom(:r :E) :Sup)
    DLSafeRule(
        Body(ClassAtom(:D Variable(<urn:v#x>)))
        Head(ClassAtom(:H Variable(<urn:v#x>)))
    )
)"#;
    let out2 = classify_with_env(trap_super, &["--lenient", "--unknown-datatypes=free"], &[]);
    if out2.status.success() {
        let v2 = parse_json(&out2);
        assert_eq!(v2["consistent"], true);
        let subs2 = sub_set(&v2);
        assert!(
            !subs2.contains(&(":Y".into(), ":Sup".into())),
            "must never publish spurious :Y <= :Sup from S: {subs2:?}"
        );
    }
}

/// Soundness trap: when a leaf nominal class `:Y` genuinely entails a real
/// superclass `:Sup` through its nominal (`:Y <= exists r.{a}`, `a : Tag`,
/// `exists r.Tag <= :Sup`), the single-run check conservatively declines `:Y`
/// (since `:Sup` is not reachable from told named superclasses), caches `S`,
/// and the sandwich verifies `weak == S` without losing `:Y <= :Sup`.
#[test]
fn idle_rules_leaf_nominal_real_inferred_super_preserved_via_cached_sandwich() {
    let source = r#"Prefix(:=<http://example.org/leafreal#>)
Ontology(
    Declaration(Class(:Y))
    Declaration(Class(:YP))
    Declaration(Class(:Tag))
    Declaration(Class(:Sup))
    Declaration(ObjectProperty(:r))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(NamedIndividual(:a))
    SubClassOf(:Y :YP)
    SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
    ClassAssertion(:Tag :a)
    SubClassOf(ObjectSomeValuesFrom(:r :Tag) :Sup)
    DLSafeRule(
        Body(ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>)))
        Head(ObjectPropertyAtom(:q Variable(<urn:v#x>) Variable(<urn:v#y>)))
    )
)"#;
    let out = classify_with_env(
        source,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(
        out.status.success(),
        "cached sandwich test failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("idle rules sandwich: exact taxonomy verified (cached strong)"),
        "expected cached strong reuse in sandwich, stderr:\n{stderr}"
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    let subs = sub_set(&v);
    assert!(
        subs.contains(&(":Y".into(), ":Sup".into())),
        "must preserve real inferred :Y <= :Sup: {subs:?}"
    );
}

/// Post-F7 counterpart of `a83`'s `M_F13_06` guard: on `v2.1.1` (with F7
/// `integral_cells_for_vocabulary`), a single cardinality `>= 9901` on the
/// derived cell `[100, 10000]` is rejected one stage earlier in
/// `source_bridge_input()`. With `DisjointDataProperties(:p1 :p2)`, two
/// left-side `DataMaxCardinality(4949)` restrictions keep `data_count_bound`
/// at `4950 + 4950 = 9900 < 9901` so `source_bridge_input()` succeeds, while
/// the summed disjoint-group requirement (`4950 + 4950 + 3 + 2 = 9905 > 9901`)
/// is caught by `datatype_bridge_route_exact`.
#[test]
fn f13_post_f7_disjoint_left_atmost_over_cell_capacity() {
    let over = r#"Prefix(:=<http://example.org/a73_f13_06_postf7#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B1))
    Declaration(Class(:B2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:p3))
    SubDataPropertyOf(:p1 :p3)
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "100"^^xsd:integer))
    DataPropertyRange(:p3 DatatypeRestriction(xsd:integer xsd:maxInclusive "10000"^^xsd:integer))
    DataPropertyRange(:p2 xsd:integer)
    SubClassOf(DataMaxCardinality(4949 :p1) :B1)
    SubClassOf(DataMaxCardinality(4949 :p2) :B2)
)"#;
    let tin_over = ofn_to_symbolic_frontend(over)
        .expect("parse over")
        .source_bridge_input()
        .expect("bridge input over");
    assert!(
        !datatype_bridge_route_exact(&tin_over, true),
        "disjoint left-side DataMaxCardinality(4949) pair exceeds 9901 cell capacity"
    );

    let safe = r#"Prefix(:=<http://example.org/a73_f13_06_postf7#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B1))
    Declaration(Class(:B2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:p3))
    SubDataPropertyOf(:p1 :p3)
    DisjointDataProperties(:p1 :p2)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "100"^^xsd:integer))
    DataPropertyRange(:p3 DatatypeRestriction(xsd:integer xsd:maxInclusive "10000"^^xsd:integer))
    DataPropertyRange(:p2 xsd:integer)
    SubClassOf(DataMaxCardinality(4947 :p1) :B1)
    SubClassOf(DataMaxCardinality(4947 :p2) :B2)
)"#;
    let tin_safe = ofn_to_symbolic_frontend(safe)
        .expect("parse safe")
        .source_bridge_input()
        .expect("bridge input safe");
    assert!(
        datatype_bridge_route_exact(&tin_safe, true),
        "disjoint left-side DataMaxCardinality(4947) pair fits within 9901 cell capacity"
    );
}

/// Post-F7 counterpart of `a83`'s `M_F13_09` guard: under `v2.1.1` (F7),
/// using `DisjointDataProperties(:p1 :p2)` keeps `data_count_bound`
/// (`2497 + 2497 = 4994`) below `[0, 5000]`'s 5,001 values so
/// `source_bridge_input()` succeeds, while the disjoint requirement
/// (`2497 + 2497 + 5 + 2 = 5001`) exceeds the 5,000 remaining free values
/// after subtracting the `cover_only` literal `"0"^^xsd:integer` from
/// `nonNegativeInteger -> positiveInteger ∨ "0"`.
#[test]
fn f13_post_f7_disjoint_cover_only_literals_above_two() {
    let over = r#"Prefix(:=<http://example.org/a73_f13_09_postf7#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A1))
    Declaration(Class(:A2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:p3))
    Declaration(DataProperty(:q))
    Declaration(DataProperty(:r))
    SubDataPropertyOf(:p1 :p3)
    DisjointDataProperties(:p1 :p2)
    SubDataPropertyOf(:r :q)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer))
    DataPropertyRange(:p3 DatatypeRestriction(xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
    DataPropertyRange(:p2 xsd:integer)
    DataPropertyRange(:q xsd:nonNegativeInteger)
    DataPropertyRange(:r xsd:positiveInteger)
    SubClassOf(:A1 DataMinCardinality(2497 :p1))
    SubClassOf(:A2 DataMinCardinality(2497 :p2))
)"#;
    let tin_over = ofn_to_symbolic_frontend(over)
        .expect("parse over")
        .source_bridge_input()
        .expect("bridge input over");
    assert!(
        !datatype_bridge_route_exact(&tin_over, true),
        "cell [0,5000] minus cover_only literal 0 has 5000 free values < 5001 required"
    );

    let safe = r#"Prefix(:=<http://example.org/a73_f13_09_postf7#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A1))
    Declaration(Class(:A2))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:p3))
    Declaration(DataProperty(:q))
    Declaration(DataProperty(:r))
    SubDataPropertyOf(:p1 :p3)
    DisjointDataProperties(:p1 :p2)
    SubDataPropertyOf(:r :q)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer))
    DataPropertyRange(:p3 DatatypeRestriction(xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
    DataPropertyRange(:p2 xsd:integer)
    DataPropertyRange(:q xsd:nonNegativeInteger)
    DataPropertyRange(:r xsd:positiveInteger)
    SubClassOf(:A1 DataMinCardinality(2497 :p1))
    SubClassOf(:A2 DataMinCardinality(2496 :p2))
)"#;
    let tin_safe = ofn_to_symbolic_frontend(safe)
        .expect("parse safe")
        .source_bridge_input()
        .expect("bridge input safe");
    assert!(
        datatype_bridge_route_exact(&tin_safe, true),
        "5000 <= 5000 remaining free values in [0,5000] \\ {{0}} should pass exact route"
    );
}
