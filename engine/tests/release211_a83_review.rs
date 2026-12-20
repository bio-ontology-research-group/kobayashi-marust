//! Adversarial review regression and mutant-killing tests for release 2.1.1
//! fixes F13 (`c06a8f918`), F14 (`7910b1352`), and F15 (`ee3356cf7`).
//!
//! Each test targets a specific soundness boundary, finite-capacity corner,
//! polarity/functionality interaction, nominal quarantine trap, or guard
//! identified during mutation testing.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::ofn_to_symbolic_frontend;
use kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn classify_with_env(
    source: &str,
    route: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a83-{}-{stamp}-{seq}.ofn",
        std::process::id()
    ));
    std::fs::write(&input, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.env("KM_THREADS", "1");
    if !extra_args.contains(&"--realize") {
        command.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for (key, value) in extra_env {
        command.env(key, value);
    }
    command
        .args(["classify", "--route", route])
        .args(extra_args)
        .arg(&input);
    let result = command.output().unwrap();
    let _ = std::fs::remove_file(input);
    result
}

fn classify_auto(source: &str, extra_args: &[&str]) -> Output {
    classify_with_env(source, "auto", extra_args, &[])
}

fn classify_symbolic(source: &str, extra_args: &[&str]) -> Output {
    classify_with_env(source, "auto", extra_args, &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")])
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

fn ind_types(v: &serde_json::Value, ind: &str) -> BTreeSet<String> {
    v["types"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|pair| {
            let arr = pair.as_array()?;
            (arr.first()?.as_str()? == ind).then(|| arr.get(1)?.as_str().map(str::to_string))?
        })
        .collect()
}

/// F13 guard (`M_F13_02`): `SymbolicFrontendResult::source_bridge_input` must
/// directly reject uncarried data-property assertions with the dedicated guard
/// rather than relying solely on downstream checks.
#[test]
fn f13_symbolic_source_rejects_uncarried_data_assertions_directly() {
    let source = r#"Prefix(:=<http://example.org/a83_f13_02#>)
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
    let sym = ofn_to_symbolic_frontend(source).expect("symbolic frontend parse");
    assert_eq!(sym.evidence().uncarried_data_assertions, 2);
    assert!(sym.evidence().dropped_source_axioms.is_empty());
    let err = match sym.source_bridge_input() {
        Ok(_) => panic!("source_bridge_input must reject uncarried data assertions"),
        Err(err) => err,
    };
    assert!(
        err.contains("uncarried data-property assertion"),
        "expected dedicated uncarried data-assertion guard, got: {err}"
    );
}

/// F13 soundness: `NegativeObjectPropertyAssertion(owl:topObjectProperty :a :b)`
/// is inconsistent in OWL 2 DL; beside a high `DataMinCardinality(200)` the
/// symbolic-source path must refuse (`rc == 3`) rather than silently dropping
/// the contradiction and answering `consistent: true`.
#[test]
fn f13_symbolic_source_never_drops_builtin_role_abox_contradiction() {
    let source = r#"Prefix(:=<http://example.org/a83_f13_03#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A))
    Declaration(DataProperty(:big))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    SubClassOf(:A DataMinCardinality(200 :big xsd:string))
    NegativeObjectPropertyAssertion(owl:topObjectProperty :a :b)
)"#;
    let sym = classify_with_env(
        source,
        "auto",
        &[],
        &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")],
    );
    if sym.status.success() {
        let v = parse_json(&sym);
        assert_eq!(
            v["consistent"], false,
            "NegativeObjectPropertyAssertion(owl:topObjectProperty, a, b) is inconsistent: {v}"
        );
    } else {
        assert_eq!(sym.status.code(), Some(3));
    }
}

/// F13 guard (`M_F13_06`): an unqualified `DataMaxCardinality(20000 :p1)` on
/// the left of `SubClassOf` (negative polarity, requiring `20,001` distinct
/// values) exceeds the 9,901-value intersection cell `[100, 10000]` of two
/// infinite `xsd:integer` ranges placed on `SubDataPropertyOf(:p1 :p2)` (one
/// atomic range per role, neither individually exhaustible in the frontend),
/// so `walk_group_bounds` on `SourceConcept::AtMost` is solely responsible for
/// rejecting `datatype_bridge_route_exact`.
#[test]
fn f13_unqualified_left_atmost_over_cell_capacity_rejected_by_gate() {
    let over = r#"Prefix(:=<http://example.org/a83_f13_06#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    SubDataPropertyOf(:p1 :p2)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "100"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "10000"^^xsd:integer))
    SubClassOf(DataMaxCardinality(20000 :p1) :B)
)"#;
    // Since F7 (2b3d6763d) the exhaustible range may already be refused when
    // the bridge input is built; either refusal point is a correct rejection.
    let over_admitted = ofn_to_symbolic_frontend(over)
        .expect("parse over")
        .source_bridge_input()
        .map(|tin_over| datatype_bridge_route_exact(&tin_over, true))
        .unwrap_or(false);
    assert!(
        !over_admitted,
        "left-side DataMaxCardinality(20000) needs 20001 distinct values > 9901 cell capacity"
    );

    let safe = r#"Prefix(:=<http://example.org/a83_f13_06#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:B))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    SubDataPropertyOf(:p1 :p2)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "100"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "10000"^^xsd:integer))
    SubClassOf(DataMaxCardinality(5000 :p1) :B)
)"#;
    let tin_safe = ofn_to_symbolic_frontend(safe)
        .expect("parse safe")
        .source_bridge_input()
        .expect("bridge input safe");
    assert!(
        datatype_bridge_route_exact(&tin_safe, true),
        "left-side DataMaxCardinality(5000) needs 5001 <= 9901 cell capacity and should pass"
    );
}

/// F13 guard (`M_F13_09`): when `group_required > 2`, a `cover_only` literal
/// emitted only by an integral finite-difference cover
/// (`nonNegativeInteger -> positiveInteger ∨ "0"^^xsd:integer`, excluded from
/// `literals` and `group_finite_vals` but present in `all_concrete_literals`)
/// must still be subtracted from the remaining free-value capacity of an
/// overlapping cell `[0, 5000]` on `SubDataPropertyOf(:p1 :p2)` (5,001 values
/// total, > `MAX_COUNTED_COVER = 4096` so not value-enumerated; 5,000 values
/// avoiding `0`).
#[test]
fn f13_cover_only_literals_count_against_group_capacity_above_two() {
    let over = r#"Prefix(:=<http://example.org/a83_f13_09#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:q))
    Declaration(DataProperty(:r))
    SubDataPropertyOf(:p1 :p2)
    SubDataPropertyOf(:r :q)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
    DataPropertyRange(:q xsd:nonNegativeInteger)
    DataPropertyRange(:r xsd:positiveInteger)
    SubClassOf(:A DataMinCardinality(5001 :p1))
)"#;
    // Since F7 (2b3d6763d) the exhaustible range may already be refused when
    // the bridge input is built; either refusal point is a correct rejection.
    let over_admitted = ofn_to_symbolic_frontend(over)
        .expect("parse over")
        .source_bridge_input()
        .map(|tin_over| datatype_bridge_route_exact(&tin_over, true))
        .unwrap_or(false);
    assert!(
        !over_admitted,
        "cell [0,5000] minus cover_only literal 0 has 5000 free values < 5001 and must reject"
    );

    let safe = r#"Prefix(:=<http://example.org/a83_f13_09#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:A))
    Declaration(DataProperty(:p1))
    Declaration(DataProperty(:p2))
    Declaration(DataProperty(:q))
    Declaration(DataProperty(:r))
    SubDataPropertyOf(:p1 :p2)
    SubDataPropertyOf(:r :q)
    DataPropertyRange(:p1 DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer))
    DataPropertyRange(:p2 DatatypeRestriction(xsd:integer xsd:maxInclusive "5000"^^xsd:integer))
    DataPropertyRange(:q xsd:nonNegativeInteger)
    DataPropertyRange(:r xsd:positiveInteger)
    SubClassOf(:A DataMinCardinality(4999 :p1))
)"#;
    let tin_safe = ofn_to_symbolic_frontend(safe)
        .expect("parse safe")
        .source_bridge_input()
        .expect("bridge input safe");
    assert!(
        datatype_bridge_route_exact(&tin_safe, true),
        "4999 <= 5000 remaining free values in [0,5000] \\ {{0}} should pass exact route (5000 is refused earlier by F7)"
    );
}

/// F13 soundness: `owl:bottomDataProperty` has empty extension, so any positive
/// `DataMinCardinality(n owl:bottomDataProperty)` (including high `n >= 128`)
/// must entail unsatisfiability.
#[test]
fn f13_bottom_data_property_high_cardinality_is_unsat() {
    let source = r#"Prefix(:=<http://example.org/a83_f13_bot#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:A))
    Declaration(Class(:B))
    SubClassOf(:A DataMinCardinality(200 owl:bottomDataProperty))
    SubClassOf(:B DataMaxCardinality(200 owl:bottomDataProperty))
)"#;
    for route in ["auto", "ht_bridge"] {
        let out = classify_with_env(source, route, &[], &[]);
        assert!(
            out.status.success(),
            "bottomDataProperty route={route} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        let unsat = unsat_set(&v);
        assert!(unsat.contains(":A"), "route={route}: :A must be unsat: {v}");
        assert!(!unsat.contains(":B"), "route={route}: :B must be sat: {v}");
    }
}

/// F13 soundness: finite-capacity pigeonhole traps across `xsd:byte`,
/// `xsd:int`, `DataUnionOf(xsd:boolean xsd:short)`, and disjoint `DataOneOf` +
/// `xsd:short` must never report an unsatisfiable class as satisfiable.
#[test]
fn f13_finite_byte_int_union_and_disjoint_oneof_over_capacity_never_unsound() {
    let cases = [
        (
            "byte_257",
            r#"Prefix(:=<http://example.org/a83_cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:byte)
    SubClassOf(:Over DataMinCardinality(257 :p xsd:byte))
)"#,
        ),
        (
            "byte_256_minus_zero",
            r#"Prefix(:=<http://example.org/a83_cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:byte)
    SubClassOf(:Over ObjectIntersectionOf(
        DataMinCardinality(256 :p xsd:byte)
        DataAllValuesFrom(:p DataComplementOf(DataOneOf("0"^^xsd:byte)))))
)"#,
        ),
        (
            "int_over_2pow32",
            r#"Prefix(:=<http://example.org/a83_cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p xsd:int)
    SubClassOf(:Over DataMinCardinality(4294967297 :p xsd:int))
)"#,
        ),
        (
            "union_bool_short_65539",
            r#"Prefix(:=<http://example.org/a83_cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    DataPropertyRange(:p DataUnionOf(xsd:boolean xsd:short))
    SubClassOf(:Over DataMinCardinality(65539 :p DataUnionOf(xsd:boolean xsd:short)))
)"#,
        ),
        (
            "disjoint_oneof_and_short_over",
            r#"Prefix(:=<http://example.org/a83_cap#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Over))
    Declaration(DataProperty(:p))
    Declaration(DataProperty(:q))
    DisjointDataProperties(:p :q)
    DataPropertyRange(:p xsd:short)
    DataPropertyRange(:q DataOneOf("0"^^xsd:short "1"^^xsd:short))
    SubClassOf(:Over ObjectIntersectionOf(
        DataMinCardinality(65535 :p xsd:short)
        DataMinCardinality(2 :q)))
)"#,
        ),
    ];
    for (name, source) in cases {
        let out = classify_symbolic(source, &[]);
        if out.status.success() {
            let v = parse_json(&out);
            assert!(
                unsat_set(&v).contains(":Over"),
                "{name}: returned rc=0 without marking :Over unsatisfiable: {v}"
            );
        } else {
            assert_eq!(
                out.status.code(),
                Some(3),
                "{name}: expected rc=3 refusal, got {:?}: {}",
                out.status.code(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

/// F13 soundness: `BCGO`-like `DataExactCardinality(10 ... xsd:int)` clashes
/// with `DataMaxCardinality(9 ...)` and preserves satisfiable siblings, while
/// `HasKey` + high `DataMinCardinality` never silently drops key contradictions.
#[test]
fn f13_bcgo_exact_cardinality_and_haskey_never_drop_contradictions() {
    let bcgo_shape = r#"Prefix(:=<http://example.org/a83_bcgo#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Video))
    Declaration(Class(:TenFrame))
    Declaration(Class(:NineMax))
    Declaration(Class(:Clash))
    Declaration(DataProperty(:hasNumberOfFrames))
    DataPropertyRange(:hasNumberOfFrames xsd:int)
    SubClassOf(:TenFrame :Video)
    SubClassOf(:TenFrame DataExactCardinality(10 :hasNumberOfFrames xsd:int))
    SubClassOf(:NineMax DataMaxCardinality(9 :hasNumberOfFrames xsd:int))
    EquivalentClasses(:Clash ObjectIntersectionOf(:TenFrame :NineMax))
)"#;
    let out = classify_auto(bcgo_shape, &[]);
    assert!(
        out.status.success(),
        "BCGO-shape failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert_eq!(unsat_set(&v), BTreeSet::from([":Clash".to_string()]));
    assert!(sub_set(&v).contains(&(":TenFrame".into(), ":Video".into())));

    let haskey_trap = r#"Prefix(:=<http://example.org/a83_key#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:Person))
    Declaration(Class(:Big))
    Declaration(DataProperty(:ssn))
    Declaration(DataProperty(:big))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    HasKey(:Person () (:ssn))
    ClassAssertion(:Person :a)
    ClassAssertion(:Person :b)
    DataPropertyAssertion(:ssn :a "123"^^xsd:string)
    DataPropertyAssertion(:ssn :b "123"^^xsd:string)
    DifferentIndividuals(:a :b)
    SubClassOf(:Big DataMinCardinality(200 :big xsd:string))
)"#;
    let out_key = classify_symbolic(haskey_trap, &[]);
    if out_key.status.success() {
        let v = parse_json(&out_key);
        assert_eq!(v["consistent"], false, "HasKey contradiction missed: {v}");
    } else {
        assert_eq!(out_key.status.code(), Some(3));
    }
}

/// F14 guard (`M_F14_05`): `FunctionalObjectProperty(:r)` makes `:r`
/// functional, NOT `ObjectInverseOf(:r)`. Folding
/// `Forall(r-, D) ⊓ Exact(1, r-)` must KEEP `AtMost(1, r-)` so `:TwoInv`
/// (`>= 2 r-.D`) is NOT subsumed by `:ExactInv`.
#[test]
fn f14_functional_object_property_does_not_make_inverse_functional() {
    let source = r#"Prefix(:=<http://example.org/a83_f14_05#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:D))
    Declaration(Class(:ExactInv))
    Declaration(Class(:OneInv))
    Declaration(Class(:TwoInv))
    Declaration(ObjectProperty(:r))
    FunctionalObjectProperty(:r)
    EquivalentClasses(:ExactInv ObjectIntersectionOf(
        ObjectAllValuesFrom(ObjectInverseOf(:r) :D)
        ObjectExactCardinality(1 ObjectInverseOf(:r))))
    SubClassOf(:OneInv ObjectIntersectionOf(
        ObjectSomeValuesFrom(ObjectInverseOf(:r) :D)
        ObjectMaxCardinality(1 ObjectInverseOf(:r))))
    SubClassOf(:TwoInv ObjectMinCardinality(2 ObjectInverseOf(:r) :D))
)"#;
    for route in ["auto", "ht_bridge"] {
        let out = classify_with_env(source, route, &[], &[]);
        assert!(
            out.status.success(),
            "M_F14_05 test route={route} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).is_empty(), "route={route}: all classes sat: {v}");
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":OneInv".into(), ":ExactInv".into())),
            "route={route}: OneInv <= ExactInv must hold: {subs:?}"
        );
        assert!(
            !subs.contains(&(":TwoInv".into(), ":ExactInv".into())),
            "route={route}: Functional(:r) does NOT make r^- functional; TwoInv must NOT be <= ExactInv: {subs:?}"
        );
    }
}

/// F14 soundness traps: functional data property with disjoint `Forall`s +
/// `Exact(1)`, negated `Forall ⊓ Exact(1)`, and `ObjectHasSelf` interacting
/// with `FunctionalObjectProperty` + `Forall ⊓ Exact(1)`.
#[test]
fn f14_functional_data_disjoint_foralls_negation_and_self_traps() {
    let source = r#"Prefix(:=<http://example.org/a83_f14_traps#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
    Declaration(Class(:D))
    Declaration(Class(:BadData))
    Declaration(Class(:NegExact))
    Declaration(Class(:ZeroR))
    Declaration(Class(:BadSucc))
    Declaration(Class(:GoodSucc))
    Declaration(Class(:ExactD))
    Declaration(Class(:SelfD))
    Declaration(Class(:SelfNotD))
    Declaration(Class(:SelfClash))
    Declaration(ObjectProperty(:r))
    Declaration(DataProperty(:dp))
    FunctionalObjectProperty(:r)
    FunctionalDataProperty(:dp)
    SubClassOf(:BadData ObjectIntersectionOf(
        DataAllValuesFrom(:dp xsd:integer)
        DataAllValuesFrom(:dp xsd:string)
        DataExactCardinality(1 :dp)))
    EquivalentClasses(:ExactD ObjectIntersectionOf(
        ObjectAllValuesFrom(:r :D)
        ObjectExactCardinality(1 :r)))
    EquivalentClasses(:NegExact ObjectComplementOf(ObjectIntersectionOf(
        ObjectAllValuesFrom(:r :D)
        ObjectExactCardinality(1 :r))))
    SubClassOf(:ZeroR ObjectMaxCardinality(0 :r))
    SubClassOf(:BadSucc ObjectSomeValuesFrom(:r ObjectComplementOf(:D)))
    SubClassOf(:GoodSucc ObjectSomeValuesFrom(:r :D))
    SubClassOf(:SelfD ObjectIntersectionOf(:D ObjectHasSelf(:r)))
    SubClassOf(:SelfNotD ObjectIntersectionOf(ObjectComplementOf(:D) ObjectHasSelf(:r)))
    EquivalentClasses(:SelfClash ObjectIntersectionOf(:SelfNotD :ExactD))
)"#;
    for route in ["auto", "ht_bridge"] {
        let out = classify_with_env(source, route, &[], &[]);
        assert!(
            out.status.success(),
            "F14 traps route={route} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert_eq!(
            unsat_set(&v),
            BTreeSet::from([":BadData".to_string(), ":SelfClash".to_string()]),
            "route={route}: wrong unsat set: {v}"
        );
        let subs = sub_set(&v);
        assert!(subs.contains(&(":ZeroR".into(), ":NegExact".into())));
        assert!(subs.contains(&(":BadSucc".into(), ":NegExact".into())));
        assert!(!subs.contains(&(":GoodSucc".into(), ":NegExact".into())));
        assert!(subs.contains(&(":GoodSucc".into(), ":ExactD".into())));
        assert!(subs.contains(&(":SelfD".into(), ":ExactD".into())));
        assert!(!subs.contains(&(":SelfNotD".into(), ":ExactD".into())));
    }
}

/// F14 soundness: functionality inherited from a super-role vs non-inherited
/// functionality of a sub-role, plus nested `InverseFunctionalObjectProperty`.
#[test]
fn f14_role_hierarchy_functionality_and_nested_inverse_functional() {
    let source = r#"Prefix(:=<http://example.org/a83_f14_hier#>)
Ontology(
    Declaration(Class(:D))
    Declaration(Class(:E))
    Declaration(Class(:ExactSub))
    Declaration(Class(:ExSub))
    Declaration(Class(:ExactSup))
    Declaration(Class(:TwoSup))
    Declaration(Class(:InvDef))
    Declaration(Class(:NestedInv))
    Declaration(ObjectProperty(:subOfFunc))
    Declaration(ObjectProperty(:funcSup))
    Declaration(ObjectProperty(:funcSub))
    Declaration(ObjectProperty(:nonFuncSup))
    Declaration(ObjectProperty(:invf))
    SubObjectPropertyOf(:subOfFunc :funcSup)
    FunctionalObjectProperty(:funcSup)
    SubObjectPropertyOf(:funcSub :nonFuncSup)
    FunctionalObjectProperty(:funcSub)
    InverseFunctionalObjectProperty(:invf)
    EquivalentClasses(:ExactSub ObjectIntersectionOf(
        ObjectAllValuesFrom(:subOfFunc :D)
        ObjectExactCardinality(1 :subOfFunc)))
    SubClassOf(:ExSub ObjectSomeValuesFrom(:subOfFunc :D))
    EquivalentClasses(:ExactSup ObjectIntersectionOf(
        ObjectAllValuesFrom(:nonFuncSup :D)
        ObjectExactCardinality(1 :nonFuncSup)))
    SubClassOf(:TwoSup ObjectMinCardinality(2 :nonFuncSup :D))
    EquivalentClasses(:InvDef ObjectIntersectionOf(
        ObjectAllValuesFrom(ObjectInverseOf(:invf) :D)
        ObjectExactCardinality(1 ObjectInverseOf(:invf))))
    SubClassOf(:NestedInv ObjectSomeValuesFrom(
        ObjectInverseOf(:invf)
        ObjectIntersectionOf(:D ObjectAllValuesFrom(:invf :E))))
)"#;
    let out = classify_auto(source, &[]);
    assert!(
        out.status.success(),
        "F14 hierarchy test failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());
    let subs = sub_set(&v);
    assert!(
        subs.contains(&(":ExSub".into(), ":ExactSub".into())),
        "subrole of functional super-role is functional: {subs:?}"
    );
    assert!(
        !subs.contains(&(":TwoSup".into(), ":ExactSup".into())),
        "super-role of functional sub-role is NOT functional: {subs:?}"
    );
    assert!(
        subs.contains(&(":NestedInv".into(), ":InvDef".into())),
        "InverseFunctional(invf) implies ObjectInverseOf(invf) is functional: {subs:?}"
    );
}

/// F15 guard (`M_F15_05`): a 9-disjunct unguarded TOP disjunction exceeds
/// `or-lookahead`'s `MAX_DISJUNCTS = 8` cap, with locally-clashing
/// `ObjectIntersectionOf(:U1 :U2)` (built before `ObjectSomeValuesFrom` so it
/// is always `operands[0]`, and not a named seed so `satisfied_below == false`
/// leaving `unresolved == 0`) ahead of 8 satisfiable `ObjectSomeValuesFrom`
/// disjuncts. Thus the `first` pass clashes every subject (`settled == 0`,
/// `bounded == 0`, `unresolved == 0`, `blamed >= 1`), and
/// `continue_first_clash` must advance to the `mixed` recovery pass.
#[test]
fn f15_first_pass_top_clash_recovers_via_mixed_or_choice_pass() {
    let source = r#"Prefix(:=<http://example.org/a83_f15_05#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:U1))
    Declaration(Class(:U2))
    Declaration(Class(:Good))
    Declaration(Class(:A))
    Declaration(Class(:B))
    Declaration(Class(:G1))
    Declaration(Class(:G2))
    Declaration(Class(:G3))
    Declaration(Class(:G4))
    Declaration(Class(:G5))
    Declaration(Class(:G6))
    Declaration(Class(:G7))
    Declaration(Class(:G8))
    Declaration(ObjectProperty(:ok_r))
    Declaration(ObjectProperty(:r))
    DisjointClasses(:U1 :U2)
    SubClassOf(owl:Thing ObjectUnionOf(
        ObjectIntersectionOf(:U1 :U2)
        ObjectSomeValuesFrom(:ok_r :G1)
        ObjectSomeValuesFrom(:ok_r :G2)
        ObjectSomeValuesFrom(:ok_r :G3)
        ObjectSomeValuesFrom(:ok_r :G4)
        ObjectSomeValuesFrom(:ok_r :G5)
        ObjectSomeValuesFrom(:ok_r :G6)
        ObjectSomeValuesFrom(:ok_r :G7)
        ObjectSomeValuesFrom(:ok_r :G8)))
    SubClassOf(:A ObjectSomeValuesFrom(:r :Good))
    SubClassOf(ObjectSomeValuesFrom(:r :Good) :B)
)"#;
    let out = classify_with_env(
        source,
        "ht_bridge",
        &[],
        &[
            ("KM_BRIDGE_PROGRESS", "1"),
            ("KM_BRIDGE_OR_CHOICE_ALWAYS", "1"),
        ],
    );
    assert!(
        out.status.success(),
        "M_F15_05 test failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty(), "all named classes sat: {v}");
    let subs = sub_set(&v);
    assert!(subs.contains(&(":A".into(), ":B".into())));
    assert!(!subs.contains(&(":Good".into(), ":B".into())));

    let stderr = String::from_utf8_lossy(&out.stderr);
    let pass_lines: Vec<&str> = stderr
        .lines()
        .filter(|line| line.contains("BRIDGE-OR-CHOICE pass "))
        .collect();
    assert!(
        pass_lines.len() >= 2,
        "continue_first_clash must run at least the mixed recovery pass after first-pass TOP clash; stderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("BRIDGE-OR-CHOICE blamed disjunctions: 0"),
        "first pass must blame at least one clashing TOP disjunction; stderr:\n{stderr}"
    );
    assert!(
        !pass_lines[1].contains("bounded 0 of "),
        "mixed recovery pass must produce non-zero bounds; got: {:?}",
        pass_lines
    );
}

/// F15 soundness: unguarded TOP disjunctions with `owl:topObjectProperty` +
/// ABox and with a functional-clash TOP disjunct forcing every individual to
/// merge into a nominal `:a` must preserve exact classification and realization
/// under both default and forced disjunct-choice settings.
#[test]
fn f15_top_object_property_and_functional_clash_forcing_nominal() {
    let source = r#"Prefix(:=<http://example.org/a83_f15_func#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:Pure))
    Declaration(Class(:Bad))
    Declaration(Class(:Tag))
    Declaration(Class(:HasTag))
    Declaration(Class(:P1))
    Declaration(Class(:P2))
    Declaration(ObjectProperty(:f))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    FunctionalObjectProperty(:f)
    DisjointClasses(:P1 :P2)
    ObjectPropertyAssertion(:f :a :b)
    ClassAssertion(:Tag :b)
    SubClassOf(:Bad ObjectIntersectionOf(
        ObjectSomeValuesFrom(:f :P1)
        ObjectSomeValuesFrom(:f :P2)))
    SubClassOf(owl:Thing ObjectUnionOf(:Bad ObjectOneOf(:a)))
    EquivalentClasses(:HasTag ObjectSomeValuesFrom(:f :Tag))
)"#;
    for env in [&[][..], &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")][..]] {
        let out = classify_with_env(source, "auto", &["--realize"], env);
        assert!(
            out.status.success(),
            "F15 functional-clash TOP disjunction failed (env={env:?}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert_eq!(unsat_set(&v), BTreeSet::from([":Bad".to_string()]));
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":Pure".into(), ":HasTag".into())),
            "env={env:?}: Bad <= bot forces Thing <= {{a}} and f(a,b), Tag(b) => Pure <= HasTag: {subs:?}"
        );
        assert!(
            ind_types(&v, ":a").contains(":HasTag"),
            "env={env:?}: :a must realize :HasTag: {v}"
        );
    }

    let top_prop = r#"Prefix(:=<http://example.org/a83_f15_top#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:A))
    Declaration(Class(:B))
    Declaration(Class(:C1))
    Declaration(Class(:C2))
    Declaration(Class(:HasInd))
    Declaration(NamedIndividual(:ind))
    ClassAssertion(:A :ind)
    SubClassOf(owl:Thing ObjectUnionOf(:C1 :C2))
    EquivalentClasses(:HasInd ObjectSomeValuesFrom(owl:topObjectProperty :A))
)"#;
    for env in [&[][..], &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")][..]] {
        let out = classify_with_env(top_prop, "auto", &[], env);
        assert!(
            out.status.success(),
            "F15 topObjectProperty failed (env={env:?}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":B".into(), ":HasInd".into())),
            "env={env:?}: non-empty ABox A(ind) makes every individual reach A via topObjectProperty: {subs:?}"
        );
    }
}

/// F15 soundness: inverse-functional ABox merge and 2-hop nominal reachability
/// under an unguarded TOP disjunction must quarantine nominal-connected classes
/// without leaking ABox facts to anonymous classes.
#[test]
fn f15_invfunc_abox_merge_and_two_hop_nominal_reachability() {
    let source = r#"Prefix(:=<http://example.org/a83_f15_2hop#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
    Declaration(Class(:FromB))
    Declaration(Class(:Leaf))
    Declaration(Class(:Hop1))
    Declaration(Class(:Hop2))
    Declaration(Class(:MergedSub))
    Declaration(Class(:Reached))
    Declaration(Class(:Pure))
    Declaration(Class(:Alt1))
    Declaration(Class(:Alt2))
    Declaration(ObjectProperty(:invf))
    Declaration(ObjectProperty(:p))
    Declaration(ObjectProperty(:q))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    Declaration(NamedIndividual(:t))
    InverseFunctionalObjectProperty(:invf)
    ObjectPropertyAssertion(:invf :a :t)
    ObjectPropertyAssertion(:invf :b :t)
    ClassAssertion(:FromB :b)
    ClassAssertion(:Leaf :a)
    SubClassOf(owl:Thing ObjectUnionOf(:Alt1 :Alt2))
    SubClassOf(:Hop1 ObjectSomeValuesFrom(:p ObjectOneOf(:a)))
    SubClassOf(ObjectSomeValuesFrom(:p :FromB) :MergedSub)
    SubClassOf(:Hop2 ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q ObjectOneOf(:a))))
    SubClassOf(ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :Leaf)) :Reached)
)"#;
    for env in [&[][..], &[("KM_BRIDGE_OR_CHOICE_ALWAYS", "1")][..]] {
        let out = classify_with_env(source, "auto", &["--realize"], env);
        assert!(
            out.status.success(),
            "F15 2-hop + invfunc merge failed (env={env:?}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).is_empty());
        let subs = sub_set(&v);
        assert!(
            subs.contains(&(":Hop1".into(), ":MergedSub".into())),
            "env={env:?}: invf(a,t) & invf(b,t) merges a=b so Hop1 <= exists p.FromB <= MergedSub: {subs:?}"
        );
        assert!(
            subs.contains(&(":Hop2".into(), ":Reached".into())),
            "env={env:?}: 2-hop reachability to a:Leaf must entail Hop2 <= Reached: {subs:?}"
        );
        assert!(
            !subs.contains(&(":Pure".into(), ":MergedSub".into()))
                && !subs.contains(&(":Pure".into(), ":Reached".into())),
            "env={env:?}: anonymous Pure must NOT inherit nominal/ABox consequences: {subs:?}"
        );
        assert!(
            ind_types(&v, ":a").contains(":FromB"),
            "env={env:?}: inverse-functional merge must give :a type :FromB: {v}"
        );
    }
}
