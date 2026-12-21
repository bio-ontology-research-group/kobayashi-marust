//! Regression and boundary tests for clean refusal on huge cardinalities (a89).
//!
//! Guards both:
//! 1. The clausal frontend quadratic expansion in `frontend/normalise.rs`
//!    (`MAX_CLAUSAL_CARDINALITY = 512`, `MAX_CLAUSAL_CARDINALITY_PAIRS = 1_048_576`,
//!    `MAX_COLORED_CLAUSAL_CARDINALITY = 4096`, plus `u32::MAX` / `i64::MAX` bounds).
//! 2. The `konclude_ht` completion distinct-successor materialization in
//!    `konclude_ht/completion/u08.rs`.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::normalise::{
    check_cardinality_limits, MAX_CLAUSAL_CARDINALITY, MAX_COLORED_CLAUSAL_CARDINALITY,
};
use kobayashi_marust::frontend::syntax::{Axiom, Concept, Ontology, Role};
use kobayashi_marust::konclude_ht::completion::u08::MAX_COMPLETION_DISTINCT_SUCCESSORS;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn run_km(source: &str, args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let input = std::env::temp_dir().join(format!(
        "km-rel211-a89-{}-{stamp}-{seq}.ofn",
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
    for (key, value) in extra_env {
        command.env(key, value);
    }
    command.args(args).arg(&input);
    let output = command.output().unwrap();
    let _ = std::fs::remove_file(input);
    output
}

fn classify(source: &str, route: &str, extra_args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let mut args = vec!["classify", "--route", route];
    args.extend_from_slice(extra_args);
    run_km(source, &args, extra_env)
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): rc={:?} stdout={} stderr={}",
            output.status.code(),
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

fn assert_clean_refusal(output: &Output, label: &str, expected_card: &str, expected_limit: &str) {
    assert_eq!(
        output.status.code(),
        Some(3),
        "{label}: expected exit code 3, got {:?}; stdout={} stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(expected_card),
        "{label}: refusal stderr must name cardinality {expected_card}, got: {stderr}"
    );
    assert!(
        stderr.contains(expected_limit),
        "{label}: refusal stderr must name limit {expected_limit}, got: {stderr}"
    );
}

/// Primary witness `a83_M_F13_06_over`: `DataMaxCardinality(20000 :p1)` on the
/// left of `SubClassOf` over `[100, 10000]` (9,901 values) declines in the
/// symbolic-source bridge and previously expanded 200M pairwise inequality
/// clauses in `normalise.rs`, aborting with SIGABRT (`rc=-6`).
#[test]
fn witness_a83_m_f13_06_over_refuses_cleanly_across_modes_and_routes() {
    let source = r#"Prefix(:=<http://example.org/a83_f13_06#>)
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
    let limit_s = MAX_CLAUSAL_CARDINALITY.to_string();
    for (label, route, extra_args) in [
        ("auto_strict", "auto", &[][..]),
        (
            "auto_lenient",
            "auto",
            &["--lenient", "--unknown-datatypes=free"][..],
        ),
        ("cb_plain1", "cb_plain1", &[][..]),
        ("ht_bridge", "ht_bridge", &[][..]),
        ("manual", "manual", &[][..]),
    ] {
        let out = classify(source, route, extra_args, &[]);
        assert_clean_refusal(&out, label, "20000", &limit_s);
    }
    let ofn_out = run_km(source, &["ofn"], &[]);
    assert_clean_refusal(&ofn_out, "standalone_ofn", "20000", &limit_s);
}

/// Exact boundary around `MAX_CLAUSAL_CARDINALITY` (512) for all six OWL 2
/// cardinality constructors (object and data; min, max, exact; qualified and
/// unqualified) when the clausal frontend runs (`KM_NO_SYMBOLIC_SOURCE_BRIDGE=1`).
/// `limit - 1` (511) is still answered exactly as before; exceeding the limit
/// refuses cleanly with exit code 3 naming both cardinality and limit.
#[test]
fn clausal_limit_neighbours_all_six_constructs_qualified_and_unqualified() {
    let lim = MAX_CLAUSAL_CARDINALITY;
    let lim_s = lim.to_string();
    let no_sym = &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..];

    let wrap = |axioms: &str| {
        format!(
            "Prefix(:=<http://example.org/lim#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(\n\
               Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:Clash))\n\
               Declaration(ObjectProperty(:r))\n\
               Declaration(DataProperty(:p)) Declaration(DataProperty(:q))\n\
               DataPropertyRange(:p xsd:short)\n\
               SubDataPropertyOf(:p :q)\n\
               {axioms}\n)\n"
        )
    };

    // 1. ObjectMinCardinality: lim - 1 and lim answered; lim + 1 refused.
    for (qual_tag, filler) in [("qual", " :B"), ("unqual", "")] {
        let ok_below = classify(
            &wrap(&format!(
                "SubClassOf(:A ObjectMinCardinality({} :r{filler}))\n\
                 SubClassOf(:Clash ObjectIntersectionOf(ObjectMinCardinality({} :r{filler}) ObjectMaxCardinality({} :r{filler})))",
                lim - 1,
                lim - 1,
                lim - 2
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(
            ok_below.status.success(),
            "ObjectMin({qual_tag}, lim-1) failed: {}",
            String::from_utf8_lossy(&ok_below.stderr)
        );
        let v = parse_json(&ok_below);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).contains("http://example.org/lim#Clash") || unsat_set(&v).contains(":Clash"));
        assert!(!unsat_set(&v).contains("http://example.org/lim#A") && !unsat_set(&v).contains(":A"));

        let ok_at = classify(
            &wrap(&format!("SubClassOf(:A ObjectMinCardinality({lim} :r{filler}))")),
            "auto",
            &[],
            no_sym,
        );
        assert!(
            ok_at.status.success(),
            "ObjectMin({qual_tag}, lim) failed: {}",
            String::from_utf8_lossy(&ok_at.stderr)
        );

        let over = classify(
            &wrap(&format!(
                "SubClassOf(:A ObjectMinCardinality({} :r{filler}))",
                lim + 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over, &format!("ObjectMin({qual_tag}, lim+1)"), &(lim + 1).to_string(), &lim_s);
    }

    // 2. ObjectMaxCardinality (positive & negative): lim - 1 answered (requires lim witnesses);
    //    lim refused (requires lim + 1 witnesses > lim).
    for (qual_tag, filler) in [("qual", " :B"), ("unqual", "")] {
        let ok_pos = classify(
            &wrap(&format!(
                "SubClassOf(:A ObjectMaxCardinality({} :r{filler}))",
                lim - 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(ok_pos.status.success(), "ObjectMax pos({qual_tag}, lim-1)");

        let ok_neg = classify(
            &wrap(&format!(
                "SubClassOf(ObjectMaxCardinality({} :r{filler}) :A)",
                lim - 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(ok_neg.status.success(), "ObjectMax neg({qual_tag}, lim-1)");

        let over_pos = classify(
            &wrap(&format!("SubClassOf(:A ObjectMaxCardinality({lim} :r{filler}))")),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over_pos, &format!("ObjectMax pos({qual_tag}, lim)"), &lim_s, &lim_s);

        let over_neg = classify(
            &wrap(&format!("SubClassOf(ObjectMaxCardinality({lim} :r{filler}) :A)")),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over_neg, &format!("ObjectMax neg({qual_tag}, lim)"), &lim_s, &lim_s);
    }

    // 3. ObjectExactCardinality: lim - 1 answered; lim refused.
    for (qual_tag, filler) in [("qual", " :B"), ("unqual", "")] {
        let ok = classify(
            &wrap(&format!(
                "SubClassOf(:A ObjectExactCardinality({} :r{filler}))",
                lim - 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(ok.status.success(), "ObjectExact({qual_tag}, lim-1)");

        let over = classify(
            &wrap(&format!("SubClassOf(:A ObjectExactCardinality({lim} :r{filler}))")),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over, &format!("ObjectExact({qual_tag}, lim)"), &lim_s, &lim_s);
    }

    // 4. DataMinCardinality, DataMaxCardinality, DataExactCardinality (qualified & unqualified).
    //    `SubClassOf(:C DataHasValue(:p "1"^^xsd:short))` keeps `:p` genuinely non-idle
    //    (even for positive `DataMaxCardinality`), and `KM_NO_SYMBOLIC_SOURCE_BRIDGE=1`
    //    exercises the clausal frontend directly.
    let wrap_data = |axioms: &str| {
        format!(
            "Prefix(:=<http://example.org/lim#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(\n\
               Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:Clash))\n\
               Declaration(DataProperty(:p)) Declaration(DataProperty(:q))\n\
               DataPropertyRange(:p xsd:short)\n\
               SubDataPropertyOf(:p :q)\n\
               SubClassOf(:C DataHasValue(:p \"1\"^^xsd:short))\n\
               {axioms}\n)\n"
        )
    };
    for (qual_tag, filler) in [("qual", " xsd:short"), ("unqual", "")] {
        let ok_min = classify(
            &wrap_data(&format!(
                "SubClassOf(:A DataMinCardinality({} :p{filler}))\n\
                 SubClassOf(:Clash ObjectIntersectionOf(DataMinCardinality({} :p{filler}) DataMaxCardinality({} :p{filler})))",
                lim - 1,
                lim - 1,
                lim - 2
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(
            ok_min.status.success(),
            "DataMin({qual_tag}, lim-1) failed: {}",
            String::from_utf8_lossy(&ok_min.stderr)
        );
        let v = parse_json(&ok_min);
        assert_eq!(v["consistent"], true);
        assert!(unsat_set(&v).contains("http://example.org/lim#Clash") || unsat_set(&v).contains(":Clash"));

        let over_min = classify(
            &wrap_data(&format!(
                "SubClassOf(:A DataMinCardinality({} :p{filler}))",
                lim + 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over_min, &format!("DataMin({qual_tag}, lim+1)"), &(lim + 1).to_string(), &lim_s);

        let ok_max = classify(
            &wrap_data(&format!(
                "SubClassOf(:A DataMaxCardinality({} :p{filler}))",
                lim - 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(
            ok_max.status.success(),
            "DataMax pos({qual_tag}, lim-1) failed: {}",
            String::from_utf8_lossy(&ok_max.stderr)
        );

        let ok_max_neg = classify(
            &wrap_data(&format!(
                "SubClassOf(DataMaxCardinality({} :p{filler}) :A)",
                lim - 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(
            ok_max_neg.status.success(),
            "DataMax neg({qual_tag}, lim-1) failed: {}",
            String::from_utf8_lossy(&ok_max_neg.stderr)
        );

        let over_max = classify(
            &wrap_data(&format!("SubClassOf(DataMaxCardinality({lim} :p{filler}) :A)")),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over_max, &format!("DataMax neg({qual_tag}, lim)"), &lim_s, &lim_s);

        let over_max_pos = classify(
            &wrap_data(&format!("SubClassOf(:A DataMaxCardinality({lim} :p{filler}))")),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over_max_pos, &format!("DataMax pos({qual_tag}, lim)"), &lim_s, &lim_s);

        let ok_exact = classify(
            &wrap_data(&format!(
                "SubClassOf(:A DataExactCardinality({} :p{filler}))",
                lim - 1
            )),
            "auto",
            &[],
            no_sym,
        );
        assert!(
            ok_exact.status.success(),
            "DataExact({qual_tag}, lim-1) failed: {}",
            String::from_utf8_lossy(&ok_exact.stderr)
        );

        let over_exact = classify(
            &wrap_data(&format!("SubClassOf(:A DataExactCardinality({lim} :p{filler}))")),
            "auto",
            &[],
            no_sym,
        );
        assert_clean_refusal(&over_exact, &format!("DataExact({qual_tag}, lim)"), &lim_s, &lim_s);
    }
}

/// Nested cardinality occurrences across existential, universal, nested max
/// (witness `f6_surg_51`), complement, domain/range, ABox ClassAssertion, and
/// SWRL `DLSafeRule` ClassAtom must all refuse cleanly before allocating.
#[test]
fn nested_and_rule_and_abox_high_cardinalities_refuse_cleanly() {
    let lim = MAX_CLAUSAL_CARDINALITY;
    let lim_s = lim.to_string();
    let no_sym = &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")][..];

    let header = r#"Prefix(:=<http://example.org/nest#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))
  Declaration(ObjectProperty(:op)) Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
"#;

    // Witness f6_surg_51: nested DataMaxCardinality(5000) inside ObjectMaxCardinality(1)
    let f6_surg_51 = format!(
        "{header}\
         DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"5000\"^^xsd:integer))\n\
         SubClassOf(:A ObjectMaxCardinality(1 :op DataMaxCardinality(5000 :p)))\n\
         SubClassOf(:A ObjectMinCardinality(2 :op owl:Thing))\n)"
    );
    let out = classify(&f6_surg_51, "auto", &[], &[]);
    assert_clean_refusal(&out, "f6_surg_51_auto", "5000", &lim_s);

    let cases: [(&str, &str, &str); 9] = [
        (
            "nested_exists",
            "SubClassOf(:A ObjectSomeValuesFrom(:op ObjectMinCardinality(20001 :r :B)))",
            "20001",
        ),
        (
            "nested_forall",
            "SubClassOf(:A ObjectAllValuesFrom(:op ObjectMaxCardinality(512 :r :B)))",
            "512",
        ),
        (
            "negated_max_at_limit",
            "SubClassOf(:A ObjectComplementOf(ObjectMaxCardinality(512 :r :B)))",
            "513",
        ),
        (
            "negated_min_over_limit",
            "SubClassOf(:A ObjectComplementOf(ObjectMinCardinality(513 :r :B)))",
            "513",
        ),
        (
            "obj_prop_domain",
            "ObjectPropertyDomain(:op ObjectMinCardinality(6000 :r :B))",
            "6000",
        ),
        (
            "obj_prop_range",
            "ObjectPropertyRange(:op ObjectExactCardinality(6000 :r :B))",
            "6000",
        ),
        (
            "abox_class_assertion",
            "ClassAssertion(ObjectMinCardinality(20001 :r :B) :a)",
            "20001",
        ),
        (
            "disjoint_classes_nested",
            "DisjointClasses(:A ObjectIntersectionOf(:B ObjectMinCardinality(9000 :r :C)))",
            "9000",
        ),
        (
            "dlsafe_rule_class_atom",
            "DLSafeRule(Body(ClassAtom(ObjectMinCardinality(20001 :r :B) Variable(:x))) Head(ClassAtom(:C Variable(:x))))",
            "20001",
        ),
    ];

    for (label, axiom, expected_card) in cases {
        let src = format!("{header}  {axiom}\n)");
        let out = classify(&src, "auto", &[], no_sym);
        assert_clean_refusal(&out, label, expected_card, &lim_s);
    }

    // Negation boundary symmetry: ¬(≤(lim-1)) ≡ ≥lim and ¬(≥lim) ≡ ≤(lim-1) are answered.
    let neg_max_ok = classify(
        &format!("{header}  SubClassOf(:A ObjectComplementOf(ObjectMaxCardinality({} :r :B)))\n)", lim - 1),
        "auto",
        &[],
        no_sym,
    );
    assert!(neg_max_ok.status.success(), "¬(≤(lim-1)) must be answered");

    let neg_min_ok = classify(
        &format!("{header}  SubClassOf(:A ObjectComplementOf(ObjectMinCardinality({lim} :r :B)))\n)"),
        "auto",
        &[],
        no_sym,
    );
    assert!(neg_min_ok.status.success(), "¬(≥lim) must be answered");
}

/// Extreme cardinalities (`u32::MAX`, `2^32`, `2^32 + 1`, `i64::MAX`, and
/// integers exceeding `i64::MAX`) must refuse cleanly with exit code 3 without
/// truncation, overflow panic, or allocation.
#[test]
fn extreme_and_overflow_cardinalities_refuse_cleanly() {
    let lim_s = MAX_CLAUSAL_CARDINALITY.to_string();
    let header = r#"Prefix(:=<http://example.org/ext#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:int)
"#;

    let cases = [
        (
            "u32_max_neg_max",
            "SubClassOf(ObjectMaxCardinality(4294967295 :r :B) :A)",
            "4294967295",
        ),
        (
            "two_pow_32_data_min_minus_zero",
            "SubClassOf(:A DataMinCardinality(4294967296 :p))\n  SubClassOf(:A ObjectComplementOf(DataHasValue(:p \"0\"^^xsd:int)))",
            "4294967296",
        ),
        (
            "over_u32_data_min",
            "SubClassOf(:A DataMinCardinality(4294967297 :p))",
            "4294967297",
        ),
        (
            "i64_max_obj_max",
            "SubClassOf(:A ObjectMaxCardinality(9223372036854775807 :r :B))",
            "9223372036854775807",
        ),
        (
            "i64_max_neg_obj_max",
            "SubClassOf(:A ObjectComplementOf(ObjectMaxCardinality(9223372036854775807 :r :B)))",
            "9223372036854775807",
        ),
        (
            "over_i64_max_obj_min",
            "SubClassOf(:A ObjectMinCardinality(99999999999999999999999999 :r :B))",
            "99999999999999999999999999",
        ),
        (
            "over_i64_max_data_min",
            "SubClassOf(:A DataMinCardinality(99999999999999999999999999 :p))",
            "99999999999999999999999999",
        ),
    ];

    for (label, axiom, expected_card) in cases {
        let src = format!("{header}  {axiom}\n)");
        let out = classify(&src, "auto", &[], &[]);
        assert_clean_refusal(&out, label, expected_card, &lim_s);
    }
}

/// Symbolic-source ontologies that KM 2.1.1f already solves in O(1) metadata
/// (`xsd:float` exact 4,278,190,083; `xsd:short` exact 65,536; `1,000,000`
/// object cardinality clash; `CRENO`-style 3,300,000) must remain answered
/// exactly in `auto` mode, while refusing cleanly (`rc=3`) on forced clausal
/// routes instead of crashing.
#[test]
fn symbolic_source_high_cardinalities_still_solved_in_auto_and_refused_in_clausal() {
    let lim_s = MAX_CLAUSAL_CARDINALITY.to_string();

    let float_exact = r#"Prefix(:=<http://example.org/sym#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  DataPropertyRange(:p xsd:float)
  SubClassOf(:A DataMinCardinality(4278190083 :p))
)"#;
    let out_auto = classify(float_exact, "auto", &[], &[]);
    assert!(
        out_auto.status.success(),
        "symbolic float exact must stay solved in auto: {}",
        String::from_utf8_lossy(&out_auto.stderr)
    );
    let v = parse_json(&out_auto);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());

    let out_cb = classify(float_exact, "cb_plain1", &[], &[]);
    assert_clean_refusal(&out_cb, "float_exact_cb_plain1", "4278190083", &lim_s);

    let million_clash = r#"Prefix(:=<http://example.org/sym2#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality(1000000 :r :B))
  SubClassOf(:A ObjectMaxCardinality(999999 :r :B))
)"#;
    let out_m = classify(million_clash, "auto", &[], &[]);
    assert!(
        out_m.status.success(),
        "symbolic 1M clash must stay solved in auto: {}",
        String::from_utf8_lossy(&out_m.stderr)
    );
    let vm = parse_json(&out_m);
    assert_eq!(vm["consistent"], true);
    assert!(unsat_set(&vm).contains("http://example.org/sym2#A") || unsat_set(&vm).contains(":A"));

    let out_m_manual = classify(million_clash, "manual", &[], &[]);
    assert_clean_refusal(&out_m_manual, "million_clash_manual", "1000000", &lim_s);
}

/// Completion-level guard (`konclude_ht/completion/u08.rs`): a nominal
/// disjunction beside `ObjectMinCardinality(20001)` (or `MAX_COMPLETION_DISTINCT_SUCCESSORS + 1`)
/// bypasses saturation and would otherwise allocate quadratic `DistinctEdge`s in
/// `apply_atleast_rule`. It must stop cleanly and refuse with exit code 3, while
/// `limit - 1` and TAON-style `DataExactCardinality(2022)` completion probes
/// continue to answer exactly.
#[test]
fn completion_distinct_successor_guard_prevents_konclude_ht_explosion() {
    let clausal_lim_s = MAX_CLAUSAL_CARDINALITY.to_string();
    let comp_lim = MAX_COMPLETION_DISTINCT_SUCCESSORS;
    let comp_lim_s = comp_lim.to_string();
    let make = |n: i64| {
        format!(
            "Prefix(:=<http://example.org/htguard#>)\n\
             Ontology(\n\
               Declaration(Class(:A)) Declaration(Class(:B))\n\
               Declaration(ObjectProperty(:r))\n\
               Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
               SubClassOf(:A ObjectMinCardinality({n} :r :B))\n\
               SubClassOf(:A ObjectOneOf(:a :b))\n)"
        )
    };

    for (label, n) in [("20001", 20001), ("comp_lim_plus_1", comp_lim + 1)] {
        let n_s = n.to_string();
        let over = classify(&make(n), "auto", &[], &[]);
        assert_clean_refusal(&over, &format!("disj_nom_{label}_auto"), &n_s, &clausal_lim_s);

        let over_sym = classify(
            &make(n),
            "auto",
            &[],
            &[("KM_SYMBOLIC_SOURCE_BRIDGE", "1")],
        );
        assert_clean_refusal(&over_sym, &format!("disj_nom_{label}_sym"), &n_s, &comp_lim_s);
    }

    let ok = classify(&make(MAX_CLAUSAL_CARDINALITY - 1), "auto", &[], &[]);
    assert!(
        ok.status.success(),
        "disj_nom_(clausal_lim-1) must still be answered: {}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let v = parse_json(&ok);
    assert_eq!(v["consistent"], true);
    assert!(unsat_set(&v).is_empty());

    // BioPortal TAON probe shape (`Puyouheng`/`Keytruda`): disjunction +
    // `DataExactCardinality(2022)` forces completion probes and must stay solved.
    let taon_probe = r#"Prefix(:=<http://example.org/taonprobe#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(Class(:Drug)) Declaration(Class(:Puyouheng)) Declaration(Class(:X)) Declaration(Class(:Y))
  Declaration(ObjectProperty(:has_ind))
  Declaration(DataProperty(:approved_date))
  DataPropertyRange(:approved_date xsd:dateTime)
  SubClassOf(:Puyouheng :Drug)
  SubClassOf(:Puyouheng ObjectIntersectionOf(
    ObjectSomeValuesFrom(:has_ind ObjectUnionOf(:X :Y))
    DataExactCardinality(2022 :approved_date xsd:dateTime)))
  SubClassOf(:X ObjectComplementOf(:Y))
)"#;
    let out_taon = classify(
        taon_probe,
        "auto",
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(
        out_taon.status.success(),
        "TAON-style completion probe (2022) must stay solved: {}",
        String::from_utf8_lossy(&out_taon.stderr)
    );
    let vt = parse_json(&out_taon);
    assert_eq!(vt["consistent"], true);
    assert!(unsat_set(&vt).is_empty());
}

/// Cumulative pairwise budget guard and role-color clausal guard.
#[test]
fn cumulative_pairwise_budget_and_color_mode_refuse_before_allocating() {
    let lim = MAX_CLAUSAL_CARDINALITY;
    let lim_s = lim.to_string();

    // 20 distinct restrictions at `lim` each stay below per-restriction limit
    // but would generate 20 * 130,816 = 2.6M pairwise clauses.
    let mut src = String::from("Prefix(:=<http://example.org/cum#>)\nOntology(\nDeclaration(Class(:B))\n");
    for i in 0..20 {
        src.push_str(&format!(
            "Declaration(Class(:A{i})) Declaration(ObjectProperty(:r{i}))\n\
             SubClassOf(:A{i} ObjectMinCardinality({lim} :r{i} :B))\n"
        ));
    }
    src.push(')');
    let out = classify(&src, "auto", &[], &[("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1")]);
    assert_clean_refusal(&out, "cumulative_20x_limit", &lim_s, "1048576");

    // Role-color clausal mode (`KM_CARDINALITY_COLORS=1`) also refuses above its cap.
    let color_over = r#"Prefix(:=<http://example.org/col#>)
Ontology(
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  SubClassOf(:A ObjectMinCardinality(20001 :r :B))
)"#;
    let out_col = classify(
        color_over,
        "auto",
        &[],
        &[
            ("KM_NO_SYMBOLIC_SOURCE_BRIDGE", "1"),
            ("KM_CARDINALITY_COLORS", "1"),
        ],
    );
    assert_clean_refusal(
        &out_col,
        "color_mode_20001",
        "20001",
        &MAX_COLORED_CLAUSAL_CARDINALITY.to_string(),
    );
}

/// Direct unit check of `check_cardinality_limits` covering exact symbolic
/// `u32::MAX` boundaries, `i64::MAX` overflow safety, and dead `Not(AtLeast(0))`.
#[test]
fn check_cardinality_limits_direct_boundaries() {
    let r = Role::Name("r".into());
    let b = Box::new(Concept::Name("B".into()));

    // Symbolic mode accepts `u32::MAX` on AtLeast and positive-only AtMost,
    // rejects `u32::MAX + 1` and negative-polarity `AtMost(u32::MAX)`.
    let mut ok_sym = Ontology::new();
    ok_sym.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtLeast(i64::from(u32::MAX), r.clone(), b.clone()),
    ));
    ok_sym.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(i64::from(u32::MAX), r.clone(), b.clone()),
    ));
    assert!(check_cardinality_limits(&ok_sym, true, true, false).is_ok());

    let mut neg_u32max_atmost = Ontology::new();
    neg_u32max_atmost.add(Axiom::SubClassOf(
        Concept::AtMost(i64::from(u32::MAX), r.clone(), b.clone()),
        Concept::Name("A".into()),
    ));
    assert!(check_cardinality_limits(&neg_u32max_atmost, true, true, false).is_err());

    let mut i64max_atmost = Ontology::new();
    i64max_atmost.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::AtMost(i64::MAX, r.clone(), b.clone()),
    ));
    assert!(check_cardinality_limits(&i64max_atmost, true, true, false).is_err());
    assert!(check_cardinality_limits(&i64max_atmost, false, true, false).is_err());

    // `Not(AtLeast(0, r, huge))` simplifies to `Bottom` in NNF and never expands `huge`.
    let mut dead_filler = Ontology::new();
    dead_filler.add(Axiom::SubClassOf(
        Concept::Name("A".into()),
        Concept::Not(Box::new(Concept::AtLeast(
            0,
            r.clone(),
            Box::new(Concept::AtLeast(100_000, r, b)),
        ))),
    ));
    assert!(check_cardinality_limits(&dead_filler, false, true, false).is_ok());
}
