//! Independent adversarial review tests (agent a100) for a95's GS1GDSN/OF
//! changes (commits 4f50ebf91 and 2d09749ba).
//!
//! Covers all five reviewed areas:
//! 1. `strlang.rs`: length-interval x DFA algebra, periodic length spectra,
//!    saturating cardinality, Hopcroft minimisation, bounded-length subset/
//!    disjointness, multi-facet merging, huge bounds, and `max < min`.
//! 2. Witness-free string cells (`vocabulary.rs`), `ht_bridge` certification of
//!    `DRange::Lang`, and `private_data_expr.rs` built-in OWL 2 range sizing.
//! 3. `drop_head_builtin_rules`: strict refusal, lenient warning, SQWRL
//!    observer handling, and exact evaluation of surviving body-builtin rules.
//! 4. `value_blind` concrete OWL 2 literals & lexical rejection, vacuous
//!    `DataMinCardinality(0)` vs non-vacuous positions & `Min(1)`, pure-object
//!    rule value-singleton elision & forcing cardinalities / `DataRule`, and
//!    `idle_rules` before `rule_components` (including inconsistent sources).
//! 5. Exact evaluation of OF-style numeric comparison built-in rules across
//!    `xsd:float` assertions and `xsd:long` rule constants in `classify` and
//!    `--realize`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

const PRE: &str = r#"Prefix(:=<http://ex.org/a100#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Prefix(sqwrl:=<http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#>)
"#;

fn wrap(body: &str) -> String {
    format!("{PRE}Ontology(<http://ex.org/a100/test>\n{body}\n)\n")
}

struct KmResult {
    code: i32,
    json: Option<serde_json::Value>,
    stdout: String,
    stderr: String,
}

fn run_km(ofn: &str, args: &[&str], env_extra: &[(&str, &str)]) -> KmResult {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let input_path = tmp.join(format!("a100_review_{}_{}.ofn", std::process::id(), id));
    std::fs::write(&input_path, ofn).expect("write test ofn");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    let is_realize = args.iter().any(|a| a.starts_with("--realize"));
    if !is_realize {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for &(k, v) in env_extra {
        cmd.env(k, v);
    }
    cmd.arg("classify").arg("--iris").arg("full");
    for &a in args {
        cmd.arg(a);
    }
    cmd.arg(&input_path);

    let out = cmd.output().expect("run km classify");
    let _ = std::fs::remove_file(&input_path);
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let json = if code == 0 {
        serde_json::from_str(&stdout).ok()
    } else {
        None
    };
    KmResult {
        code,
        json,
        stdout,
        stderr,
    }
}

fn short(raw: &str) -> String {
    let t = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, l)) = t.rsplit_once('#') {
        l.to_string()
    } else if let Some((_, l)) = t.rsplit_once('/') {
        l.to_string()
    } else {
        t.to_string()
    }
}

struct Sem {
    consistent: bool,
    unsat: BTreeSet<String>,
    subs: BTreeSet<(String, String)>,
    types: BTreeSet<(String, String)>,
    notes: Vec<String>,
}

fn parse_sem(res: &KmResult) -> Sem {
    assert_eq!(res.code, 0, "expected rc=0, got {} stderr={}", res.code, res.stderr);
    assert!(
        !res.stdout.contains("urn:km:internal:") && !res.stdout.contains("__km_abox_probe_"),
        "internal IRI leaked into output"
    );
    let v = res.json.as_ref().expect("valid JSON");
    let consistent = v["consistent"].as_bool().unwrap();
    let dropped = v["dropped"].as_u64().unwrap_or(0);
    assert_eq!(dropped, 0, "unexpected dropped clauses: {dropped}");
    assert!(v["approximate"].is_null(), "unexpected approximate flag");
    let notes = v["lenient"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    if !consistent {
        return Sem {
            consistent: false,
            unsat: BTreeSet::new(),
            subs: BTreeSet::new(),
            types: BTreeSet::new(),
            notes,
        };
    }
    let unsat: BTreeSet<String> = v["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| short(x.as_str().unwrap()))
        .filter(|s| s != "Thing" && s != "Nothing")
        .collect();
    let mut up: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut nodes: BTreeSet<String> = BTreeSet::new();
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            let a = short(pair[0].as_str().unwrap());
            let b = short(pair[1].as_str().unwrap());
            if a != b && a != "Thing" && b != "Thing" && a != "Nothing" && b != "Nothing"
                && !unsat.contains(&a) && !unsat.contains(&b)
            {
                up.entry(a.clone()).or_default().push(b.clone());
                nodes.insert(a);
                nodes.insert(b);
            }
        }
    } else if let Some(obj) = v["subsumptions"].as_object() {
        for (a_raw, bs) in obj {
            let a = short(a_raw);
            for b_val in bs.as_array().unwrap() {
                let b = short(b_val.as_str().unwrap());
                if a != b && a != "Thing" && b != "Thing" && a != "Nothing" && b != "Nothing"
                    && !unsat.contains(&a) && !unsat.contains(&b)
                {
                    up.entry(a.clone()).or_default().push(b.clone());
                    nodes.insert(a.clone());
                    nodes.insert(b);
                }
            }
        }
    }
    let mut subs = BTreeSet::new();
    for c in nodes {
        let mut seen = BTreeSet::new();
        let mut stack = vec![c.clone()];
        seen.insert(c.clone());
        while let Some(cur) = stack.pop() {
            if let Some(ps) = up.get(&cur) {
                for p in ps {
                    if seen.insert(p.clone()) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        seen.remove(&c);
        for p in seen {
            subs.insert((c.clone(), p));
        }
    }
    let mut types = BTreeSet::new();
    if let Some(arr) = v["types"].as_array() {
        for pair in arr {
            if let (Some(i), Some(c)) = (pair[0].as_str(), pair[1].as_str()) {
                let cs = short(c);
                if cs != "Thing" && cs != "Nothing" {
                    types.insert((short(i), cs));
                }
            }
        }
    }
    Sem {
        consistent,
        unsat,
        subs,
        types,
        notes,
    }
}

fn entails_sub(sem: &Sem, sub: &str, sup: &str) -> bool {
    sem.unsat.contains(sub) || sem.subs.contains(&(sub.to_string(), sup.to_string()))
}

// =========================================================================
// Claim 1: strlang.rs rewrite & string_facets
// =========================================================================

#[test]
fn strlang_length_bounds_cardinality_and_max_lt_min() {
    // M01: max < min is empty; M02: length 0 has cardinality 1 (so Min(2) is unsat, Min(1) is sat).
    let ofn = wrap(r#"
Declaration(Class(:EmptyLen))
Declaration(Class(:Len0Min1))
Declaration(Class(:Len0Min2))
Declaration(DataProperty(:p))
SubClassOf(:EmptyLen DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "5"^^xsd:nonNegativeInteger xsd:maxLength "3"^^xsd:nonNegativeInteger)))
SubClassOf(:Len0Min1 DataMinCardinality(1 :p DatatypeRestriction(xsd:string xsd:length "0"^^xsd:nonNegativeInteger)))
SubClassOf(:Len0Min2 DataMinCardinality(2 :p DatatypeRestriction(xsd:string xsd:length "0"^^xsd:nonNegativeInteger)))
"#);
    let sem = parse_sem(&run_km(&ofn, &[], &[]));
    assert!(sem.consistent);
    assert!(sem.unsat.contains("EmptyLen"));
    assert!(!sem.unsat.contains("Len0Min1"));
    assert!(sem.unsat.contains("Len0Min2"));
}

#[test]
fn strlang_subset_on_bounded_length_with_dead_state_in_other() {
    // Directly kills M05 (`subset_on` early dead-state return when `all_lens == false`):
    // 1. Small bounded language `L("a|bc") ∩ Σ^1 = {"a"} ⊆ L("a")`.
    // 2. Large bounded language `L("[0-9]+|x[0-9]{6}") ∩ Σ^{1..5}` (111,110 strings > MAX_ENUMERATED_SIZE,
    //    so NO finite literal cover can mask a broken `subset_on`): every string of length 1..5 lies in
    //    `L("[0-9]+")`, while prefix `"x"` is live in `self` (via length 7) and dead in `other`.
    let ofn = wrap(r#"
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:LargeA))
Declaration(Class(:LargeB))
Declaration(DataProperty(:p))
Declaration(DataProperty(:q))
SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "a|bc" xsd:length "1"^^xsd:nonNegativeInteger)))
SubClassOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "a")) :B)
SubClassOf(:LargeA DataSomeValuesFrom(:q DatatypeRestriction(xsd:string xsd:pattern "[0-9]+|x[0-9]{6}" xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "5"^^xsd:nonNegativeInteger)))
SubClassOf(DataSomeValuesFrom(:q DatatypeRestriction(xsd:string xsd:pattern "[0-9]+")) :LargeB)
"#);
    for route in ["auto", "ht_bridge"] {
        let sem = parse_sem(&run_km(&ofn, &[], &[("KM_ROUTE", route)]));
        assert!(sem.consistent, "route={route}");
        assert!(!sem.unsat.contains("A"), "route={route}");
        assert!(entails_sub(&sem, "A", "B"), "route={route}: A <= B must hold; subs={:?}", sem.subs);
        assert!(!sem.unsat.contains("LargeA"), "route={route}");
        assert!(entails_sub(&sem, "LargeA", "LargeB"), "route={route}: LargeA <= LargeB must hold; subs={:?}", sem.subs);
    }

    // Direct check on `datatype_relation_clauses_with` (kills M05): in full classification,
    // `Lang::atoms()` independently prunes `R1 \ R2 = ∅`, masking a broken `Dfa::subset_on`
    // early-dead exit (`if all_lens && !live_b[tb]`). Calling `datatype_relation_clauses_with`
    // directly verifies the direct inclusion clause `R1(x) -> R2(x)` emitted via `Lang::subset_of`.
    let r1 = "__dt__c__DatatypeRestriction(xsd:string xsd:pattern \"[0-9]+|x[0-9]{6}\" xsd:minLength \"1\"^^xsd:integer xsd:maxLength \"5\"^^xsd:integer)";
    let r2 = "__dt__c__DatatypeRestriction(xsd:string xsd:pattern \"[0-9]+\")";
    let names: BTreeSet<String> = [r1.to_string(), r2.to_string()].into_iter().collect();
    let rel_clauses = kobayashi_marust::frontend::datatypes::datatype_relation_clauses_with(
        &names, 64, None, false,
    );
    let has_direct_sub = rel_clauses.iter().any(|cl| {
        cl.body.len() == 1
            && cl.head.len() == 1
            && matches!(&cl.body[0], kobayashi_marust::frontend::clauses::Atom::Concept(c, _) if c == r1)
            && matches!(&cl.head[0], kobayashi_marust::frontend::clauses::Atom::Concept(c, _) if c == r2)
    });
    assert!(
        has_direct_sub,
        "datatype_relation_clauses_with must emit direct inclusion R1 -> R2 via Dfa::subset_on (kills M05)"
    );
}

#[test]
fn strlang_periodic_spectrum_phase_and_huge_bounds() {
    // Kills M03 (spectrum phase offset) and exercises huge length bounds (10^6) without automaton blowup.
    // `a(bb)*` accepts odd lengths only (`mu=1, period=2`):
    // - `length 10000` is empty (kills M03 where `base_rem = 0` falsely accepts even `10000`);
    // - `minLength 10001` is infinite and non-empty.
    let ofn = wrap(r#"
Declaration(Class(:EvenUnsat))
Declaration(Class(:OddInfSat))
Declaration(Class(:HugeSat))
Declaration(Class(:HugeDisj))
Declaration(Class(:SubCheck))
Declaration(Class(:SupCheck))
Declaration(DataProperty(:p))
SubClassOf(:EvenUnsat DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "a(bb)*" xsd:length "10000"^^xsd:nonNegativeInteger)))
SubClassOf(:OddInfSat DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "a(bb)*" xsd:minLength "10001"^^xsd:nonNegativeInteger)))
SubClassOf(:HugeSat DataMinCardinality(2 :p DatatypeRestriction(xsd:string xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "1000000"^^xsd:nonNegativeInteger)))
SubClassOf(:HugeDisj DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1000001"^^xsd:nonNegativeInteger)))
SubClassOf(:HugeDisj DataAllValuesFrom(:p DatatypeRestriction(xsd:string xsd:maxLength "1000000"^^xsd:nonNegativeInteger)))
SubClassOf(:SubCheck DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "500000"^^xsd:nonNegativeInteger xsd:maxLength "1000000"^^xsd:nonNegativeInteger)))
SubClassOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "1000000"^^xsd:nonNegativeInteger)) :SupCheck)
"#);
    for route in ["auto", "ht_bridge"] {
        let sem = parse_sem(&run_km(&ofn, &[], &[("KM_ROUTE", route)]));
        assert!(sem.consistent, "route={route}");
        assert!(sem.unsat.contains("EvenUnsat"), "route={route}");
        assert!(!sem.unsat.contains("OddInfSat"), "route={route}");
        assert!(!sem.unsat.contains("HugeSat"), "route={route}");
        assert!(sem.unsat.contains("HugeDisj"), "route={route}");
        assert!(entails_sub(&sem, "SubCheck", "SupCheck"), "route={route}");
    }

    // Finite string language whose only string exceeds MAX_WITNESS_LEN (100,000) fails closed cleanly (rc=3) or exact.
    let over_cap = wrap(r#"
Declaration(Class(:OverCap))
Declaration(DataProperty(:p))
SubClassOf(:OverCap DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "a(bb)*" xsd:length "100001"^^xsd:nonNegativeInteger)))
"#);
    let r = run_km(&over_cap, &[], &[]);
    assert!(r.code == 3 || (r.code == 0 && !parse_sem(&r).unsat.contains("OverCap")));
}

#[test]
fn strlang_size_in_matrix_unbounded_cycle_and_disjoint_on() {
    // Kills M06 (size_in off-by-one span), M07 (unbounded cycle flip), and M08 (disjoint_on skip accept).
    let ofn = wrap(r#"
Declaration(Class(:ExactTwoSat))
Declaration(Class(:ExactTwoUnsat))
Declaration(Class(:UnboundedSat))
Declaration(Class(:OverlapSat))
Declaration(Class(:DisjUnsat))
Declaration(DataProperty(:p))
Declaration(DataProperty(:q))
FunctionalDataProperty(:q)
SubClassOf(:ExactTwoSat DataMinCardinality(2 :p DatatypeRestriction(xsd:string xsd:pattern "a+" xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "2"^^xsd:nonNegativeInteger)))
SubClassOf(:ExactTwoUnsat DataMinCardinality(3 :p DatatypeRestriction(xsd:string xsd:pattern "a+" xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "2"^^xsd:nonNegativeInteger)))
SubClassOf(:UnboundedSat DataMinCardinality(3 :p DatatypeRestriction(xsd:string xsd:pattern "a+" xsd:minLength "10000"^^xsd:nonNegativeInteger)))
SubClassOf(:OverlapSat DataSomeValuesFrom(:q DatatypeRestriction(xsd:string xsd:pattern "a|b")))
SubClassOf(:OverlapSat DataSomeValuesFrom(:q DatatypeRestriction(xsd:string xsd:pattern "b|c")))
SubClassOf(:DisjUnsat DataSomeValuesFrom(:q DatatypeRestriction(xsd:string xsd:pattern "a|b")))
SubClassOf(:DisjUnsat DataSomeValuesFrom(:q DatatypeRestriction(xsd:string xsd:pattern "c|d")))
"#);
    let sem = parse_sem(&run_km(&ofn, &[], &[]));
    assert!(sem.consistent);
    assert!(!sem.unsat.contains("ExactTwoSat"));
    assert!(sem.unsat.contains("ExactTwoUnsat"));
    assert!(!sem.unsat.contains("UnboundedSat"));
    assert!(!sem.unsat.contains("OverlapSat"));
    assert!(sem.unsat.contains("DisjUnsat"));
}

#[test]
fn strlang_multiple_minlength_facets_take_max_and_hopcroft_equivalence() {
    // Kills M09 (overwriting min_len instead of max) and exercises Hopcroft minimization (M04).
    let ofn = wrap(r#"
Declaration(Class(:MultiMinUnsat))
Declaration(Class(:HopA))
Declaration(Class(:HopB))
Declaration(DataProperty(:p))
SubClassOf(:MultiMinUnsat DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "5"^^xsd:nonNegativeInteger xsd:minLength "1"^^xsd:nonNegativeInteger)))
SubClassOf(:MultiMinUnsat DataAllValuesFrom(:p DatatypeRestriction(xsd:string xsd:length "3"^^xsd:nonNegativeInteger)))
SubClassOf(:HopA DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "(a|b)*a(a|b)(a|b)")))
SubClassOf(:HopA DataAllValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "(a|b)*a[ab][ab]"))))
SubClassOf(:HopB DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "(ab|cd|ad|cb)(a|b)+")))
SubClassOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "[ac][bd][ab]+")) :HopA)
"#);
    let sem = parse_sem(&run_km(&ofn, &[], &[]));
    assert!(sem.consistent);
    assert!(sem.unsat.contains("MultiMinUnsat"));
    assert!(sem.unsat.contains("HopA"));
    assert!(sem.unsat.contains("HopB"));
}

// =========================================================================
// Claim 2: witness-free string cells, ht_bridge DRange::Lang, private_data_expr
// =========================================================================

#[test]
fn vocabulary_string_cells_witness_free_membership_and_plain_literal_at_huge_length() {
    // 1. PlainLiteral subsumption & complement clash at length 10^6.
    let ofn = wrap(r#"
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:Clash))
Declaration(DataProperty(:p))
SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1000000"^^xsd:nonNegativeInteger)))
SubClassOf(DataSomeValuesFrom(:p rdf:PlainLiteral) :B)
SubClassOf(:Clash DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1000000"^^xsd:nonNegativeInteger)))
SubClassOf(:Clash DataAllValuesFrom(:p DataComplementOf(rdf:PlainLiteral)))
"#);
    let sem = parse_sem(&run_km(&ofn, &[], &[]));
    assert!(sem.consistent);
    assert!(!sem.unsat.contains("A"));
    assert!(entails_sub(&sem, "A", "B"));
    assert!(sem.unsat.contains("Clash"));

    // 2. Kills M11 (`vocabulary::cell_member` `subset_of` branch): overlapping huge string ranges
    //    `[1..1_000_000]` and `[500_000..2_000_000]` force `string_cells` to synthesize witness-free
    //    partition cells; without `cell_member` emitting `cell -> range` clauses, `A <= B` is lost!
    let overlap = wrap(r#"
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(DataProperty(:p))
SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "1000000"^^xsd:nonNegativeInteger)))
SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "500000"^^xsd:nonNegativeInteger xsd:maxLength "2000000"^^xsd:nonNegativeInteger)))
SubClassOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "500000"^^xsd:nonNegativeInteger xsd:maxLength "1000000"^^xsd:nonNegativeInteger)) :B)
"#);
    let osem = parse_sem(&run_km(&overlap, &[], &[]));
    assert!(osem.consistent);
    assert!(!osem.unsat.contains("A"));
    assert!(entails_sub(&osem, "A", "B"), "overlapping huge string cells must entail A <= B (kills M11)");
}

#[test]
fn ht_bridge_string_cells_exact_defers_or_detects_exhausted_cells() {
    // Kills M10 & M13:
    // - `xsd:string \ minLength(1) = {""}` (size 1 < 2),
    // - `xsd:string \ (minLength(1) ∪ {""}) = ∅` (exhausted without finite cover -> ht_bridge MUST defer or unsat!),
    // - `pattern "123"` intersected with undecided `xsd:Name` (unsat -> ht_bridge MUST defer, kills M13!),
    // - `a| ` minus token = {" "} (size 1 < 2),
    // - `[a-b]{2}` (size 4) minus 3 literals = {"bb"} (size 1 < 2).
    let cases = [
        (true, r#"
Declaration(Class(:A)) Declaration(DataProperty(:p))
DataPropertyRange(:p xsd:string)
SubClassOf(:A DataMinCardinality(2 :p xsd:string))
SubClassOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1"^^xsd:nonNegativeInteger)) owl:Nothing)
"#),
        (true, r#"
Declaration(Class(:A)) Declaration(DataProperty(:p))
DataPropertyRange(:p xsd:string)
SubClassOf(:A DataSomeValuesFrom(:p xsd:string))
SubClassOf(DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:minLength "1"^^xsd:nonNegativeInteger)) owl:Nothing)
SubClassOf(DataHasValue(:p ""^^xsd:string) owl:Nothing)
"#),
        (false, r#"
Declaration(Class(:A)) Declaration(DataProperty(:p))
SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "123")))
SubClassOf(:A DataAllValuesFrom(:p xsd:Name))
"#),
        (true, r#"
Declaration(Class(:A)) Declaration(DataProperty(:p))
SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:string xsd:pattern "a| ")))
SubClassOf(DataSomeValuesFrom(:p xsd:token) owl:Nothing)
"#),
        (true, r#"
Declaration(Class(:A)) Declaration(DataProperty(:p))
DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:pattern "[a-b]{2}"))
SubClassOf(:A DataMinCardinality(2 :p xsd:string))
SubClassOf(:A DataAllValuesFrom(:p DataComplementOf(DataOneOf("aa"^^xsd:string "ab"^^xsd:string "ba"^^xsd:string))))
"#),
    ];
    for (auto_must_solve, body) in cases {
        let ofn = wrap(body);
        let auto_r = run_km(&ofn, &[], &[]);
        if auto_must_solve {
            let auto = parse_sem(&auto_r);
            assert!(auto.consistent);
            assert!(auto.unsat.contains("A"), "auto missed unsat(A) on:\n{body}");
        } else if auto_r.code == 0 {
            assert!(parse_sem(&auto_r).unsat.contains("A"), "auto UNSOUND: missed unsat(A) on:\n{body}");
        } else {
            assert_eq!(auto_r.code, 3);
        }

        let br = run_km(&ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
        if br.code == 0 {
            let bsem = parse_sem(&br);
            assert!(bsem.consistent);
            assert!(bsem.unsat.contains("A"), "ht_bridge UNSOUND: missed unsat(A) on:\n{body}");
        } else {
            assert_eq!(br.code, 3, "ht_bridge must either solve exactly or defer with rc=3");
        }
    }

    // Direct soundness-gate check on `datatype_bridge_route_exact` (kills M13):
    // `ofn` emits an exact finite cover `R(x) -> "a"(x) ∨ "b"(x)` for `pattern "a|b"` (size 2),
    // so intact `tin` passes `datatype_bridge_route_exact`. Stripping that 2-literal cover clause
    // keeps every pairwise inclusion (`"a" -> R`, `"b" -> R`) and disjointness (`"a" ⊥ "b"`), so
    // `tbox_extension_evidence_exact` still passes, while `R` (size 2) lacks 3 realizing values
    // for `DataMaxCardinality(2 :p)` on LHS: ONLY `string_cells_exact` rejects `tin_uncovered`!
    let min2_singleton = wrap(r#"
Declaration(Class(:B))
Declaration(DataProperty(:p))
DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:pattern "a|b"))
SubClassOf(DataMaxCardinality(2 :p) :B)
"#);
    let tin = kobayashi_marust::frontend::ofn_to_symbolic_frontend(&min2_singleton)
        .expect("parse min2_singleton")
        .source_bridge_input()
        .expect("source_bridge_input min2_singleton");
    assert!(
        kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact(&tin, true),
        "intact TInput with exact finite string cover must pass datatype_bridge_route_exact"
    );
    let mut tin_uncovered = tin.clone();
    let before_len = tin_uncovered.clauses.len();
    tin_uncovered.clauses.retain(|cl| {
        let is_lang_cover = cl.body.len() == 1
            && matches!(
                &cl.body[0],
                kobayashi_marust::orchestrate::cb_to_ht::HAtom::Concept { neg: false, c, .. }
                    if tin.concepts[*c].starts_with("__dt__c__DatatypeRestriction(")
            )
            && !cl.head.is_empty()
            && cl.head.iter().all(|a| {
                matches!(
                    a,
                    kobayashi_marust::orchestrate::cb_to_ht::HAtom::Concept { neg: false, c, .. }
                        if tin.concepts[*c].starts_with("__dt__val__")
                )
            });
        !is_lang_cover
    });
    assert!(
        tin_uncovered.clauses.len() < before_len,
        "expected to strip the finite cover clause for DRange::Lang(\"a\")"
    );
    assert!(
        !kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact(&tin_uncovered, true),
        "string_cells_exact MUST reject uncovered size-1 DRange::Lang under DataMinCardinality(2) (kills M13)"
    );
}

#[test]
fn ht_bridge_disjoint_data_properties_string_pigeonhole() {
    let ofn = wrap(r#"
Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) Declaration(NamedIndividual(:x))
DisjointDataProperties(:p :q)
ClassAssertion(:A :x)
SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:string xsd:pattern "a|b|c|d")))
DataPropertyAssertion(:q :x "a"^^xsd:string)
DataPropertyAssertion(:q :x "b"^^xsd:string)
DataPropertyAssertion(:q :x "c"^^xsd:string)
"#);
    let auto = parse_sem(&run_km(&ofn, &[], &[]));
    assert!(!auto.consistent);
    let br = run_km(&ofn, &[], &[("KM_ROUTE", "ht_bridge")]);
    if br.code == 0 {
        assert!(!parse_sem(&br).consistent, "ht_bridge missed inconsistency");
    } else {
        assert_eq!(br.code, 3);
    }
}

#[test]
fn private_data_expr_builtin_owl2_range_capacity_check() {
    // Kills M12 (`cap < witness_used` weakened to `cap == 0`):
    // 1. Huge non-empty built-in string-facet range with Exact(1) abstracts cleanly and solves with rc=0.
    let huge_ok = wrap(r#"
Declaration(Class(:HugeOk)) Declaration(Class(:Dom))
Declaration(DataProperty(:p)) Declaration(Datatype(:u))
DataPropertyDomain(:p :Dom)
DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:minLength "1"^^xsd:nonNegativeInteger xsd:maxLength "1000000"^^xsd:nonNegativeInteger))
SubClassOf(:HugeOk DataExactCardinality(1 :p :u))
"#);
    let sem_ok = parse_sem(&run_km(&huge_ok, &["--lenient", "--unknown-datatypes=free"], &[]));
    assert!(sem_ok.consistent);
    assert!(!sem_ok.unsat.contains("HugeOk"));
    assert!(entails_sub(&sem_ok, "HugeOk", "Dom"));

    // 2. `xsd:boolean` has size 2 < 3 -> MUST NOT abstract `Min(3 :p :u)` to a satisfiable fresh class!
    //    Must either return rc=3 (safe refusal) or rc=0 with `TooMany` UNSAT. (M12 falsely returns rc=0 + TooMany SAT!)
    let bool_min3 = wrap(r#"
Declaration(Class(:TooMany)) Declaration(DataProperty(:p)) Declaration(Datatype(:u))
DataPropertyRange(:p xsd:boolean)
SubClassOf(:TooMany DataMinCardinality(3 :p :u))
"#);
    let r_bool = run_km(&bool_min3, &["--lenient", "--unknown-datatypes=free"], &[]);
    if r_bool.code == 0 {
        let sem = parse_sem(&r_bool);
        assert!(sem.unsat.contains("TooMany"), "boolean size 2 < 3 must make TooMany unsat (kills M12)");
    } else {
        assert_eq!(r_bool.code, 3);
    }

    // 3. `length 0` has size 1 -> `Max(1 :p :u)` is `owl:Thing`, so `Other ⊑ Cap1`.
    //    Must NEVER return rc=0 with `Other ⋢ Cap1` (also kills M12!).
    let len0_max1 = wrap(r#"
Declaration(Class(:Cap1)) Declaration(Class(:Other))
Declaration(DataProperty(:p)) Declaration(Datatype(:u))
DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:length "0"^^xsd:nonNegativeInteger))
EquivalentClasses(:Cap1 DataMaxCardinality(1 :p :u))
"#);
    let r_len0 = run_km(&len0_max1, &["--lenient", "--unknown-datatypes=free"], &[]);
    if r_len0.code == 0 {
        let sem = parse_sem(&r_len0);
        assert!(entails_sub(&sem, "Other", "Cap1"), "length 0 size 1 makes Max(1) == Thing (kills M12)");
    } else {
        assert_eq!(r_len0.code, 3);
    }

    // 4. Empty built-in range (size 0 < 1) -> `EmptyRange` must either be UNSAT or refuse with rc=3.
    let empty_rng = wrap(r#"
Declaration(Class(:EmptyRange)) Declaration(DataProperty(:p)) Declaration(Datatype(:u))
DataPropertyRange(:p DatatypeRestriction(xsd:string xsd:minLength "5"^^xsd:nonNegativeInteger xsd:maxLength "3"^^xsd:nonNegativeInteger))
SubClassOf(:EmptyRange DataExactCardinality(1 :p :u))
"#);
    let r_emp = run_km(&empty_rng, &["--lenient", "--unknown-datatypes=free"], &[]);
    if r_emp.code == 0 {
        let sem = parse_sem(&r_emp);
        assert!(sem.unsat.contains("EmptyRange"));
    } else {
        assert_eq!(r_emp.code, 3);
    }
}

// =========================================================================
// Claim 3: drop_head_builtin_rules
// =========================================================================

#[test]
fn drop_head_builtin_rules_strict_refuses_lenient_warns_and_keeps_valid_body_rule() {
    // Kills M15 (skipping drop_head_builtin_rules): strict must refuse (rc=3);
    // lenient must drop ONLY the head-builtin rule with warning and still evaluate
    // the valid body-builtin rule so `Probe ⊑ Fired` holds!
    let ofn = wrap(r#"
Declaration(Class(:A)) Declaration(Class(:Fired)) Declaration(Class(:BadHead)) Declaration(Class(:Probe))
Declaration(DataProperty(:gi)) Declaration(DataProperty(:bmi)) Declaration(NamedIndividual(:a))
ClassAssertion(:A :a)
DataPropertyAssertion(:gi :a "15.0"^^xsd:float)
EquivalentClasses(:Probe ObjectOneOf(:a))
DLSafeRule(Body(ClassAtom(:A Variable(:f)) DataPropertyAtom(:gi Variable(:f) Variable(:g)) BuiltInAtom(swrlb:lessThanOrEqual Variable(:g) "20"^^xsd:long)) Head(ClassAtom(:Fired Variable(:f))))
DLSafeRule(Body(ClassAtom(:A Variable(:f)) DataPropertyAtom(:bmi Variable(:f) Variable(:b))) Head(ClassAtom(:BadHead Variable(:f)) BuiltInAtom(swrlb:notEqual Variable(:f) Variable(:unbound1))))
"#);
    let strict = run_km(&ofn, &[], &[]);
    assert_eq!(strict.code, 3, "strict mode must refuse head-builtin rule");

    let lenient = run_km(&ofn, &["--lenient"], &[]);
    let sem = parse_sem(&lenient);
    assert!(sem.consistent);
    assert!(entails_sub(&sem, "Probe", "Fired"), "valid body-builtin rule must still fire");
    assert!(!entails_sub(&sem, "Probe", "BadHead"));
    assert!(
        sem.notes.iter().any(|n| n.contains("in the rule head"))
            || lenient.stderr.contains("in the rule head"),
        "expected head-builtin warning; notes={:?} stderr={}",
        sem.notes,
        lenient.stderr
    );

    // Extended --realize mode keeps full_repair() off and must still refuse.
    let len_real = run_km(&ofn, &["--lenient", "--realize"], &[]);
    assert_eq!(len_real.code, 3);
}

#[test]
fn drop_head_builtin_rules_does_not_classify_sqwrl_observer_as_head_builtin() {
    // Kills M14 (removing `!is_sqwrl_observer_atom` check): SQWRL observer in Head
    // must NOT trigger the "in the rule head" drop note.
    let ofn = wrap(r#"
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(NamedIndividual(:a))
ClassAssertion(:A :a)
SubClassOf(:A :B)
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(BuiltInAtom(sqwrl:select Variable(:x))))
"#);
    let strict = run_km(&ofn, &[], &[]);
    assert_eq!(strict.code, 3);

    let lenient = run_km(&ofn, &["--lenient"], &[]);
    let sem = parse_sem(&lenient);
    assert!(sem.consistent);
    assert!(entails_sub(&sem, "A", "B"));
    assert!(
        !sem.notes.iter().any(|n| n.contains("in the rule head"))
            && !lenient.stderr.contains("in the rule head"),
        "SQWRL observer must not emit head-builtin drop note; notes={:?} stderr={}",
        sem.notes,
        lenient.stderr
    );
}

// =========================================================================
// Claim 4: value_blind, vacuous Min(0), pure-object singleton elision, pre-idle_rules
// =========================================================================

#[test]
fn value_blind_rejects_ill_typed_concrete_literals_and_preserves_value_clashes() {
    // Kills M16 (skipping lexical check in value_blind): ill-typed literals on an otherwise
    // value-blind property MUST still be rejected in strict mode (rc=2).
    for bad in [
        r#""4.9 "^^xsd:decimal"#,
        r#""1/0"^^owl:rational"#,
        r#""128"^^xsd:byte"#,
        r#""<a/>"^^rdf:XMLLiteral"#,
        r#""2020-01-01T00:00:00"^^xsd:dateTimeStamp"#,
    ] {
        let ofn = wrap(&format!(
            "Declaration(Class(:A)) Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a))\n\
             DataPropertyDomain(:p :A)\n\
             DataPropertyAssertion(:p :a {bad})\n"
        ));
        let r = run_km(&ofn, &[], &[]);
        assert_eq!(r.code, 2, "ill-typed literal {bad} must fail strict conformance, stderr={}", r.stderr);
    }

    // Equal-value NegativeDataPropertyAssertion clash across different lexical forms & types.
    let neg_clash = wrap(r#"
Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a))
DataPropertyAssertion(:p :a "1"^^xsd:integer)
NegativeDataPropertyAssertion(:p :a "1.0"^^xsd:decimal)
"#);
    assert!(!parse_sem(&run_km(&neg_clash, &[], &[])).consistent);
    assert!(!parse_sem(&run_km(&neg_clash, &["--lenient"], &[])).consistent);

    // Functional clash across SameIndividual merging.
    let func_same = wrap(r#"
Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
FunctionalDataProperty(:p)
SameIndividual(:a :b)
DataPropertyAssertion(:p :a "1.0"^^xsd:float)
DataPropertyAssertion(:p :b "2.0"^^xsd:float)
"#);
    assert!(!parse_sem(&run_km(&func_same, &[], &[])).consistent);
    assert!(!parse_sem(&run_km(&func_same, &["--lenient"], &[])).consistent);
}

#[test]
fn vacuous_min_zero_removed_but_min_one_and_nonvacuous_positions_preserved() {
    // Kills M17 (`== Some(0)` weakened to `<= 1`) and checks LHS / negated `Min(0)`.
    let ofn = wrap(r#"
Declaration(Class(:Min1Empty))
Declaration(Class(:Min0Empty))
Declaration(Class(:LhsMin0))
Declaration(Class(:Target))
Declaration(Class(:NegMin0))
Declaration(DataProperty(:p1))
Declaration(DataProperty(:p2))
Declaration(DataProperty(:p3))
Declaration(DataProperty(:p4))
SubClassOf(:Min1Empty DataMinCardinality(1 :p1 DataComplementOf(rdfs:Literal)))
SubClassOf(:Min0Empty DataMinCardinality(0 :p2 DataComplementOf(rdfs:Literal)))
SubClassOf(DataMinCardinality(0 :p3 xsd:string) :Target)
SubClassOf(:NegMin0 ObjectComplementOf(DataMinCardinality(0 :p4 xsd:string)))
"#);
    for args in [&[][..], &["--lenient"][..]] {
        let sem = parse_sem(&run_km(&ofn, args, &[]));
        assert!(sem.consistent);
        assert!(sem.unsat.contains("Min1Empty"), "Min(1) on empty range MUST make class unsat");
        assert!(!sem.unsat.contains("Min0Empty"), "Min(0) on empty range is vacuously sat");
        assert!(entails_sub(&sem, "LhsMin0", "Target"), "Min(0) on LHS == Thing so LhsMin0 <= Target");
        assert!(sem.unsat.contains("NegMin0"), "Not(Min(0)) == Nothing");
    }
}

#[test]
fn pure_object_rule_singleton_elision_respects_forcing_body_head_and_data_rules() {
    // 1. Kills M18 (ignoring forcing `RuleAtom::Class` in rule body):
    //    MUST be a binary rule (two variables linked by `:r`) so `unary_rule_scan` does NOT lower it!
    //    `DataMaxCardinality(1 :d xsd:integer)` in Body is negative -> forces distinct data successors
    //    unless value singletons collapse `"1"^^xsd:integer` and `"01"^^xsd:int` to one value.
    let binary_body_forcing = wrap(r#"
Declaration(Class(:B)) Declaration(Class(:Probe))
Declaration(ObjectProperty(:r)) Declaration(DataProperty(:d))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
ObjectPropertyAssertion(:r :a :b)
DataPropertyAssertion(:d :a "1"^^xsd:integer)
DataPropertyAssertion(:d :a "01"^^xsd:int)
DataPropertyRange(:d DataOneOf("1"^^xsd:integer))
EquivalentClasses(:Probe ObjectOneOf(:b))
DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)) ClassAtom(DataMaxCardinality(1 :d xsd:integer) Variable(:x))) Head(ClassAtom(:B Variable(:y))))
"#);
    for env in [&[][..], &[("KM_NO_IDLE_DATA_PROPERTIES", "1"), ("KM_NO_IDLE_RULES", "1")][..]] {
        let sem = parse_sem(&run_km(&binary_body_forcing, &[], env));
        assert!(sem.consistent);
        assert!(entails_sub(&sem, "Probe", "B"), "binary forcing body rule must fire (kills M18)");
        let rsem = parse_sem(&run_km(&binary_body_forcing, &["--realize"], env));
        assert!(rsem.types.contains(&("b".into(), "B".into())));
    }

    // 2. Kills M20 (ignoring forcing `RuleAtom::Class` in rule head):
    //    Binary rule derives `DataMinCardinality(2 :d xsd:integer)` on `:b` while `:d`'s range is
    //    singleton `{"1"}`. Without value singletons, `:b` gets two copies of `"1"` and looks consistent!
    let binary_head_forcing = wrap(r#"
Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(DataProperty(:d))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
ClassAssertion(:A :a)
ObjectPropertyAssertion(:r :a :b)
DataPropertyRange(:d DataOneOf("1"^^xsd:integer "01"^^xsd:int))
DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y)) ClassAtom(:A Variable(:x))) Head(ClassAtom(DataMinCardinality(2 :d xsd:integer) Variable(:y))))
"#);
    for env in [&[][..], &[("KM_NO_IDLE_DATA_PROPERTIES", "1"), ("KM_NO_IDLE_RULES", "1")][..]] {
        let sem = parse_sem(&run_km(&binary_head_forcing, &[], env));
        assert!(!sem.consistent, "binary forcing head rule with singleton range must be inconsistent (kills M20)");
    }

    // Direct API check on `literal_profiles::distinct_data_successors_forced` (kills M18 & M20):
    // In full pipeline runs, complex rule `ClassAtom`s are lowered by rule passes before
    // `distinct_data_successors_forced` inspects `Axiom::Rule`; test its public polarity contract directly.
    {
        use kobayashi_marust::frontend::literal_profiles::distinct_data_successors_forced;
        use kobayashi_marust::frontend::syntax::{Axiom, Concept, Role, RuleAtom, RuleTerm};

        let at_most_1 = Concept::AtMost(1, Role::Name("d".into()), Box::new(Concept::Top));
        let at_least_2 = Concept::AtLeast(2, Role::Name("d".into()), Box::new(Concept::Top));
        let body_forcing = Axiom::Rule(
            vec![RuleAtom::Class(at_most_1.clone(), RuleTerm::Var("x".into()))],
            vec![RuleAtom::Class(Concept::Name("B".into()), RuleTerm::Var("x".into()))],
        );
        let body_non_forcing = Axiom::Rule(
            vec![RuleAtom::Class(at_least_2.clone(), RuleTerm::Var("x".into()))],
            vec![RuleAtom::Class(Concept::Name("B".into()), RuleTerm::Var("x".into()))],
        );
        let head_forcing = Axiom::Rule(
            vec![RuleAtom::Class(Concept::Name("A".into()), RuleTerm::Var("x".into()))],
            vec![RuleAtom::Class(at_least_2, RuleTerm::Var("x".into()))],
        );
        let head_non_forcing = Axiom::Rule(
            vec![RuleAtom::Class(Concept::Name("A".into()), RuleTerm::Var("x".into()))],
            vec![RuleAtom::Class(at_most_1, RuleTerm::Var("x".into()))],
        );
        assert!(
            distinct_data_successors_forced(&[&body_forcing]),
            "AtMost(1) in rule body (negative polarity) forces distinct data successors (kills M18)"
        );
        assert!(
            !distinct_data_successors_forced(&[&body_non_forcing]),
            "AtLeast(2) in rule body (negative polarity) does not force distinct data successors"
        );
        assert!(
            distinct_data_successors_forced(&[&head_forcing]),
            "AtLeast(2) in rule head (positive polarity) forces distinct data successors (kills M20)"
        );
        assert!(
            !distinct_data_successors_forced(&[&head_non_forcing]),
            "AtMost(1) in rule head (positive polarity) does not force distinct data successors"
        );
    }

    // 3. DataRule joining two individuals on equal values with different lexical forms (`1` vs `01`).
    let data_rule_join = wrap(r#"
Declaration(Class(:Matched)) Declaration(Class(:Probe))
Declaration(DataProperty(:d))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
DifferentIndividuals(:a :b)
DataPropertyAssertion(:d :a "1"^^xsd:integer)
DataPropertyAssertion(:d :b "01"^^xsd:int)
EquivalentClasses(:Probe ObjectOneOf(:a))
DLSafeRule(Body(DataPropertyAtom(:d Variable(:x) Variable(:v)) DataPropertyAtom(:d Variable(:y) Variable(:v)) DifferentIndividualsAtom(Variable(:x) Variable(:y))) Head(ClassAtom(:Matched Variable(:x))))
"#);
    let dsem = parse_sem(&run_km(&data_rule_join, &[], &[("KM_NO_IDLE_RULES", "1")]));
    assert!(dsem.consistent);
    assert!(entails_sub(&dsem, "Probe", "Matched"));
}

#[test]
fn idle_rules_before_rule_components_handles_idle_firing_and_inconsistent_sources() {
    // 1. Disconnected rule with inhabited + uninhabited body parts: proves idle without making Uninhab unsat.
    let idle = wrap(r#"
Declaration(Class(:Inhab)) Declaration(Class(:Uninhab)) Declaration(Class(:Boom)) Declaration(Class(:Probe))
Declaration(NamedIndividual(:a))
ClassAssertion(:Inhab :a)
EquivalentClasses(:Probe ObjectOneOf(:a))
DLSafeRule(Body(ClassAtom(:Inhab Variable(:x)) ClassAtom(:Uninhab Variable(:y))) Head(ClassAtom(:Boom Variable(:x))))
"#);
    let sem_idle = parse_sem(&run_km(&idle, &[], &[]));
    assert!(sem_idle.consistent);
    assert!(!sem_idle.unsat.contains("Uninhab"));
    assert!(!entails_sub(&sem_idle, "Probe", "Boom"));

    // 2. Disconnected rule where second part is inhabited via SubClassOf: MUST fire!
    let fires = wrap(r#"
Declaration(Class(:Inhab)) Declaration(Class(:Other)) Declaration(Class(:AlsoInhab)) Declaration(Class(:Boom)) Declaration(Class(:Probe))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
ClassAssertion(:Inhab :a)
ClassAssertion(:Other :b)
SubClassOf(:Other :AlsoInhab)
EquivalentClasses(:Probe ObjectOneOf(:a))
DLSafeRule(Body(ClassAtom(:Inhab Variable(:x)) ClassAtom(:AlsoInhab Variable(:y))) Head(ClassAtom(:Boom Variable(:x))))
"#);
    let sem_f = parse_sem(&run_km(&fires, &[], &[]));
    assert!(sem_f.consistent);
    assert!(entails_sub(&sem_f, "Probe", "Boom"));
    let rsem_f = parse_sem(&run_km(&fires, &["--realize"], &[]));
    assert!(rsem_f.types.contains(&("a".into(), "Boom".into())));

    // 3. Kills M19 (`evidence.classification.consistent` replaced by `true`):
    //    MUST be nominal-free (no `ObjectOneOf`) so `idle_rules::encode_with_tracked` runs before
    //    `rule_components`! Both disconnected body parts (`Inhab(?x)`, `AlsoInhab(?y)`) are inhabited,
    //    so `S` (forcing one body class empty on named individuals) is INCONSISTENT, while the real
    //    ontology is CONSISTENT! Under M19, orchestrate returns `S`'s `consistent = false`!
    let consistent_firing_kills_m19 = wrap(r#"
Declaration(Class(:Inhab)) Declaration(Class(:AlsoInhab)) Declaration(Class(:Harmless)) Declaration(Class(:Out))
Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
ClassAssertion(:Inhab :a)
ClassAssertion(:AlsoInhab :b)
SubClassOf(:Harmless :Out)
DLSafeRule(Body(ClassAtom(:Inhab Variable(:x)) ClassAtom(:AlsoInhab Variable(:y))) Head(ClassAtom(:Harmless Variable(:x))))
"#);
    let sem_m19 = parse_sem(&run_km(&consistent_firing_kills_m19, &[], &[]));
    assert!(sem_m19.consistent, "nominal-free consistent firing disconnected rule must stay consistent (kills M19)");
    assert!(entails_sub(&sem_m19, "Harmless", "Out"));

    let truly_incons = wrap(r#"
Declaration(Class(:Inhab)) Declaration(Class(:Uninhab)) Declaration(Class(:Boom))
Declaration(NamedIndividual(:a))
ClassAssertion(:Inhab :a)
SubClassOf(:Inhab owl:Nothing)
DLSafeRule(Body(ClassAtom(:Inhab Variable(:x)) ClassAtom(:Uninhab Variable(:y))) Head(ClassAtom(:Boom Variable(:x))))
"#);
    assert!(!parse_sem(&run_km(&truly_incons, &[], &[])).consistent);
}

// =========================================================================
// Claim 5: OF-style body built-in numeric comparison rules
// =========================================================================

#[test]
fn of_builtin_numeric_comparison_rules_fire_and_respect_boundaries_and_precision() {
    // Tests float-vs-long comparisons (as in OF R01..R04, R11..R23), NaN, -0.0, and f32/i64 boundary.
    let ofn = wrap(r#"
Declaration(Class(:Food)) Declaration(Class(:LowGI)) Declaration(Class(:MedGI))
Declaration(Class(:Eq30)) Declaration(Class(:BigPrec))
Declaration(Class(:PF1)) Declaration(Class(:PF2)) Declaration(Class(:PF3)) Declaration(Class(:PF4))
Declaration(DataProperty(:gi))
Declaration(NamedIndividual(:f1)) Declaration(NamedIndividual(:f2))
Declaration(NamedIndividual(:f3)) Declaration(NamedIndividual(:f4))
ClassAssertion(:Food :f1) DataPropertyAssertion(:gi :f1 "20.0"^^xsd:float)
ClassAssertion(:Food :f2) DataPropertyAssertion(:gi :f2 "30.0"^^xsd:float)
ClassAssertion(:Food :f3) DataPropertyAssertion(:gi :f3 "NaN"^^xsd:float)
ClassAssertion(:Food :f4) DataPropertyAssertion(:gi :f4 "16777216.0"^^xsd:float)
EquivalentClasses(:PF1 ObjectOneOf(:f1))
EquivalentClasses(:PF2 ObjectOneOf(:f2))
EquivalentClasses(:PF3 ObjectOneOf(:f3))
EquivalentClasses(:PF4 ObjectOneOf(:f4))
DLSafeRule(Body(ClassAtom(:Food Variable(:f)) DataPropertyAtom(:gi Variable(:f) Variable(:v)) BuiltInAtom(swrlb:lessThanOrEqual Variable(:v) "20"^^xsd:long)) Head(ClassAtom(:LowGI Variable(:f))))
DLSafeRule(Body(ClassAtom(:Food Variable(:f)) DataPropertyAtom(:gi Variable(:f) Variable(:v)) BuiltInAtom(swrlb:greaterThanOrEqual Variable(:v) "21"^^xsd:long) BuiltInAtom(swrlb:lessThanOrEqual Variable(:v) "55"^^xsd:long)) Head(ClassAtom(:MedGI Variable(:f))))
DLSafeRule(Body(ClassAtom(:Food Variable(:f)) DataPropertyAtom(:gi Variable(:f) Variable(:v)) BuiltInAtom(swrlb:equal Variable(:v) "30"^^xsd:long)) Head(ClassAtom(:Eq30 Variable(:f))))
DLSafeRule(Body(ClassAtom(:Food Variable(:f)) DataPropertyAtom(:gi Variable(:f) Variable(:v)) BuiltInAtom(swrlb:equal Variable(:v) "16777217"^^xsd:long)) Head(ClassAtom(:BigPrec Variable(:f))))
"#);
    let sem = parse_sem(&run_km(&ofn, &[], &[]));
    assert!(sem.consistent);
    assert!(entails_sub(&sem, "PF1", "LowGI"));
    assert!(!entails_sub(&sem, "PF1", "MedGI"));
    assert!(entails_sub(&sem, "PF2", "MedGI"));
    assert!(entails_sub(&sem, "PF2", "Eq30"));
    assert!(!entails_sub(&sem, "PF3", "LowGI"));
    assert!(!entails_sub(&sem, "PF3", "MedGI"));
    assert!(!entails_sub(&sem, "PF4", "BigPrec"), "16777216.0f32 != 16777217i64");

    let rsem = parse_sem(&run_km(&ofn, &["--realize"], &[]));
    assert!(rsem.types.contains(&("f1".into(), "LowGI".into())));
    assert!(rsem.types.contains(&("f2".into(), "MedGI".into())));
    assert!(rsem.types.contains(&("f2".into(), "Eq30".into())));
    assert!(!rsem.types.contains(&("f3".into(), "LowGI".into())));
    assert!(!rsem.types.contains(&("f4".into(), "BigPrec".into())));
}
