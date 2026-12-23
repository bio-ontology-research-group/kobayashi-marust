//! Regression tests for GitHub issue 13 Part A: exact OWL 2 data-range
//! simplification in strict mode, exact atomic-map extensions (derived strings,
//! binary types, dateTimeStamp, integer-subtype literals, comparable multi-range
//! data properties, finite-overlap evidence), and strict idle data properties.
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Answer = (bool, BTreeSet<(String, String)>, BTreeSet<String>);

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn short_name(raw: &str) -> String {
    let trimmed = raw.trim_start_matches('<').trim_end_matches('>');
    if let Some((_, local)) = trimmed.rsplit_once('#') {
        local.to_string()
    } else if let Some((_, local)) = trimmed.rsplit_once('/') {
        local.to_string()
    } else if let Some((_, local)) = trimmed.rsplit_once(':') {
        local.to_string()
    } else {
        trimmed.to_string()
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
    let edges: Vec<(String, String)> = value["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let arr = pair.as_array().unwrap();
            (
                short_name(arr[0].as_str().unwrap()),
                short_name(arr[1].as_str().unwrap()),
            )
        })
        .collect();
    (true, transitive_closure(&edges, &unsat), unsat)
}

fn run_km(
    ofn: &str,
    route: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
    cap: Duration,
) -> (Option<i32>, Option<serde_json::Value>, String, Duration) {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let input_path = tmp.join(format!("issue13_dt_{}_{}.ofn", std::process::id(), id));
    let out_path = tmp.join(format!("issue13_dt_{}_{}.json", std::process::id(), id));
    let err_path = tmp.join(format!("issue13_dt_{}_{}.err", std::process::id(), id));
    std::fs::write(&input_path, ofn).unwrap();

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1").env("KM_ROUTE", route);
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("classify");
    for &arg in extra_args {
        cmd.arg(arg);
    }
    cmd.arg(&input_path)
        .stdout(std::fs::File::create(&out_path).unwrap())
        .stderr(std::fs::File::create(&err_path).unwrap());

    let start = Instant::now();
    let mut child = cmd.spawn().expect("spawn km");
    let status = loop {
        if let Some(st) = child.try_wait().unwrap() {
            break Some(st);
        }
        if start.elapsed() >= cap {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let elapsed = start.elapsed();
    let stderr = std::fs::read_to_string(&err_path).unwrap_or_default();
    let parsed = if status.is_some_and(|s| s.success()) {
        std::fs::read_to_string(&out_path)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
    } else {
        None
    };
    let _ = std::fs::remove_file(&input_path);
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    (status.and_then(|s| s.code()), parsed, stderr, elapsed)
}

fn classify_strict_ok(ofn: &str, route: &str) -> Answer {
    let (code, val, err, _) = run_km(ofn, route, &[], &[], Duration::from_secs(30));
    assert_eq!(code, Some(0), "route={route} failed: {err}");
    normalise(&val.expect("valid json"))
}

const SIX_OFN: &str = r#"
Prefix(p:=<http://www.co-ode.org/ontologies/pizza/pizza.owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
Declaration(Class(p:CheeseTopping)) Declaration(Class(p:FishTopping)) Declaration(Class(p:FruitTopping))
Declaration(Class(p:HerbSpiceTopping)) Declaration(Class(p:InterestingPizza)) Declaration(Class(p:MeatTopping))
Declaration(Class(p:NutTopping)) Declaration(Class(p:Pizza)) Declaration(Class(p:PizzaTopping))
Declaration(Class(p:SauceTopping)) Declaration(Class(p:VegetableTopping)) Declaration(Class(p:VegetarianPizza))
Declaration(Class(p:VegetarianPizzaEquivalent1)) Declaration(Class(p:VegetarianPizzaEquivalent2))
Declaration(Class(p:VegetarianTopping)) Declaration(ObjectProperty(p:hasTopping))
Declaration(Class(<https://w3id.org/sulo/TimeInstant>)) Declaration(DataProperty(<https://w3id.org/sulo/hasValue>))
EquivalentClasses(p:InterestingPizza ObjectIntersectionOf(p:Pizza ObjectMinCardinality(3 p:hasTopping)))
EquivalentClasses(p:VegetarianPizza ObjectIntersectionOf(p:Pizza ObjectComplementOf(ObjectSomeValuesFrom(p:hasTopping p:FishTopping)) ObjectComplementOf(ObjectSomeValuesFrom(p:hasTopping p:MeatTopping))))
EquivalentClasses(p:VegetarianPizzaEquivalent1 ObjectIntersectionOf(p:Pizza ObjectAllValuesFrom(p:hasTopping p:VegetarianTopping)))
EquivalentClasses(p:VegetarianPizzaEquivalent2 ObjectIntersectionOf(p:Pizza ObjectAllValuesFrom(p:hasTopping ObjectUnionOf(p:CheeseTopping p:FruitTopping p:HerbSpiceTopping p:NutTopping p:SauceTopping p:VegetableTopping))))
EquivalentClasses(p:VegetarianTopping ObjectIntersectionOf(p:PizzaTopping ObjectUnionOf(p:CheeseTopping p:FruitTopping p:HerbSpiceTopping p:NutTopping p:SauceTopping p:VegetableTopping)))
SubClassOf(<https://w3id.org/sulo/TimeInstant> DataAllValuesFrom(<https://w3id.org/sulo/hasValue> DataUnionOf(xsd:dateTime xsd:dateTimeStamp)))
)
"#;

fn expected_six_subs() -> BTreeSet<(String, String)> {
    [
        ("InterestingPizza", "Pizza"),
        ("VegetarianPizza", "Pizza"),
        ("VegetarianPizzaEquivalent1", "Pizza"),
        ("VegetarianPizzaEquivalent1", "VegetarianPizzaEquivalent2"),
        ("VegetarianPizzaEquivalent2", "Pizza"),
        ("VegetarianTopping", "PizzaTopping"),
    ]
    .into_iter()
    .map(|(a, b)| (a.to_string(), b.to_string()))
    .collect()
}

#[test]
fn six_axioms_strict_ht_bridge_and_lenient_match_hermit_fast() {
    // 1. Strict auto.
    let (code, val, err, elapsed) = run_km(SIX_OFN, "auto", &[], &[], Duration::from_secs(15));
    assert_eq!(code, Some(0), "strict auto failed: {err}");
    assert_eq!(
        normalise(&val.unwrap()),
        (true, expected_six_subs(), BTreeSet::new())
    );
    assert!(elapsed < Duration::from_secs(5), "strict auto too slow: {elapsed:?}");

    // 2. Strict ht_bridge WITH idle data property removal disabled (proves Part A
    //    exact data-range simplification alone admits the HT datatype gate!).
    let (code, val, err, elapsed) = run_km(
        SIX_OFN,
        "ht_bridge",
        &[],
        &[("KM_NO_IDLE_DATA_PROPERTIES", "1")],
        Duration::from_secs(15),
    );
    assert_eq!(code, Some(0), "strict ht_bridge (no idle dp) failed: {err}");
    assert_eq!(
        normalise(&val.unwrap()),
        (true, expected_six_subs(), BTreeSet::new())
    );
    assert!(elapsed < Duration::from_secs(5), "strict ht_bridge too slow: {elapsed:?}");

    // 3. Lenient auto.
    let (code, val, err, _) = run_km(SIX_OFN, "auto", &["--lenient"], &[], Duration::from_secs(15));
    assert_eq!(code, Some(0), "lenient auto failed: {err}");
    assert_eq!(
        normalise(&val.unwrap()),
        (true, expected_six_subs(), BTreeSet::new())
    );
}

#[test]
fn exact_lattice_simplifications_agree_across_ht_and_cb() {
    let ofn = r#"
Prefix(:=<http://example.org/dt#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(
  Declaration(DataProperty(:p))
  FunctionalDataProperty(:p)
  Declaration(Class(:BadDateTimeUnion))
  Declaration(Class(:OkDateTimeUnion))
  Declaration(Class(:BadFloatDoubleInter))
  Declaration(Class(:BadFloatDecimalInter))
  Declaration(Class(:BadHexBase64Inter))
  Declaration(Class(:BadDateTimeStampLit))
  Declaration(Class(:OkDateTimeStampLit))
  Declaration(Class(:OkDoubleComp))
  Declaration(Class(:BadNestedUnion))
  Declaration(Class(:OkIntUnion))
  Declaration(Class(:BadBoolDiff))
  Declaration(Class(:OkBoolDiff))

  # DataUnionOf(dateTime dateTimeStamp) = dateTime: clashes with string, accepts dateTime.
  SubClassOf(:BadDateTimeUnion DataAllValuesFrom(:p DataUnionOf(xsd:dateTime xsd:dateTimeStamp)))
  SubClassOf(:BadDateTimeUnion DataSomeValuesFrom(:p xsd:string))
  SubClassOf(:OkDateTimeUnion DataAllValuesFrom(:p DataUnionOf(xsd:dateTime xsd:dateTimeStamp)))
  SubClassOf(:OkDateTimeUnion DataSomeValuesFrom(:p xsd:dateTime))

  # Disjoint OWL 2 families: float ∩ double = ∅, float ∩ decimal = ∅, hexBinary ∩ base64Binary = ∅.
  SubClassOf(:BadFloatDoubleInter DataSomeValuesFrom(:p DataIntersectionOf(xsd:float xsd:double)))
  SubClassOf(:BadFloatDecimalInter DataSomeValuesFrom(:p DataIntersectionOf(xsd:float xsd:decimal)))
  SubClassOf(:BadHexBase64Inter DataSomeValuesFrom(:p DataIntersectionOf(xsd:hexBinary xsd:base64Binary)))

  # dateTimeStamp requires timezone; untimezoned dateTime literal clashes!
  SubClassOf(:BadDateTimeStampLit DataAllValuesFrom(:p DataIntersectionOf(xsd:dateTime xsd:dateTimeStamp)))
  SubClassOf(:BadDateTimeStampLit DataHasValue(:p "2020-01-01T00:00:00"^^xsd:dateTime))
  SubClassOf(:OkDateTimeStampLit DataAllValuesFrom(:p DataIntersectionOf(xsd:dateTime xsd:dateTimeStamp)))
  SubClassOf(:OkDateTimeStampLit DataHasValue(:p "2020-01-01T00:00:00Z"^^xsd:dateTime))

  # Double complement & nested/duplicate unions.
  SubClassOf(:OkDoubleComp DataSomeValuesFrom(:p DataComplementOf(DataComplementOf(xsd:integer))))
  SubClassOf(:BadNestedUnion DataAllValuesFrom(:p DataUnionOf(DataUnionOf(xsd:byte xsd:short) xsd:int xsd:long xsd:integer)))
  SubClassOf(:BadNestedUnion DataSomeValuesFrom(:p xsd:string))
  SubClassOf(:OkIntUnion DataAllValuesFrom(:p DataUnionOf(xsd:nonNegativeInteger xsd:negativeInteger)))
  SubClassOf(:OkIntUnion DataHasValue(:p "-42"^^xsd:long))

  # boolean ∩ ¬{true} = {false}.
  SubClassOf(:BadBoolDiff DataAllValuesFrom(:p DataIntersectionOf(xsd:boolean DataComplementOf(DataOneOf("true"^^xsd:boolean)))))
  SubClassOf(:BadBoolDiff DataHasValue(:p "true"^^xsd:boolean))
  SubClassOf(:OkBoolDiff DataAllValuesFrom(:p DataIntersectionOf(xsd:boolean DataComplementOf(DataOneOf("true"^^xsd:boolean)))))
  SubClassOf(:OkBoolDiff DataHasValue(:p "false"^^xsd:boolean))
)
"#;
    let ht = classify_strict_ok(ofn, "ht_bridge");
    let cb = classify_strict_ok(ofn, "cb_plain1");
    assert_eq!(ht, cb, "ht_bridge and cb_plain1 must agree");
    let expected_unsat: BTreeSet<String> = [
        "BadDateTimeUnion",
        "BadFloatDoubleInter",
        "BadFloatDecimalInter",
        "BadHexBase64Inter",
        "BadDateTimeStampLit",
        "BadNestedUnion",
        "BadBoolDiff",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    assert!(ht.0);
    assert_eq!(ht.2, expected_unsat);
}

#[test]
fn corpus_patterns_derived_strings_binary_int_literals_intervals_and_multirange() {
    let ofn = r#"
Prefix(:=<http://example.org/corp#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:pLang))
  Declaration(DataProperty(:pHex))
  Declaration(DataProperty(:pInt))
  Declaration(DataProperty(:pAdher))
  Declaration(DataProperty(:pMulti))
  FunctionalDataProperty(:pLang)
  FunctionalDataProperty(:pHex)
  FunctionalDataProperty(:pAdher)

  # Derived strings (19 real ontologies: language, Name, NMTOKEN).
  Declaration(Class(:BadLang))
  Declaration(Class(:OkLang))
  SubClassOf(:BadLang DataAllValuesFrom(:pLang xsd:language))
  SubClassOf(:BadLang DataHasValue(:pLang "not a lang"^^xsd:string))
  SubClassOf(:OkLang DataAllValuesFrom(:pLang xsd:language))
  SubClassOf(:OkLang DataHasValue(:pLang "en-US"^^xsd:string))

  # hexBinary vs base64Binary (ISO-15926-2_2003, ECP).
  DataPropertyRange(:pHex xsd:hexBinary)
  Declaration(Class(:BadBin))
  Declaration(Class(:OkBin))
  SubClassOf(:BadBin DataSomeValuesFrom(:pHex xsd:base64Binary))
  SubClassOf(:OkBin DataSomeValuesFrom(:pHex xsd:hexBinary))

  # Integer subtype literals (ore_ont_14588: long, ICPS: unsignedInt).
  FunctionalDataProperty(:pInt)
  Declaration(Class(:OkLong))
  Declaration(Class(:BadNegLong))
  SubClassOf(:OkLong DataAllValuesFrom(:pInt xsd:unsignedInt))
  SubClassOf(:OkLong DataHasValue(:pInt "800"^^xsd:long))
  SubClassOf(:BadNegLong DataAllValuesFrom(:pInt xsd:unsignedInt))
  SubClassOf(:BadNegLong DataHasValue(:pInt "-1"^^xsd:long))

  # ADHER_INTCARE interval minus half-line: [5, ∞) ∩ ¬(6, ∞) = [5, 6].
  Declaration(Class(:OkAdher))
  Declaration(Class(:BadAdher))
  SubClassOf(:OkAdher DataAllValuesFrom(:pAdher DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "6"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:integer))))
  SubClassOf(:OkAdher DataHasValue(:pAdher "6"^^xsd:unsignedInt))
  SubClassOf(:BadAdher DataAllValuesFrom(:pAdher DataIntersectionOf(DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "6"^^xsd:integer)) DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:integer))))
  SubClassOf(:BadAdher DataHasValue(:pAdher "7"^^xsd:integer))

  # HEIO comparable multi-range: integer + int[0, 36].
  DataPropertyRange(:pMulti xsd:integer)
  DataPropertyRange(:pMulti DatatypeRestriction(xsd:int xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "36"^^xsd:integer))
  Declaration(Class(:OkMulti))
  SubClassOf(:OkMulti DataHasValue(:pMulti "20"^^xsd:integer))
)
"#;
    let ht = classify_strict_ok(ofn, "ht_bridge");
    let cb = classify_strict_ok(ofn, "cb_plain1");
    assert_eq!(ht, cb, "ht_bridge and cb_plain1 must agree");
    let expected_unsat: BTreeSet<String> = ["BadLang", "BadBin", "BadNegLong", "BadAdher"]
        .into_iter()
        .map(String::from)
        .collect();
    assert!(ht.0);
    assert_eq!(ht.2, expected_unsat);

    // ore_ont_12948 pattern: unsignedLong + DataOneOf(-90, 0, 90, 180) partial overlap.
    let ofn_orient = r#"
Prefix(:=<http://example.org/orient#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:pSize))
  Declaration(DataProperty(:pOrient))
  DataPropertyRange(:pSize xsd:unsignedLong)
  DataPropertyRange(:pOrient DataOneOf("-90"^^xsd:int "0"^^xsd:int "180"^^xsd:int "90"^^xsd:int))
  Declaration(Class(:OkOrient))
  Declaration(Class(:BadOrient))
  SubClassOf(:OkOrient DataSomeValuesFrom(:pSize xsd:unsignedLong))
  SubClassOf(:OkOrient DataSomeValuesFrom(:pOrient DataOneOf("-90"^^xsd:int "0"^^xsd:int "180"^^xsd:int "90"^^xsd:int)))
  SubClassOf(:BadOrient DataSomeValuesFrom(:pOrient xsd:string))
)
"#;
    let ht_o = classify_strict_ok(ofn_orient, "ht_bridge");
    let cb_o = classify_strict_ok(ofn_orient, "cb_plain1");
    assert_eq!(ht_o, cb_o, "ore_ont_12948 pattern: ht_bridge and cb_plain1 must agree");
    assert!(ht_o.0);
    assert_eq!(
        ht_o.2,
        ["BadOrient"].into_iter().map(String::from).collect::<BTreeSet<_>>()
    );

    // Out-of-enumeration literal against global DataPropertyRange: solved cleanly on auto & CB.
    let ofn_orient_lit = r#"
Prefix(:=<http://example.org/orientlit#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:pOrient))
  DataPropertyRange(:pOrient DataOneOf("-90"^^xsd:int "0"^^xsd:int "180"^^xsd:int "90"^^xsd:int))
  Declaration(Class(:BadLit))
  SubClassOf(:BadLit DataHasValue(:pOrient "45"^^xsd:int))
)
"#;
    let auto_l = classify_strict_ok(ofn_orient_lit, "auto");
    let cb_l = classify_strict_ok(ofn_orient_lit, "cb_plain1");
    assert_eq!(auto_l, cb_l);
    assert!(auto_l.0);
    assert_eq!(
        auto_l.2,
        ["BadLit"].into_iter().map(String::from).collect::<BTreeSet<_>>()
    );
}

#[test]
fn decimal_minus_integer_is_sound_and_unsupported_pattern_fails_closed() {
    // Soundness check: `decimal[>=5] ∩ ¬integer[>6]` still contains `7.5`!
    let ofn_dec = r#"
Prefix(:=<http://example.org/dec#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:p))
  FunctionalDataProperty(:p)
  Declaration(Class(:OkFrac))
  Declaration(Class(:BadInt))
  SubClassOf(:OkFrac DataAllValuesFrom(:p DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minInclusive "5"^^xsd:decimal) DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "6"^^xsd:integer)))))
  SubClassOf(:OkFrac DataHasValue(:p "7.5"^^xsd:decimal))
  SubClassOf(:BadInt DataAllValuesFrom(:p DataIntersectionOf(DatatypeRestriction(xsd:decimal xsd:minInclusive "5"^^xsd:decimal) DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "6"^^xsd:integer)))))
  SubClassOf(:BadInt DataHasValue(:p "7"^^xsd:integer))
)
"#;
    let ans = classify_strict_ok(ofn_dec, "auto");
    assert!(ans.0);
    assert!(!ans.2.contains("OkFrac"), "7.5 lies in decimal[>=5] \\ integer[>6]");
    assert!(ans.2.contains("BadInt"), "7 does not lie in decimal[>=5] \\ integer[>6]");

    // Certified xsd:string regex pattern now runs on `ht_bridge` matching `cb_plain1`.
    let ofn_pat = r#"
Prefix(:=<http://example.org/pat#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:p))
  Declaration(Class(:A))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "[0-9]{4}")))
)
"#;
    assert_eq!(
        classify_strict_ok(ofn_pat, "ht_bridge"),
        classify_strict_ok(ofn_pat, "cb_plain1")
    );

    // Fail-closed check: unsupported non-xsd:string regex pattern MUST still decline on `ht_bridge`.
    let ofn_unsupported_pat = r#"
Prefix(:=<http://example.org/pat#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:p))
  Declaration(Class(:A))
  SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:token xsd:pattern "[0-9]{4}")))
)
"#;
    let (code, _, err, _) = run_km(ofn_unsupported_pat, "ht_bridge", &[], &[], Duration::from_secs(15));
    assert_eq!(code, Some(3), "unsupported token pattern facet must fail closed on ht_bridge: {err}");

    // MINOR-01: `DataOneOf` deduplication must be invariant under literal order
    // so forced `ht_bridge` admits both `("en"^^xsd:string "en"^^xsd:language)`
    // and `("en"^^xsd:language "en"^^xsd:string)`.
    for pair in [
        r#""en"^^xsd:string "en"^^xsd:language"#,
        r#""en"^^xsd:language "en"^^xsd:string"#,
    ] {
        let ofn_order = format!(
            r#"
Prefix(:=<http://example.org/m01#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:p))
  Declaration(Class(:A))
  FunctionalDataProperty(:p)
  SubClassOf(:A DataSomeValuesFrom(:p DataOneOf({pair})))
  SubClassOf(:A DataHasValue(:p "fr"^^xsd:string))
)
"#
        );
        for route in ["auto", "ht_bridge"] {
            let ans = classify_strict_ok(&ofn_order, route);
            assert!(ans.0, "pair={pair} route={route}");
            assert!(
                ans.2.contains("A"),
                "A must be unsatisfiable for pair={pair} route={route}"
            );
        }
    }
}

/// Kills M4A: verifies that `idle_data_properties::encode_vacuous` removes a
/// vacuous `SubClassOf(:A DataAllValuesFrom(:p pattern))` axiom on an idle
/// data property end-to-end on the `auto` schedule.
#[test]
fn idle_vacuous_data_all_values_from_pattern_runs_on_auto() {
    let ofn_idle_pat = r#"
Prefix(:=<http://example.org/idle#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:p))
  Declaration(Class(:A))
  Declaration(Class(:B))
  SubClassOf(:A :B)
  SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern "[0-9]{4}")))
)
"#;
    let (code, val, stderr, _) = run_km(
        ofn_idle_pat,
        "auto",
        &[],
        &[("KM_TIMING", "1")],
        Duration::from_secs(15),
    );
    assert_eq!(code, Some(0), "auto failed on vacuous idle pattern: {stderr}");
    assert!(
        stderr.contains("idle data properties removed"),
        "auto must invoke encode_vacuous on vacuous idle property: {stderr}"
    );
    let ans_auto = normalise(&val.expect("valid json"));
    assert!(ans_auto.0);
    assert!(ans_auto.1.contains(&("A".to_string(), "B".to_string())));
    assert!(ans_auto.2.is_empty());
}

/// Kills M2D: an active data property with two incomparable overlapping global
/// ranges (`integer[0, 10]` and `integer[5, 15]`) MUST decline (`rc=3`) on
/// forced `ht_bridge` via the multi-range soundness gate, while `auto` solves
/// it cleanly.
#[test]
fn incomparable_overlapping_multi_range_declines_on_ht_bridge() {
    let ofn_incomp_multi = r#"
Prefix(:=<http://example.org/m2d#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(
  Declaration(DataProperty(:p))
  Declaration(Class(:A))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "0"^^xsd:integer xsd:maxInclusive "10"^^xsd:integer))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:integer xsd:maxInclusive "15"^^xsd:integer))
  SubClassOf(:A DataHasValue(:p "7"^^xsd:integer))
)
"#;
    let (code, _, err, _) = run_km(ofn_incomp_multi, "ht_bridge", &[], &[], Duration::from_secs(15));
    assert_eq!(
        code,
        Some(3),
        "incomparable multi-range on one data role must fail closed on ht_bridge: {err}"
    );
    assert!(
        err.contains("one data role has multiple atomic ranges"),
        "unexpected ht_bridge defer reason: {err}"
    );
    let ans_multi = classify_strict_ok(ofn_incomp_multi, "auto");
    assert!(ans_multi.0);
    assert!(ans_multi.2.is_empty());
}
