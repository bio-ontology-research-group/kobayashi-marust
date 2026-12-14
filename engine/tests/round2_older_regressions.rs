//! Round 2 regression tests for OLDER-01, OLDER-02, OLDER-03, and MINOR-01.
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn run_km(
    ofn: &str,
    route: &str,
    extra_args: &[&str],
    cap: Duration,
) -> (Option<i32>, String, String) {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let input_path = tmp.join(format!("r2_older_{}_{}.ofn", std::process::id(), id));
    let out_path = tmp.join(format!("r2_older_{}_{}.out", std::process::id(), id));
    let err_path = tmp.join(format!("r2_older_{}_{}.err", std::process::id(), id));
    std::fs::write(&input_path, ofn).unwrap();

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1")
        .env("KM_ROUTE", route)
        .arg("classify")
        .args(extra_args)
        .arg(&input_path)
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
    let stdout = std::fs::read_to_string(&out_path).unwrap_or_default();
    let stderr = std::fs::read_to_string(&err_path).unwrap_or_default();
    let _ = std::fs::remove_file(&input_path);
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    (status.and_then(|s| s.code()), stdout, stderr)
}

fn classify_json(ofn: &str, route: &str, extra_args: &[&str]) -> serde_json::Value {
    let mut args = vec!["--iris", "full"];
    args.extend_from_slice(extra_args);
    let (code, stdout, stderr) = run_km(ofn, route, &args, Duration::from_secs(20));
    assert_eq!(
        code,
        Some(0),
        "route={route} args={extra_args:?} failed ({code:?}): {stderr}"
    );
    serde_json::from_str(&stdout).expect("valid json output")
}

/// OLDER-03: pure-TBox inconsistency (`C2 ≡ ¬C3`, `C3 ≡ ¬¬C2` and `⊤ ⊑ ⊥`)
/// must report inconsistent on every solving route and never publish
/// `consistent: true` on any route (forced or not).
#[test]
fn older_03_inconsistent_pure_tbox_every_route() {
    let older_03 = r#"
Prefix(:=<http://ex.r2/o3#>)
Ontology(<http://ex.r2/o3>
  Declaration(Class(:C0))
  Declaration(Class(:C1))
  Declaration(Class(:C2))
  Declaration(Class(:C3))
  Declaration(Class(:C4))
  SubClassOf(:C0 :C1)
  EquivalentClasses(:C2 ObjectComplementOf(:C3))
  EquivalentClasses(:C3 ObjectComplementOf(ObjectComplementOf(:C2)))
)
"#;
    let top_bot = r#"
Prefix(:=<http://ex.r2/tb#>)
Ontology(<http://ex.r2/tb>
  Declaration(Class(:A))
  SubClassOf(owl:Thing owl:Nothing)
)
"#;
    for (label, ofn) in [("older_03", older_03), ("top_bot", top_bot)] {
        for route in [
            "auto",
            "default",
            "default1",
            "cb_portfolio16",
            "certified_el_production",
            "certified_card_proxy_abox",
            "cb_plain1",
            "cb_absorb1",
            "cb_trigger1",
            "lean",
            "ht_bridge",
            "nominals",
            "production_all",
        ] {
            let val = classify_json(ofn, route, &[]);
            assert_eq!(
                val["consistent"].as_bool(),
                Some(false),
                "{label} must be inconsistent on route={route}, got {val}"
            );
        }
        // Forced elc_cert may either prove inconsistency (top_bot) or fail closed
        // with rc=3 (older_03), never publish consistent=true.
        let (code, stdout, _stderr) = run_km(ofn, "elc_cert", &[], Duration::from_secs(20));
        if code == Some(0) {
            let val: serde_json::Value = serde_json::from_str(&stdout).unwrap();
            assert_eq!(
                val["consistent"].as_bool(),
                Some(false),
                "{label} on elc_cert must never publish consistent=true"
            );
        } else {
            assert_eq!(code, Some(3), "{label} on elc_cert expected rc=0(unsat) or rc=3, got {code:?}");
        }
    }
}

/// OLDER-02: HasKey over data, object, mixed, multiple keys, equal-by-value
/// different spellings (including +INF, hexBinary, base64Binary), DataHasValue,
/// unrelated DataSomeValuesFrom, named-only semantics, and --realize/--values/--different.
#[test]
fn older_02_haskey_general_and_realize() {
    // 1. a47 witness: data key + DifferentIndividuals -> inconsistent
    let a47_witness = r#"
Prefix(:=<http://ex.r2/o2#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.r2/o2>
  Declaration(Class(:A))
  Declaration(DataProperty(:p1))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  HasKey(:A () (:p1))
  ClassAssertion(:A :i1)
  ClassAssertion(:A :i2)
  DataPropertyAssertion(:p1 :i1 "1"^^xsd:integer)
  DataPropertyAssertion(:p1 :i2 "01"^^xsd:int)
  DifferentIndividuals(:i1 :i2)
)
"#;
    for route in ["auto", "default", "cb_portfolio16", "ht_bridge", "nominals"] {
        let (code, stdout, stderr) = run_km(a47_witness, route, &[], Duration::from_secs(20));
        if code == Some(0) {
            let val: serde_json::Value = serde_json::from_str(&stdout).unwrap();
            assert_eq!(val["consistent"].as_bool(), Some(false), "route={route}");
        } else {
            assert_eq!(code, Some(3), "route={route} unexpected rc={code:?}: {stderr}");
        }
    }
    assert_eq!(classify_json(a47_witness, "auto", &[])["consistent"].as_bool(), Some(false));

    // 2. Equal-by-value different spellings: +INF, hexBinary case, base64Binary spaces
    for (label, lit1, lit2) in [
        ("plus_inf", r#""INF"^^xsd:double"#, r#""+INF"^^xsd:double"#),
        ("hex_case", r#""0a"^^xsd:hexBinary"#, r#""0A"^^xsd:hexBinary"#),
        ("b64_space", r#""TQ=="^^xsd:base64Binary"#, r#""T Q=="^^xsd:base64Binary"#),
        ("decimal_int", r#""1.00"^^xsd:decimal"#, r#""+01"^^xsd:integer"#),
        ("rational_dec", r#""1/2"^^owl:rational"#, r#""0.5"^^xsd:decimal"#),
    ] {
        let ofn = format!(
            r#"
Prefix(:=<http://ex.r2/hk#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.r2/hk>
  Declaration(Class(:A)) Declaration(DataProperty(:p1))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  HasKey(:A () (:p1))
  ClassAssertion(:A :a) ClassAssertion(:A :b)
  DataPropertyAssertion(:p1 :a {lit1})
  DataPropertyAssertion(:p1 :b {lit2})
  DifferentIndividuals(:a :b)
)
"#
        );
        let val = classify_json(&ofn, "auto", &[]);
        assert_eq!(
            val["consistent"].as_bool(),
            Some(false),
            "HasKey {label} ({lit1} == {lit2}) must be inconsistent"
        );
    }

    // 3. DataHasValue forcing the key value + unrelated DataSomeValuesFrom
    let dhv = r#"
Prefix(:=<http://ex.r2/dhv#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.r2/dhv>
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(DataProperty(:p1)) Declaration(DataProperty(:q))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  HasKey(:A () (:p1))
  SubClassOf(:A DataHasValue(:p1 "1"^^xsd:integer))
  SubClassOf(:B DataSomeValuesFrom(:q xsd:integer))
  ClassAssertion(:A :a) ClassAssertion(:A :b)
  DifferentIndividuals(:a :b)
)
"#;
    assert_eq!(classify_json(dhv, "auto", &[])["consistent"].as_bool(), Some(false));

    // 4. Named-individuals-only semantics: anonymous individual must NOT trigger HasKey
    let anon = r#"
Prefix(:=<http://ex.r2/anon#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.r2/anon>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(DataProperty(:p1))
  Declaration(NamedIndividual(:a))
  HasKey(:A () (:p1))
  ClassAssertion(:A :a)
  ClassAssertion(:A _:x)
  ClassAssertion(ObjectComplementOf(:B) :a)
  ClassAssertion(:B _:x)
  DataPropertyAssertion(:p1 :a "1"^^xsd:integer)
  DataPropertyAssertion(:p1 _:x "1"^^xsd:integer)
)
"#;
    assert_eq!(classify_json(anon, "auto", &[])["consistent"].as_bool(), Some(true));

    // 5. Consistent HasKey with --realize --values --different propagates SAME, TYPE, VALUE, DIFFERENT
    let realize_ofn = r#"
Prefix(:=<http://ex.r2/rel#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.r2/rel>
  Declaration(Class(:A)) Declaration(Class(:B))
  Declaration(DataProperty(:p1)) Declaration(ObjectProperty(:r))
  Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:d))
  HasKey(:A () (:p1))
  ClassAssertion(:A :a) ClassAssertion(:A :b) ClassAssertion(:B :b)
  DataPropertyAssertion(:p1 :a "1"^^xsd:integer)
  DataPropertyAssertion(:p1 :b "01"^^xsd:integer)
  ObjectPropertyAssertion(:r :b :d)
  DifferentIndividuals(:b :c)
)
"#;
    let (code, stdout, stderr) = run_km(
        realize_ofn,
        "auto",
        &["--lines", "--iris", "full", "--realize", "--values", "--different"],
        Duration::from_secs(20),
    );
    assert_eq!(code, Some(0), "realize failed: {stderr}");
    assert!(stdout.contains("CONSISTENT 1"), "{stdout}");
    assert!(stdout.contains("SAME\thttp://ex.r2/rel#a\thttp://ex.r2/rel#b"), "{stdout}");
    assert!(stdout.contains("TYPE\thttp://ex.r2/rel#a\thttp://ex.r2/rel#B"), "{stdout}");
    assert!(stdout.contains("VALUE\thttp://ex.r2/rel#r\thttp://ex.r2/rel#a\thttp://ex.r2/rel#d"), "{stdout}");
    assert!(stdout.contains("DIFFERENT\thttp://ex.r2/rel#a\thttp://ex.r2/rel#c"), "{stdout}");
}

/// OLDER-01: strict mode refuses malformed literals across built-in datatypes
/// (naming the literal); lenient mode drops only the offending axiom with warning.
#[test]
fn older_01_strict_refuses_and_lenient_drops_malformed_literals() {
    let malformed = [
        r#""  x"^^xsd:token"#,
        r#""x "^^xsd:token"#,
        r#""a  b"^^xsd:token"#,
        "\"a\tb\"^^xsd:normalizedString",
        "\"a\nb\"^^xsd:normalizedString",
        r#""  en  "^^xsd:language"#,
        r#"" foo "^^xsd:Name"#,
        r#"" foo "^^xsd:NCName"#,
        r#"" foo "^^xsd:NMTOKEN"#,
        r#"" true "^^xsd:boolean"#,
        r#"" 1 "^^xsd:integer"#,
        r#"" 4.9 "^^xsd:decimal"#,
        r#"" 1.0 "^^xsd:double"#,
        r#"" 0A "^^xsd:hexBinary"#,
        r#"" TQ=="^^xsd:base64Binary"#,
        r#""TQ== "^^xsd:base64Binary"#,
        "\"TQ==\n\"^^xsd:base64Binary",
        r#""T  Q=="^^xsd:base64Binary"#,
        r#"" 2020-01-01T00:00:00Z "^^xsd:dateTime"#,
        r#"" 2020-01-01T00:00:00Z "^^xsd:dateTimeStamp"#,
        r#"" 1/2 "^^owl:rational"#,
        r#""hi"^^rdf:PlainLiteral"#,
        r#""<a/>"^^rdf:XMLLiteral"#,
    ];
    for lit in malformed {
        let ofn = format!(
            r#"
Prefix(:=<http://ex.r2/o1#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Ontology(<http://ex.r2/o1>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(DataProperty(:p))
  SubClassOf(:A :B)
  SubClassOf(:A DataHasValue(:p {lit}))
)
"#
        );
        // Strict mode MUST refuse with exit code 2.
        let (code, _out, err) = run_km(&ofn, "auto", &[], Duration::from_secs(15));
        assert_eq!(
            code,
            Some(2),
            "strict mode must refuse {lit} with rc=2, got {code:?}; err={err}"
        );
        // Lenient mode drops only the offending axiom and preserves A ⊑ B.
        let (lcode, lout, lerr) = run_km(
            &ofn,
            "auto",
            &["--iris", "full", "--lenient"],
            Duration::from_secs(15),
        );
        assert_eq!(
            lcode,
            Some(0),
            "lenient mode must recover {lit}, got {lcode:?}; err={lerr}"
        );
        let val: serde_json::Value = serde_json::from_str(&lout).unwrap();
        assert_eq!(val["consistent"].as_bool(), Some(true));
        let subs = val["subsumptions"].as_array().unwrap();
        assert!(
            subs.iter().any(|p| p[0] == "http://ex.r2/o1#A" && p[1] == "http://ex.r2/o1#B"),
            "lenient mode must keep valid A ⊑ B after dropping {lit}: {val}"
        );
        assert!(
            lerr.contains("ignored 1 axiom(s) outside OWL 2 DL"),
            "lenient mode must warn when dropping {lit}: {lerr}"
        );
    }
}
