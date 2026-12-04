//! Regression for issue #9. `r` is functional and inverse functional, every
//! `A` has an `r`-edge to the nominal `a`, and `r(a, a)` holds, so every `A`
//! is `a`. A `C` has an `r`-predecessor in `A`, which is `a`; functionality
//! of `r` at `a` makes the `C` equal to `a`. Hence `C <= A`, and likewise
//! `C <= D`. An unreleased build before v1.9.0 missed `C <= A`.
use std::process::Command;

const ONTOLOGY: &str = "Prefix(:=<http://ex.org/>)
Ontology(<http://ex.org/O8>
Declaration(Class(:A)) Declaration(Class(:C)) Declaration(Class(:D))
Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a))
FunctionalObjectProperty(:r)
InverseFunctionalObjectProperty(:r)
SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
SubClassOf(:C ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:r) :A) ObjectSomeValuesFrom(ObjectInverseOf(:r) :D)))
ObjectPropertyAssertion(:r :a :a)
)
";

fn classify(benchmark_env: bool) -> serde_json::Value {
    let dir = std::env::temp_dir().join(format!("km-issue9-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("o8.ofn");
    std::fs::write(&path, ONTOLOGY).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.arg("classify").arg("--iris").arg("full").arg(&path);
    if benchmark_env {
        command
            .env("KM_ROUTE", "auto")
            .env("KM_THREADS", "1")
            .env("KM_HT_DDB", "1")
            .env("KM_HT_NATIVE_FULL", "1")
            .env("KM_CACHE_CONFORMANCE", "1")
            .env("KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE", "1")
            .env("KM_FAST_IRI_GRAMMAR", "1");
    }
    let result = command.output().expect("run km classify");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    serde_json::from_slice(&result.stdout).unwrap()
}

fn check(value: &serde_json::Value) {
    assert_eq!(value["consistent"], true);
    assert_eq!(value["unsatisfiable"].as_array().unwrap().len(), 0);
    let subs: Vec<(String, String)> = value["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| (p[0].as_str().unwrap().to_string(), p[1].as_str().unwrap().to_string()))
        .collect();
    for sup in ["http://ex.org/A", "http://ex.org/D"] {
        assert!(
            subs.contains(&("http://ex.org/C".to_string(), sup.to_string())),
            "missing C <= {sup}: {subs:?}"
        );
    }
    assert!(
        !subs.iter().any(|(sub, _)| sub == "http://ex.org/A" || sub == "http://ex.org/D"),
        "unexpected subsumption: {subs:?}"
    );
}

#[test]
fn issue9_default_environment() {
    check(&classify(false));
}

#[test]
fn issue9_benchmark_environment() {
    check(&classify(true));
}
