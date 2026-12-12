//! Regression suite for all 28 Round 6 adversarial review witnesses (`tests/review-a24/`)
//! plus metamorphic spelling/syntax invariance across every output mode.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a24")
        .join(name)
}

fn clean_km() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    cmd
}

fn km_stdout(args: &[&str], file: &Path) -> String {
    let out = clean_km().args(args).arg(file).output().unwrap();
    assert!(
        out.status.success(),
        "km {args:?} {} failed (rc={:?}):\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).unwrap()
}

fn km_json(args: &[&str], file: &Path) -> serde_json::Value {
    let stdout = km_stdout(args, file);
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad json ({e}):\n{stdout}"))
}

fn km_explain(file: &Path, query: &[&str]) -> serde_json::Value {
    let mut cmd = clean_km();
    cmd.arg("explain").arg(file).args(query);
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "km explain {} {query:?} failed (rc={:?}):\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad explain json ({e}):\n{stdout}"))
}

fn km_session(jsonl_bytes: &[u8]) -> Vec<serde_json::Value> {
    let mut child = clean_km()
        .arg("incremental-source")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.as_mut().unwrap().write_all(jsonl_bytes).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "km incremental-source failed (rc={:?}):\nstderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("bad session json ({e}): {l}")))
        .collect()
}

fn json_str_set(v: &serde_json::Value, key: &str) -> BTreeSet<String> {
    v[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing array {key} in {v}"))
        .iter()
        .map(|x| x.as_str().unwrap().to_string())
        .collect()
}

fn json_pair_set(v: &serde_json::Value, key: &str) -> BTreeSet<(String, String)> {
    v[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing pair array {key} in {v}"))
        .iter()
        .map(|p| {
            let a = p.as_array().unwrap();
            (a[0].as_str().unwrap().to_string(), a[1].as_str().unwrap().to_string())
        })
        .collect()
}

fn json_triple_set(v: &serde_json::Value, key: &str) -> BTreeSet<(String, String, String)> {
    v[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing triple array {key} in {v}"))
        .iter()
        .map(|t| {
            let a = t.as_array().unwrap();
            (
                a[0].as_str().unwrap().to_string(),
                a[1].as_str().unwrap().to_string(),
                a[2].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

#[test]
fn a24_d1_lenient_full_iris_no_raw_vs_rewritten_mismatch() {
    // d1a: Declaration(AnnotationProperty(<tag:P>)) stripped by --lenient must not freeze tag:P.
    let f = witness("a24_d1a_lenient_strip_ap_tag_unsat.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["http://ex.org/w01#P".to_string()]),
            "{opts:?}: {j}"
        );
    }

    // d1b: SubClassOf(:X tag:P)
    let f = witness("a24_d1b_lenient_strip_ap_tag_sub.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([("http://ex.org/w02#X".into(), "http://ex.org/w02#P".into())]),
            "{opts:?}: {j}"
        );
    }

    // d1c: closed_enumerations_exact_in_strong single-run shortcut with --lenient --iris full
    let f = witness("a24_d1c_lenient_strip_ap_closed_enum_sr.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([("http://ex.org/w03#X".into(), "http://ex.org/w03#P".into())]),
            "{opts:?}: {j}"
        );
    }

    // d1d: invalid cardinality axiom mentioning <tag:P> dropped by --lenient
    let f = witness("a24_d1d_lenient_dropped_invalid_tag.ofn");
    let j = km_json(&["classify", "--lenient", "--iris", "full"], &f);
    assert_eq!(j["consistent"], true, "{j}");
    assert_eq!(
        json_str_set(&j, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/w04b#P".to_string()]),
        "{j}"
    );

    // d1e: DataPropertyRange(:dp <tag:D>) rewritten under --lenient / --unknown-datatypes=free
    let f = witness("a24_d1e_lenient_free_dt_tag_unsat.ofn");
    for opts in [
        &["classify", "--unknown-datatypes=free", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["http://ex.org/w05#D".to_string()]),
            "{opts:?}: {j}"
        );
    }

    // d1f: undeclared a:B (= urn:x_B) alongside Declaration(Class(urn:x_B)) (= http://evil.org/x_B)
    let f = witness("a24_d1f_lenient_missing_decl_urn_unsat.ofn");
    let j = km_json(&["classify", "--lenient", "--iris", "full"], &f);
    assert_eq!(j["consistent"], true, "{j}");
    assert_eq!(
        json_str_set(&j, "unsatisfiable"),
        BTreeSet::from(["urn:x_B".to_string()]),
        "{j}"
    );

    // d1g: subsumption variant of d1f
    let f = witness("a24_d1g_lenient_missing_decl_urn_sub.ofn");
    let j = km_json(&["classify", "--lenient", "--iris", "full"], &f);
    assert_eq!(j["consistent"], true, "{j}");
    assert_eq!(
        json_pair_set(&j, "subsumptions"),
        BTreeSet::from([("urn:x_B".into(), "http://ex.org/w07#Super".into())]),
        "{j}"
    );
}

#[test]
fn a24_d2_abox_rows_no_lookup_or_owl_thing_collisions() {
    // d2a: ind_lookup must never conflate a:b (urn:x_b) with urn:x_b (http://evil.org/x_b)
    let f = witness("a24_d2a_abox_rows_ind_lookup_collision.ofn");
    for opts in [
        &["classify", "--values", "--different", "--iris", "full"][..],
        &[
            "classify",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
            "--iris",
            "full",
        ][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        let values = json_triple_set(&j, "values");
        assert!(
            values.contains(&(
                "http://ex.org/w08#r".into(),
                "urn:x_b".into(),
                "http://ex.org/w08#d".into()
            )),
            "missing urn:x_b value in {opts:?}: {values:?}"
        );
        assert!(
            !values.iter().any(|(_, s, o)| s == "http://evil.org/x_b" || o == "http://evil.org/x_b"),
            "evil.org leaked into values in {opts:?}: {values:?}"
        );
        let diff = json_pair_set(&j, "different");
        assert!(
            diff.contains(&("http://ex.org/w08#e".into(), "urn:x_b".into()))
                || diff.contains(&("urn:x_b".into(), "http://ex.org/w08#e".into())),
            "missing urn:x_b != e in {opts:?}: {diff:?}"
        );
        assert!(
            !diff.iter().any(|(a, b)| a == "http://evil.org/x_b" || b == "http://evil.org/x_b"),
            "evil.org leaked into different in {opts:?}: {diff:?}"
        );
    }

    // d2b: role_lookup must never conflate a:r (urn:x_r) with urn:x_r (http://evil.org/x_r)
    let f = witness("a24_d2b_abox_rows_role_lookup_collision.ofn");
    for opts in [
        &["classify", "--values", "--different", "--iris", "full"][..],
        &[
            "classify",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
            "--iris",
            "full",
        ][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        let values = json_triple_set(&j, "values");
        assert_eq!(
            values,
            BTreeSet::from([(
                "urn:x_r".into(),
                "http://ex.org/w09#x".into(),
                "http://ex.org/w09#y".into()
            )]),
            "{opts:?}: {values:?}"
        );
    }

    // d2c: user class <owl:Thing> <= owl:Nothing must NOT entail :a != :b
    let f = witness("a24_d2c_abox_rows_user_owl_thing_different.ofn");
    for opts in [
        &["classify", "--values", "--different", "--iris", "full"][..],
        &[
            "classify",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
            "--iris",
            "full",
        ][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["owl:Thing".to_string()]),
            "{opts:?}: {j}"
        );
        assert!(
            json_pair_set(&j, "different").is_empty(),
            "unsound different in {opts:?}: {j}"
        );
    }
}

#[test]
fn a24_d3_builtin_bottom_properties_and_free_datatypes() {
    // d3a: owl:bottomObjectProperty + full IRI must unify -> :A unsat
    let f = witness("a24_d3a_bottom_obj_prop_dual_spelling.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
        &["classify", "--top", "--realize", "--properties", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["http://ex.org/w11#A".to_string()]),
            "{opts:?}: {j}"
        );
    }

    // d3b: owl:bottomDataProperty + full IRI must unify -> :A unsat
    let f = witness("a24_d3b_bottom_data_prop_dual_spelling.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
        &[
            "classify",
            "--top",
            "--realize",
            "--data-properties",
            "--iris",
            "full",
        ][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["http://ex.org/w12#A".to_string()]),
            "{opts:?}: {j}"
        );
    }

    // d3c + control: xsd:date and full IRI under --unknown-datatypes=free must unify -> :A <= :B
    for (file, base) in [
        ("a24_d3c_xsd_date_control.ofn", "http://ex.org/w13c#"),
        ("a24_d3c_xsd_date_dual_spelling_free.ofn", "http://ex.org/w13#"),
    ] {
        let f = witness(file);
        for opts in [
            &["classify", "--unknown-datatypes=free", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let j = km_json(opts, &f);
            assert_eq!(j["consistent"], true, "{file} {opts:?}: {j}");
            assert_eq!(
                json_pair_set(&j, "subsumptions"),
                BTreeSet::from([(format!("{base}A"), format!("{base}B"))]),
                "{file} {opts:?}: {j}"
            );
        }
    }

    // d3d: user <owl:bottomObjectProperty> is NOT builtin -> :A satisfiable, not bottom property
    let f = witness("a24_d3d_user_owl_bottom_obj_prop_class.ofn");
    let j = km_json(&["classify", "--properties", "--iris", "full"], &f);
    assert_eq!(j["consistent"], true, "{j}");
    assert!(json_str_set(&j, "unsatisfiable").is_empty(), "{j}");
    assert!(json_str_set(&j, "bottomproperties").is_empty(), "{j}");

    // d3e: user <owl:bottomObjectProperty> ABox -> consistent, different = []
    let f = witness("a24_d3e_user_owl_bottom_obj_prop_abox.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--properties", "--values", "--different", "--iris", "full"][..],
        &[
            "classify",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
            "--iris",
            "full",
        ][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        if j.get("different").is_some() {
            assert!(json_pair_set(&j, "different").is_empty(), "{opts:?}: {j}");
        }
        if j.get("bottomproperties").is_some() {
            assert!(json_str_set(&j, "bottomproperties").is_empty(), "{opts:?}: {j}");
        }
    }

    // d3f: user <owl:bottomDataProperty> ABox -> consistent across all modes
    let f = witness("a24_d3f_user_owl_bottom_data_prop_abox.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--top", "--realize", "--data-properties", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
    }
}

#[test]
fn a24_d4_explain_uses_exact_absolute_iris_and_spaced_prefixes() {
    // d4a: <tag:P> <= owl:Nothing while tag:P (= http://ex.org/w19#P) is satisfiable
    let f = witness("a24_d4a_explain_tag_collision.ofn");
    let sat = km_explain(&f, &["unsatisfiable", "http://ex.org/w19#P"]);
    assert_eq!(sat["status"], "not-entailed", "{sat}");
    let unsat = km_explain(&f, &["unsatisfiable", "tag:P"]);
    assert_eq!(unsat["status"], "entailed", "{unsat}");

    // d4b: user <owl:Thing> / <owl:Nothing> are unrelated to :A
    let f = witness("a24_d4b_explain_verbatim_owl_thing_nothing.ofn");
    let q1 = km_explain(&f, &["subclass", "http://ex.org/w20#A", "owl:Thing"]);
    assert_eq!(q1["status"], "not-entailed", "{q1}");
    let q2 = km_explain(&f, &["subclass", "owl:Nothing", "http://ex.org/w20#A"]);
    assert_eq!(q2["status"], "not-entailed", "{q2}");
    // Builtin full IRIs remain entailed:
    let q3 = km_explain(
        &f,
        &[
            "subclass",
            "http://ex.org/w20#A",
            "http://www.w3.org/2002/07/owl#Thing",
        ],
    );
    assert_eq!(q3["status"], "entailed", "{q3}");
    let q4 = km_explain(
        &f,
        &[
            "subclass",
            "http://www.w3.org/2002/07/owl#Nothing",
            "http://ex.org/w20#A",
        ],
    );
    assert_eq!(q4["status"], "entailed", "{q4}");

    // d4c: valid Prefix(: = <http://ex.org/w18#>) with spaces around '='
    let f = witness("a24_d4c_explain_spaced_prefix_eq.ofn");
    let q = km_explain(
        &f,
        &["subclass", "http://ex.org/w18#A", "http://ex.org/w18#B"],
    );
    assert_eq!(q["status"], "entailed", "{q}");
}

#[test]
fn a24_d5_tolerate_preserves_valid_dpa_with_comments_and_non_builtin_rules() {
    for file in [
        "a24_d5a_tolerate_dpa_comment_xsd_int.ofn",
        "a24_d5b_tolerate_dpa_comment_full_iri.ofn",
    ] {
        let f = witness(file);
        for opts in [
            &["classify", "--lenient", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let j = km_json(opts, &f);
            assert_eq!(j["consistent"], false, "{file} {opts:?}: {j}");
        }
    }
}

#[test]
fn a24_d6_owlxml_iri_attr_never_prefix_expanded() {
    // d6a: IRI="tag:P" and IRI="owl:Thing" are full IRIs, NOT abbreviatedIRIs
    let f = witness("a24_d6a_owx_iri_tag_collision.owx");
    for opts in [
        &["classify"][..],
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["tag:P".to_string()]),
            "{opts:?}: {j}"
        );
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([
                ("http://ex.org/w27#A".into(), "http://ex.org/w27#P".into()),
                ("http://ex.org/w27#A".into(), "owl:Thing".into()),
                ("http://ex.org/w27#P".into(), "owl:Thing".into()),
            ]),
            "{opts:?}: {j}"
        );
    }

    // d6b: <SubClassOf><Class IRI="owl:Thing"/><Class IRI="...#Nothing"/></SubClassOf> is CONSISTENT
    let f = witness("a24_d6b_owx_iri_owl_thing_incons.owx");
    for opts in [
        &["classify"][..],
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["owl:Thing".to_string()]),
            "{opts:?}: {j}"
        );
    }
}

#[test]
fn a24_d7_incremental_session_exact_rule_and_unsat_semantics() {
    // d7a: deleting Declaration(NamedIndividual(:a)) turns inconsistent DLSafeRule consistent
    let bytes = std::fs::read(witness("a24_d7a_incons_module_reuse_rule_decl_del.jsonl")).unwrap();
    let rows = km_session(&bytes);
    assert_eq!(rows.len(), 2, "{rows:#?}");
    assert_eq!(rows[0]["result"]["consistent"], false, "{rows:#?}");
    assert_eq!(rows[1]["result"]["consistent"], true, "{rows:#?}");
    assert_eq!(
        json_str_set(&rows[1]["result"], "unsatisfiable"),
        BTreeSet::from([":Bad".to_string()]),
        "{rows:#?}"
    );

    // Reverse of d7a: adding Declaration(NamedIndividual(:a)) turns consistent DLSafeRule inconsistent
    let lines: Vec<serde_json::Value> = std::str::from_utf8(&bytes)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let rev_jsonl = format!(
        "{}\n{}\n",
        serde_json::json!({"op": "init", "functional_syntax": lines[1]["functional_syntax"]}),
        serde_json::json!({"op": "replace", "functional_syntax": lines[0]["functional_syntax"]}),
    );
    let rev_rows = km_session(rev_jsonl.as_bytes());
    assert_eq!(rev_rows.len(), 2, "{rev_rows:#?}");
    assert_eq!(rev_rows[0]["result"]["consistent"], true, "{rev_rows:#?}");
    assert_eq!(rev_rows[1]["result"]["consistent"], false, "{rev_rows:#?}");

    // d7b: empty-body DLSafeRule variant
    let bytes =
        std::fs::read(witness("a24_d7b_incons_module_reuse_empty_rule_decl_del.jsonl")).unwrap();
    let rows = km_session(&bytes);
    assert_eq!(rows.len(), 2, "{rows:#?}");
    assert_eq!(rows[0]["result"]["consistent"], false, "{rows:#?}");
    assert_eq!(rows[1]["result"]["consistent"], true, "{rows:#?}");
    assert_eq!(
        json_str_set(&rows[1]["result"], "unsatisfiable"),
        BTreeSet::from([":Bad".to_string()]),
        "{rows:#?}"
    );

    // d7c: adding Declaration(Class(:D)) to inconsistent ontology must include :D in unsatisfiable
    let bytes = std::fs::read(witness("a24_d7c_incons_witness_stale_unsat.jsonl")).unwrap();
    let rows = km_session(&bytes);
    assert_eq!(rows.len(), 2, "{rows:#?}");
    assert_eq!(rows[0]["result"]["consistent"], false, "{rows:#?}");
    assert_eq!(
        json_str_set(&rows[0]["result"], "unsatisfiable"),
        BTreeSet::from([":A".into(), ":B".into(), ":C".into()]),
        "{rows:#?}"
    );
    assert_eq!(rows[1]["result"]["consistent"], false, "{rows:#?}");
    assert_eq!(
        json_str_set(&rows[1]["result"], "unsatisfiable"),
        BTreeSet::from([":A".into(), ":B".into(), ":C".into(), ":D".into()]),
        "{rows:#?}"
    );
}

#[test]
fn a24_d8_valid_iri_with_lenient_marker_text_is_never_corrupted() {
    let f = witness("a24_d8_literal_km_lenient_escape_iri.ofn");
    for opts in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(opts, &f);
        assert_eq!(j["consistent"], true, "{opts:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(
                "http://ex.org/w24#a__km_lenient_u005b__b".into(),
                "http://ex.org/w24#B".into()
            )]),
            "{opts:?}: {j}"
        );
    }
}

/// Metamorphic invariance: the exact same non-trivial ontology (exercising
/// user `<owl:Thing>`, colliding `<tag:P>` vs `tag:P`, `owl:bottomObjectProperty`,
/// object/data properties, `SameIndividual`, `DifferentIndividuals`, and typed
/// literals) serialized in 10 valid spellings and concrete syntaxes (6 OFN
/// spellings, 2 OWL/XML forms, RDF/XML, and Turtle) must produce identical
/// answers in every output mode.
#[test]
fn metamorphic_same_ontology_across_ofn_spellings_and_syntaxes() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("km-a24-metamorphic-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    // 1. OFN default prefix `:`
    let ofn_default = r#"Prefix(:=<http://ex.org/meta#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/meta>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:C))
  Declaration(Class(:P))
  Declaration(Class(<tag:P>))
  Declaration(Class(<owl:Thing>))
  Declaration(Class(:UserSuper))
  Declaration(Class(:Dom))
  Declaration(Class(:BotUser))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(:botObj))
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(:i2))
  Declaration(NamedIndividual(:i3))
  Declaration(NamedIndividual(:i4))
  SubClassOf(:A :B)
  SubClassOf(:B :C)
  SubClassOf(:A :P)
  SubClassOf(<tag:P> owl:Nothing)
  SubClassOf(<owl:Thing> :UserSuper)
  SubObjectPropertyOf(:r :s)
  ObjectPropertyDomain(:r :Dom)
  SubObjectPropertyOf(:botObj owl:bottomObjectProperty)
  SubClassOf(:BotUser ObjectSomeValuesFrom(owl:bottomObjectProperty :C))
  DataPropertyRange(:dp xsd:integer)
  ClassAssertion(:A :i1)
  ObjectPropertyAssertion(:r :i1 :i2)
  SameIndividual(:i2 :i3)
  DifferentIndividuals(:i1 :i4)
  DataPropertyAssertion(:dp :i1 "7"^^xsd:integer)
)
"#;

    // 2. OFN custom prefixes (`ex:`, `tag:` colliding with `<tag:P>`)
    let ofn_custom = r#"Prefix(ex:=<http://ex.org/meta#>)
Prefix(tag:=<http://ex.org/meta#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/meta>
  Declaration(Class(ex:A))
  Declaration(Class(ex:B))
  Declaration(Class(ex:C))
  Declaration(Class(tag:P))
  Declaration(Class(<tag:P>))
  Declaration(Class(<owl:Thing>))
  Declaration(Class(ex:UserSuper))
  Declaration(Class(ex:Dom))
  Declaration(Class(ex:BotUser))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  Declaration(ObjectProperty(ex:botObj))
  Declaration(DataProperty(ex:dp))
  Declaration(NamedIndividual(ex:i1))
  Declaration(NamedIndividual(ex:i2))
  Declaration(NamedIndividual(ex:i3))
  Declaration(NamedIndividual(ex:i4))
  SubClassOf(ex:A ex:B)
  SubClassOf(ex:B ex:C)
  SubClassOf(ex:A tag:P)
  SubClassOf(<tag:P> owl:Nothing)
  SubClassOf(<owl:Thing> ex:UserSuper)
  SubObjectPropertyOf(ex:r ex:s)
  ObjectPropertyDomain(ex:r ex:Dom)
  SubObjectPropertyOf(ex:botObj owl:bottomObjectProperty)
  SubClassOf(ex:BotUser ObjectSomeValuesFrom(owl:bottomObjectProperty ex:C))
  DataPropertyRange(ex:dp xsd:integer)
  ClassAssertion(ex:A ex:i1)
  ObjectPropertyAssertion(ex:r ex:i1 ex:i2)
  SameIndividual(ex:i2 ex:i3)
  DifferentIndividuals(ex:i1 ex:i4)
  DataPropertyAssertion(ex:dp ex:i1 "7"^^xsd:integer)
)
"#;

    // 3. OFN full IRIs only (no prefix declarations)
    let ofn_full = r#"Ontology(<http://ex.org/meta>
  Declaration(Class(<http://ex.org/meta#A>))
  Declaration(Class(<http://ex.org/meta#B>))
  Declaration(Class(<http://ex.org/meta#C>))
  Declaration(Class(<http://ex.org/meta#P>))
  Declaration(Class(<tag:P>))
  Declaration(Class(<owl:Thing>))
  Declaration(Class(<http://ex.org/meta#UserSuper>))
  Declaration(Class(<http://ex.org/meta#Dom>))
  Declaration(Class(<http://ex.org/meta#BotUser>))
  Declaration(ObjectProperty(<http://ex.org/meta#r>))
  Declaration(ObjectProperty(<http://ex.org/meta#s>))
  Declaration(ObjectProperty(<http://ex.org/meta#botObj>))
  Declaration(DataProperty(<http://ex.org/meta#dp>))
  Declaration(NamedIndividual(<http://ex.org/meta#i1>))
  Declaration(NamedIndividual(<http://ex.org/meta#i2>))
  Declaration(NamedIndividual(<http://ex.org/meta#i3>))
  Declaration(NamedIndividual(<http://ex.org/meta#i4>))
  SubClassOf(<http://ex.org/meta#A> <http://ex.org/meta#B>)
  SubClassOf(<http://ex.org/meta#B> <http://ex.org/meta#C>)
  SubClassOf(<http://ex.org/meta#A> <http://ex.org/meta#P>)
  SubClassOf(<tag:P> <http://www.w3.org/2002/07/owl#Nothing>)
  SubClassOf(<owl:Thing> <http://ex.org/meta#UserSuper>)
  SubObjectPropertyOf(<http://ex.org/meta#r> <http://ex.org/meta#s>)
  ObjectPropertyDomain(<http://ex.org/meta#r> <http://ex.org/meta#Dom>)
  SubObjectPropertyOf(<http://ex.org/meta#botObj> <http://www.w3.org/2002/07/owl#bottomObjectProperty>)
  SubClassOf(<http://ex.org/meta#BotUser> ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#bottomObjectProperty> <http://ex.org/meta#C>))
  DataPropertyRange(<http://ex.org/meta#dp> <http://www.w3.org/2001/XMLSchema#integer>)
  ClassAssertion(<http://ex.org/meta#A> <http://ex.org/meta#i1>)
  ObjectPropertyAssertion(<http://ex.org/meta#r> <http://ex.org/meta#i1> <http://ex.org/meta#i2>)
  SameIndividual(<http://ex.org/meta#i2> <http://ex.org/meta#i3>)
  DifferentIndividuals(<http://ex.org/meta#i1> <http://ex.org/meta#i4>)
  DataPropertyAssertion(<http://ex.org/meta#dp> <http://ex.org/meta#i1> "7"^^<http://www.w3.org/2001/XMLSchema#integer>)
)
"#;

    // 4. OFN dual spellings (mixing prefixed & full IRI for same entities and built-ins)
    let ofn_dual = r#"Prefix(:=<http://ex.org/meta#>)
Prefix(tag:=<http://ex.org/meta#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/meta>
  Declaration(Class(:A))
  Declaration(Class(<http://ex.org/meta#B>))
  Declaration(Class(:C))
  Declaration(Class(tag:P))
  Declaration(Class(<tag:P>))
  Declaration(Class(<owl:Thing>))
  Declaration(Class(:UserSuper))
  Declaration(Class(:Dom))
  Declaration(Class(:BotUser))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(<http://ex.org/meta#s>))
  Declaration(ObjectProperty(:botObj))
  Declaration(DataProperty(:dp))
  Declaration(NamedIndividual(:i1))
  Declaration(NamedIndividual(<http://ex.org/meta#i2>))
  Declaration(NamedIndividual(:i3))
  Declaration(NamedIndividual(:i4))
  SubClassOf(<http://ex.org/meta#A> :B)
  SubClassOf(<http://ex.org/meta#B> <http://ex.org/meta#C>)
  SubClassOf(:A <http://ex.org/meta#P>)
  SubClassOf(<tag:P> <http://www.w3.org/2002/07/owl#Nothing>)
  SubClassOf(<owl:Thing> :UserSuper)
  SubObjectPropertyOf(<http://ex.org/meta#r> :s)
  ObjectPropertyDomain(:r :Dom)
  SubObjectPropertyOf(:botObj owl:bottomObjectProperty)
  SubClassOf(:BotUser ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#bottomObjectProperty> :C))
  DataPropertyRange(:dp <http://www.w3.org/2001/XMLSchema#integer>)
  ClassAssertion(:A <http://ex.org/meta#i1>)
  ObjectPropertyAssertion(:r :i1 :i2)
  SameIndividual(<http://ex.org/meta#i2> :i3)
  DifferentIndividuals(:i1 :i4)
  DataPropertyAssertion(:dp :i1 "7"^^xsd:integer)
)
"#;

    // 5. OFN spaced prefixes + `#` comments inside axioms
    let ofn_spaced_comments = r##"# leading comment
Prefix ( : = <http://ex.org/meta#> )
Prefix ( tag: = <http://ex.org/meta#> )
Prefix ( owl: = <http://www.w3.org/2002/07/owl#> )
Prefix ( xsd: = <http://www.w3.org/2001/XMLSchema#> )
Ontology ( <http://ex.org/meta>
  Declaration ( Class ( :A ) )
  Declaration ( Class ( :B ) )
  Declaration ( Class ( :C ) )
  Declaration ( Class ( tag:P ) )
  Declaration ( Class ( <tag:P> ) )
  Declaration ( Class ( <owl:Thing> ) )
  Declaration ( Class ( :UserSuper ) )
  Declaration ( Class ( :Dom ) )
  Declaration ( Class ( :BotUser ) )
  Declaration ( ObjectProperty ( :r ) )
  Declaration ( ObjectProperty ( :s ) )
  Declaration ( ObjectProperty ( :botObj ) )
  Declaration ( DataProperty ( :dp ) )
  Declaration ( NamedIndividual ( :i1 ) )
  Declaration ( NamedIndividual ( :i2 ) )
  Declaration ( NamedIndividual ( :i3 ) )
  Declaration ( NamedIndividual ( :i4 ) )
  SubClassOf ( :A # mid-axiom comment
    :B )
  SubClassOf ( :B :C )
  SubClassOf ( :A tag:P )
  SubClassOf ( <tag:P> owl:Nothing )
  SubClassOf ( <owl:Thing> :UserSuper )
  SubObjectPropertyOf ( :r :s )
  ObjectPropertyDomain ( :r :Dom )
  SubObjectPropertyOf ( :botObj owl:bottomObjectProperty )
  SubClassOf ( :BotUser ObjectSomeValuesFrom ( owl:bottomObjectProperty :C ) )
  DataPropertyRange ( :dp xsd:integer )
  ClassAssertion ( :A :i1 )
  ObjectPropertyAssertion ( :r :i1 :i2 )
  SameIndividual ( :i2 :i3 )
  DifferentIndividuals ( :i1 :i4 )
  DataPropertyAssertion ( :dp :i1 "7"^^xsd:integer # trailing comment before close
  )
)
"##;

    // 6. OFN with colliding Declaration(AnnotationProperty(<tag:P>)) (valid OWL 2 DL, tests --lenient)
    let ofn_with_ap = ofn_custom.replacen(
        "Declaration(Class(ex:A))",
        "Declaration(AnnotationProperty(<tag:P>))\n  Declaration(Class(ex:A))",
        1,
    );

    // 7. OWL/XML with IRI + abbreviatedIRI
    let owx_mixed = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/meta">
  <Prefix name="" IRI="http://ex.org/meta#"/>
  <Prefix name="tag" IRI="http://ex.org/meta#"/>
  <Prefix name="owl" IRI="http://www.w3.org/2002/07/owl#"/>
  <Prefix name="xsd" IRI="http://www.w3.org/2001/XMLSchema#"/>
  <Declaration><Class abbreviatedIRI=":A"/></Declaration>
  <Declaration><Class abbreviatedIRI=":B"/></Declaration>
  <Declaration><Class abbreviatedIRI=":C"/></Declaration>
  <Declaration><Class abbreviatedIRI="tag:P"/></Declaration>
  <Declaration><Class IRI="tag:P"/></Declaration>
  <Declaration><Class IRI="owl:Thing"/></Declaration>
  <Declaration><Class abbreviatedIRI=":UserSuper"/></Declaration>
  <Declaration><Class abbreviatedIRI=":Dom"/></Declaration>
  <Declaration><Class abbreviatedIRI=":BotUser"/></Declaration>
  <Declaration><ObjectProperty abbreviatedIRI=":r"/></Declaration>
  <Declaration><ObjectProperty abbreviatedIRI=":s"/></Declaration>
  <Declaration><ObjectProperty abbreviatedIRI=":botObj"/></Declaration>
  <Declaration><DataProperty abbreviatedIRI=":dp"/></Declaration>
  <Declaration><NamedIndividual abbreviatedIRI=":i1"/></Declaration>
  <Declaration><NamedIndividual abbreviatedIRI=":i2"/></Declaration>
  <Declaration><NamedIndividual abbreviatedIRI=":i3"/></Declaration>
  <Declaration><NamedIndividual abbreviatedIRI=":i4"/></Declaration>
  <SubClassOf><Class abbreviatedIRI=":A"/><Class abbreviatedIRI=":B"/></SubClassOf>
  <SubClassOf><Class abbreviatedIRI=":B"/><Class abbreviatedIRI=":C"/></SubClassOf>
  <SubClassOf><Class abbreviatedIRI=":A"/><Class abbreviatedIRI="tag:P"/></SubClassOf>
  <SubClassOf><Class IRI="tag:P"/><Class abbreviatedIRI="owl:Nothing"/></SubClassOf>
  <SubClassOf><Class IRI="owl:Thing"/><Class abbreviatedIRI=":UserSuper"/></SubClassOf>
  <SubObjectPropertyOf><ObjectProperty abbreviatedIRI=":r"/><ObjectProperty abbreviatedIRI=":s"/></SubObjectPropertyOf>
  <ObjectPropertyDomain><ObjectProperty abbreviatedIRI=":r"/><Class abbreviatedIRI=":Dom"/></ObjectPropertyDomain>
  <SubObjectPropertyOf><ObjectProperty abbreviatedIRI=":botObj"/><ObjectProperty abbreviatedIRI="owl:bottomObjectProperty"/></SubObjectPropertyOf>
  <SubClassOf><Class abbreviatedIRI=":BotUser"/><ObjectSomeValuesFrom><ObjectProperty abbreviatedIRI="owl:bottomObjectProperty"/><Class abbreviatedIRI=":C"/></ObjectSomeValuesFrom></SubClassOf>
  <DataPropertyRange><DataProperty abbreviatedIRI=":dp"/><Datatype abbreviatedIRI="xsd:integer"/></DataPropertyRange>
  <ClassAssertion><Class abbreviatedIRI=":A"/><NamedIndividual abbreviatedIRI=":i1"/></ClassAssertion>
  <ObjectPropertyAssertion><ObjectProperty abbreviatedIRI=":r"/><NamedIndividual abbreviatedIRI=":i1"/><NamedIndividual abbreviatedIRI=":i2"/></ObjectPropertyAssertion>
  <SameIndividual><NamedIndividual abbreviatedIRI=":i2"/><NamedIndividual abbreviatedIRI=":i3"/></SameIndividual>
  <DifferentIndividuals><NamedIndividual abbreviatedIRI=":i1"/><NamedIndividual abbreviatedIRI=":i4"/></DifferentIndividuals>
  <DataPropertyAssertion><DataProperty abbreviatedIRI=":dp"/><NamedIndividual abbreviatedIRI=":i1"/><Literal datatypeIRI="http://www.w3.org/2001/XMLSchema#integer">7</Literal></DataPropertyAssertion>
</Ontology>
"#;

    // 8. OWL/XML with xml:base relative IRI="#..." + absolute IRI="tag:P" & IRI="owl:Thing"
    let owx_relative = r##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://ex.org/meta" ontologyIRI="http://ex.org/meta">
  <Prefix name="tag" IRI="http://ex.org/meta#"/>
  <Prefix name="owl" IRI="http://www.w3.org/2002/07/owl#"/>
  <Prefix name="xsd" IRI="http://www.w3.org/2001/XMLSchema#"/>
  <Declaration><Class IRI="#A"/></Declaration>
  <Declaration><Class IRI="#B"/></Declaration>
  <Declaration><Class IRI="#C"/></Declaration>
  <Declaration><Class IRI="#P"/></Declaration>
  <Declaration><Class IRI="tag:P"/></Declaration>
  <Declaration><Class IRI="owl:Thing"/></Declaration>
  <Declaration><Class IRI="#UserSuper"/></Declaration>
  <Declaration><Class IRI="#Dom"/></Declaration>
  <Declaration><Class IRI="#BotUser"/></Declaration>
  <Declaration><ObjectProperty IRI="#r"/></Declaration>
  <Declaration><ObjectProperty IRI="#s"/></Declaration>
  <Declaration><ObjectProperty IRI="#botObj"/></Declaration>
  <Declaration><DataProperty IRI="#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="#i1"/></Declaration>
  <Declaration><NamedIndividual IRI="#i2"/></Declaration>
  <Declaration><NamedIndividual IRI="#i3"/></Declaration>
  <Declaration><NamedIndividual IRI="#i4"/></Declaration>
  <SubClassOf><Class IRI="#A"/><Class IRI="#B"/></SubClassOf>
  <SubClassOf><Class IRI="#B"/><Class IRI="#C"/></SubClassOf>
  <SubClassOf><Class IRI="#A"/><Class IRI="#P"/></SubClassOf>
  <SubClassOf><Class IRI="tag:P"/><Class IRI="http://www.w3.org/2002/07/owl#Nothing"/></SubClassOf>
  <SubClassOf><Class IRI="owl:Thing"/><Class IRI="#UserSuper"/></SubClassOf>
  <SubObjectPropertyOf><ObjectProperty IRI="#r"/><ObjectProperty IRI="#s"/></SubObjectPropertyOf>
  <ObjectPropertyDomain><ObjectProperty IRI="#r"/><Class IRI="#Dom"/></ObjectPropertyDomain>
  <SubObjectPropertyOf><ObjectProperty IRI="#botObj"/><ObjectProperty IRI="http://www.w3.org/2002/07/owl#bottomObjectProperty"/></SubObjectPropertyOf>
  <SubClassOf><Class IRI="#BotUser"/><ObjectSomeValuesFrom><ObjectProperty IRI="http://www.w3.org/2002/07/owl#bottomObjectProperty"/><Class IRI="#C"/></ObjectSomeValuesFrom></SubClassOf>
  <DataPropertyRange><DataProperty IRI="#dp"/><Datatype IRI="http://www.w3.org/2001/XMLSchema#integer"/></DataPropertyRange>
  <ClassAssertion><Class IRI="#A"/><NamedIndividual IRI="#i1"/></ClassAssertion>
  <ObjectPropertyAssertion><ObjectProperty IRI="#r"/><NamedIndividual IRI="#i1"/><NamedIndividual IRI="#i2"/></ObjectPropertyAssertion>
  <SameIndividual><NamedIndividual IRI="#i2"/><NamedIndividual IRI="#i3"/></SameIndividual>
  <DifferentIndividuals><NamedIndividual IRI="#i1"/><NamedIndividual IRI="#i4"/></DifferentIndividuals>
  <DataPropertyAssertion><DataProperty IRI="#dp"/><NamedIndividual IRI="#i1"/><Literal datatypeIRI="http://www.w3.org/2001/XMLSchema#integer">7</Literal></DataPropertyAssertion>
</Ontology>
"##;

    // 9. RDF/XML
    let rdf_xml = r#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns:xsd="http://www.w3.org/2001/XMLSchema#"
         xmlns:ex="http://ex.org/meta#">
  <owl:Ontology rdf:about="http://ex.org/meta"/>
  <owl:Class rdf:about="http://ex.org/meta#A">
    <rdfs:subClassOf rdf:resource="http://ex.org/meta#B"/>
    <rdfs:subClassOf rdf:resource="http://ex.org/meta#P"/>
  </owl:Class>
  <owl:Class rdf:about="http://ex.org/meta#B">
    <rdfs:subClassOf rdf:resource="http://ex.org/meta#C"/>
  </owl:Class>
  <owl:Class rdf:about="http://ex.org/meta#C"/>
  <owl:Class rdf:about="http://ex.org/meta#P"/>
  <owl:Class rdf:about="tag:P">
    <rdfs:subClassOf rdf:resource="http://www.w3.org/2002/07/owl#Nothing"/>
  </owl:Class>
  <owl:Class rdf:about="owl:Thing">
    <rdfs:subClassOf rdf:resource="http://ex.org/meta#UserSuper"/>
  </owl:Class>
  <owl:Class rdf:about="http://ex.org/meta#UserSuper"/>
  <owl:Class rdf:about="http://ex.org/meta#Dom"/>
  <owl:Class rdf:about="http://ex.org/meta#BotUser">
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty rdf:resource="http://www.w3.org/2002/07/owl#bottomObjectProperty"/>
        <owl:someValuesFrom rdf:resource="http://ex.org/meta#C"/>
      </owl:Restriction>
    </rdfs:subClassOf>
  </owl:Class>
  <owl:ObjectProperty rdf:about="http://ex.org/meta#r">
    <rdfs:subPropertyOf rdf:resource="http://ex.org/meta#s"/>
    <rdfs:domain rdf:resource="http://ex.org/meta#Dom"/>
  </owl:ObjectProperty>
  <owl:ObjectProperty rdf:about="http://ex.org/meta#s"/>
  <owl:ObjectProperty rdf:about="http://ex.org/meta#botObj">
    <rdfs:subPropertyOf rdf:resource="http://www.w3.org/2002/07/owl#bottomObjectProperty"/>
  </owl:ObjectProperty>
  <owl:DatatypeProperty rdf:about="http://ex.org/meta#dp">
    <rdfs:range rdf:resource="http://www.w3.org/2001/XMLSchema#integer"/>
  </owl:DatatypeProperty>
  <owl:NamedIndividual rdf:about="http://ex.org/meta#i1">
    <rdf:type rdf:resource="http://ex.org/meta#A"/>
    <ex:r rdf:resource="http://ex.org/meta#i2"/>
    <ex:dp rdf:datatype="http://www.w3.org/2001/XMLSchema#integer">7</ex:dp>
    <owl:differentFrom rdf:resource="http://ex.org/meta#i4"/>
  </owl:NamedIndividual>
  <owl:NamedIndividual rdf:about="http://ex.org/meta#i2">
    <owl:sameAs rdf:resource="http://ex.org/meta#i3"/>
  </owl:NamedIndividual>
  <owl:NamedIndividual rdf:about="http://ex.org/meta#i3"/>
  <owl:NamedIndividual rdf:about="http://ex.org/meta#i4"/>
</rdf:RDF>
"#;

    // 10. Turtle
    let turtle = r#"@prefix ex: <http://ex.org/meta#> .
@prefix tag: <http://ex.org/meta#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .

<http://ex.org/meta> a owl:Ontology .
ex:A a owl:Class ; rdfs:subClassOf ex:B , tag:P .
ex:B a owl:Class ; rdfs:subClassOf ex:C .
ex:C a owl:Class .
tag:P a owl:Class .
<tag:P> a owl:Class ; rdfs:subClassOf owl:Nothing .
<owl:Thing> a owl:Class ; rdfs:subClassOf ex:UserSuper .
ex:UserSuper a owl:Class .
ex:Dom a owl:Class .
ex:BotUser a owl:Class ;
  rdfs:subClassOf [ a owl:Restriction ; owl:onProperty owl:bottomObjectProperty ; owl:someValuesFrom ex:C ] .
ex:r a owl:ObjectProperty ; rdfs:subPropertyOf ex:s ; rdfs:domain ex:Dom .
ex:s a owl:ObjectProperty .
ex:botObj a owl:ObjectProperty ; rdfs:subPropertyOf owl:bottomObjectProperty .
ex:dp a owl:DatatypeProperty ; rdfs:range xsd:integer .
ex:i1 a owl:NamedIndividual , ex:A ;
  ex:r ex:i2 ;
  ex:dp "7"^^xsd:integer ;
  owl:differentFrom ex:i4 .
ex:i2 a owl:NamedIndividual ; owl:sameAs ex:i3 .
ex:i3 a owl:NamedIndividual .
ex:i4 a owl:NamedIndividual .
"#;

    let variants: Vec<(&str, &str)> = vec![
        ("ofn_default.ofn", ofn_default),
        ("ofn_custom.ofn", ofn_custom),
        ("ofn_full.ofn", ofn_full),
        ("ofn_dual.ofn", ofn_dual),
        ("ofn_spaced_comments.ofn", ofn_spaced_comments),
        ("ofn_with_ap.ofn", &ofn_with_ap),
        ("owx_mixed.owx", owx_mixed),
        ("owx_relative.owx", owx_relative),
        ("rdf_xml.rdf", rdf_xml),
        ("turtle.ttl", turtle),
    ];

    let paths: Vec<(&str, PathBuf)> = variants
        .iter()
        .map(|(name, body)| {
            let p = dir.join(name);
            std::fs::write(&p, body).unwrap();
            (*name, p)
        })
        .collect();

    // Byte-identical --lines modes (strict and lenient, basic and full extended)
    let line_modes: &[&[&str]] = &[
        &["classify", "--iris", "full", "--lines"],
        &["classify", "--iris", "full", "--lenient", "--lines"],
        &[
            "classify",
            "--iris",
            "full",
            "--lines",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
        ],
        &[
            "classify",
            "--iris",
            "full",
            "--lenient",
            "--lines",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
        ],
    ];
    let strip_lenient_lines = |s: &str| -> String {
        s.lines()
            .filter(|l| !l.starts_with("LENIENT\t"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    for mode in line_modes {
        let reference = strip_lenient_lines(&km_stdout(mode, &paths[0].1));
        for (name, path) in &paths[1..] {
            let actual = strip_lenient_lines(&km_stdout(mode, path));
            assert_eq!(actual, reference, "mismatch on {name} in mode {mode:?}");
        }
    }

    // Identical logical JSON across standard JSON, --json-edges, and --lenient JSON
    let json_modes: &[&[&str]] = &[
        &["classify", "--iris", "full"],
        &["classify", "--iris", "full", "--json-edges"],
        &["classify", "--iris", "full", "--lenient"],
    ];
    for mode in json_modes {
        let mut ref_json = km_json(mode, &paths[0].1);
        ref_json.as_object_mut().unwrap().remove("lenient");
        for (name, path) in &paths[1..] {
            let mut actual = km_json(mode, path);
            actual.as_object_mut().unwrap().remove("lenient");
            assert_eq!(actual, ref_json, "JSON mismatch on {name} in mode {mode:?}");
        }
    }

    // Identical explain verdicts across all 6 OFN spellings
    let explain_checks: &[(&[&str], &str)] = &[
        (&["subclass", "http://ex.org/meta#A", "http://ex.org/meta#C"], "entailed"),
        (&["unsatisfiable", "http://ex.org/meta#P"], "not-entailed"),
        (&["unsatisfiable", "tag:P"], "entailed"),
        (&["unsatisfiable", "http://ex.org/meta#BotUser"], "entailed"),
        (&["subclass", "http://ex.org/meta#A", "owl:Thing"], "not-entailed"),
        (
            &[
                "subclass",
                "http://ex.org/meta#A",
                "http://www.w3.org/2002/07/owl#Thing",
            ],
            "entailed",
        ),
        (
            &["subclass", "owl:Thing", "http://ex.org/meta#UserSuper"],
            "entailed",
        ),
    ];
    for (name, path) in paths.iter().filter(|(n, _)| n.ends_with(".ofn")) {
        for (query, expected_status) in explain_checks {
            let res = km_explain(path, query);
            assert_eq!(
                res["status"], *expected_status,
                "explain mismatch on {name} query {query:?}: {res}"
            );
        }
    }

    // Verify exact logical content on the reference output
    let full_ext = km_json(
        &[
            "classify",
            "--iris",
            "full",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
            "--values",
            "--different",
        ],
        &paths[0].1,
    );
    assert_eq!(full_ext["consistent"], true, "{full_ext}");
    assert_eq!(
        json_str_set(&full_ext, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/meta#BotUser".into(), "tag:P".into()]),
        "{full_ext}"
    );
    assert_eq!(
        json_str_set(&full_ext, "bottomproperties"),
        BTreeSet::from(["http://ex.org/meta#botObj".into()]),
        "{full_ext}"
    );
    let subs = json_pair_set(&full_ext, "subsumptions");
    assert!(subs.contains(&("http://ex.org/meta#A".into(), "http://ex.org/meta#C".into())));
    assert!(subs.contains(&("http://ex.org/meta#A".into(), "http://ex.org/meta#P".into())));
    assert!(subs.contains(&("owl:Thing".into(), "http://ex.org/meta#UserSuper".into())));
    assert!(!subs.contains(&("http://ex.org/meta#A".into(), "owl:Thing".into())));

    let _ = std::fs::remove_dir_all(&dir);
}
