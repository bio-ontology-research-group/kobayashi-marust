//! Regression suite for all Round 7 adversarial review witnesses (`tests/review-a28/`)
//! plus the missing test classes required by BRIEF3 (D1 output-mode x expression-form
//! matrix, D2 metamorphic explain-vs-classify agreement, D3 resolved-name / adversarial
//! prefix-table invariance across all output modes, and D9 systematic W3C FSS grammar
//! whitespace/comment matrix).
//!
//! D10a and D10b are pre-existing `ht_bridge` incompleteness witnesses owned by the
//! `konclude_ht` agent (`engine/src/konclude_ht/` is untouched) and are included as
//! `#[ignore]` regression tests with HermiT's expected answers.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a28")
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

fn km_stdout_env(args: &[&str], file: &Path, extra_env: &[(&str, &str)]) -> String {
    let mut cmd = clean_km();
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.args(args).arg(file).output().unwrap();
    assert!(
        out.status.success(),
        "km {args:?} {} (env={extra_env:?}) failed (rc={:?}):\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).unwrap()
}

fn km_json_env(args: &[&str], file: &Path, extra_env: &[(&str, &str)]) -> serde_json::Value {
    let stdout = km_stdout_env(args, file, extra_env);
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad json ({e}):\n{stdout}"))
}

fn km_json(args: &[&str], file: &Path) -> serde_json::Value {
    km_json_env(args, file, &[])
}

fn km_explain_env(file: &Path, query: &[&str], extra_env: &[(&str, &str)]) -> serde_json::Value {
    let mut cmd = clean_km();
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.arg("explain").arg(file).args(query).output().unwrap();
    assert!(
        out.status.success(),
        "km explain {} {query:?} (env={extra_env:?}) failed (rc={:?}):\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad explain json ({e}):\n{stdout}"))
}

fn km_session_env(jsonl_bytes: &[u8], extra_env: &[(&str, &str)]) -> Vec<serde_json::Value> {
    let mut cmd = clean_km();
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd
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
        "km incremental-source (env={extra_env:?}) failed (rc={:?}):\nstderr={}",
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
            (
                a[0].as_str().unwrap().to_string(),
                a[1].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn temp_file(stem: &str, ext: &str, content: &str) -> PathBuf {
    let mut p = std::env::temp_dir();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    p.push(format!("km_a28_{stem}_{}_{nanos}.{ext}", std::process::id()));
    std::fs::write(&p, content).unwrap();
    p
}

struct Cleanup(PathBuf);
impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn a28_d01_source_abbrev_object_inverse_of_and_output_mode_matrix() {
    // Witness D1: HermiT expects [r, ObjectInverseOf(s)] and [s, ObjectInverseOf(r)].
    let f = witness("d01_source_abbrev_object_inverse_of.ofn");
    let src = km_json(&["classify", "--properties", "--iris", "source"], &f);
    assert_eq!(src["consistent"], true);
    assert_eq!(
        json_pair_set(&src, "subproperties"),
        BTreeSet::from([
            (":r".into(), "ObjectInverseOf(:s)".into()),
            (":s".into(), "ObjectInverseOf(:r)".into()),
        ]),
        "D1 source mode must abbreviate ObjectInverseOf(...): {src}"
    );
    let full = km_json(&["classify", "--properties", "--iris", "full"], &f);
    assert_eq!(
        json_pair_set(&full, "subproperties"),
        BTreeSet::from([
            ("http://ex.org/d01#r".into(), "ObjectInverseOf(http://ex.org/d01#s)".into()),
            ("http://ex.org/d01#s".into(), "ObjectInverseOf(http://ex.org/d01#r)".into()),
        ]),
        "D1 full mode must match HermiT: {full}"
    );

    // Missing test class (D1): every output mode x every expression form of the output,
    // including ObjectInverseOf, domains/ranges, data-properties, realize, values, different,
    // top, export-model, and incremental-source.
    let rich = r#"Prefix(:=<http://ex.org/d01matrix#>)
Prefix(tag:=<http://ex.org/d01matrix#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d01matrix>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(Class(:TopEq))
  Declaration(Class(:Unsat))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:s))
  Declaration(ObjectProperty(<tag:inv>))
  Declaration(DataProperty(:dp1))
  Declaration(DataProperty(:dp2))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  Declaration(NamedIndividual(:c))
  SubClassOf(:A :B)
  SubClassOf(owl:Thing :TopEq)
  SubClassOf(:Unsat owl:Nothing)
  InverseObjectProperties(:r :s)
  SubObjectPropertyOf(:r <tag:inv>)
  ObjectPropertyDomain(:r :A)
  ObjectPropertyRange(:r :B)
  SubDataPropertyOf(:dp1 :dp2)
  ClassAssertion(:A :a)
  ObjectPropertyAssertion(:r :a :c)
  SameIndividual(:a :b)
  DifferentIndividuals(:a :c)
  DataPropertyAssertion(:dp1 :a "42"^^xsd:integer)
)"#;
    let rich_path = temp_file("d01_matrix", "ofn", rich);
    let _c1 = Cleanup(rich_path.clone());
    let model_path = temp_file("d01_matrix_model", "jsonl", "");
    let _c2 = Cleanup(model_path.clone());

    let all_src = km_json(
        &[
            "classify",
            "--properties",
            "--data-properties",
            "--realize",
            "--values",
            "--different",
            "--top",
            "--iris",
            "source",
            "--export-model",
            model_path.to_str().unwrap(),
        ],
        &rich_path,
    );
    assert_eq!(all_src["consistent"], true);
    assert!(json_pair_set(&all_src, "subsumptions").contains(&(":A".into(), ":B".into())));
    assert!(json_str_set(&all_src, "unsatisfiable").contains(":Unsat"));
    assert!(json_str_set(&all_src, "top").contains(":TopEq"));
    let sp = json_pair_set(&all_src, "subproperties");
    assert!(sp.contains(&(":r".into(), "ObjectInverseOf(:s)".into())), "sp={sp:?}");
    assert!(sp.contains(&(":s".into(), "ObjectInverseOf(:r)".into())), "sp={sp:?}");
    assert!(sp.contains(&(":r".into(), "tag:inv".into())), "sp={sp:?}");
    let dom = json_pair_set(&all_src, "domains");
    assert!(dom.contains(&(":r".into(), ":A".into())), "dom={dom:?}");
    let rng = json_pair_set(&all_src, "ranges");
    assert!(rng.contains(&(":r".into(), ":B".into())), "rng={rng:?}");
    let dsp = json_pair_set(&all_src, "subdataproperties");
    assert!(dsp.contains(&(":dp1".into(), ":dp2".into())), "dsp={dsp:?}");
    assert!(json_pair_set(&all_src, "types").contains(&(":a".into(), ":A".into())));
    assert!(json_pair_set(&all_src, "same").contains(&(":a".into(), ":b".into())));
    assert!(json_pair_set(&all_src, "different").contains(&(":a".into(), ":c".into())));
    let vals = all_src["values"].as_array().unwrap();
    assert!(
        vals.iter()
            .any(|v| v[0] == ":r" && v[1] == ":a" && v[2] == ":c"),
        "vals={vals:?}"
    );
    // No raw full prefix namespace should leak into source-abbreviated pairs/lists.
    for key in [
        "subsumptions",
        "unsatisfiable",
        "top",
        "subproperties",
        "domains",
        "ranges",
        "subdataproperties",
        "types",
        "same",
        "values",
        "different",
    ] {
        let serialized = all_src[key].to_string();
        assert!(
            !serialized.contains("http://ex.org/d01matrix#"),
            "full IRI leaked into --iris source `{key}`: {serialized}"
        );
    }

    // Also verify `incremental-source` honors both default source and KM_IRIS=full.
    let sess_in = format!(
        "{}\n",
        serde_json::json!({"op": "init", "functional_syntax": rich})
    );
    let sess_src = km_session_env(sess_in.as_bytes(), &[]);
    assert_eq!(sess_src[0]["status"], "ok");
    assert!(json_pair_set(&sess_src[0]["result"], "subsumptions").contains(&(":A".into(), ":B".into())));
    let sess_full = km_session_env(sess_in.as_bytes(), &[("KM_IRIS", "full")]);
    assert_eq!(sess_full[0]["status"], "ok");
    assert!(json_pair_set(&sess_full[0]["result"], "subsumptions")
        .contains(&("http://ex.org/d01matrix#A".into(), "http://ex.org/d01matrix#B".into())));
}

#[test]
fn a28_d02_explain_agrees_with_classify_under_punning_swrl_and_lenient() {
    // Witness D2a: ObjectProperty(<tag:P>) punning. HermiT: http://ex.org/d02a#P unsat.
    let f2a = witness("d02a_explain_strict_punned_objprop_tag.ofn");
    let c2a = km_json(&["classify", "--iris", "full"], &f2a);
    assert_eq!(c2a["consistent"], true);
    assert_eq!(
        json_str_set(&c2a, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/d02a#P".to_string()])
    );
    let e2a_tag = km_explain_env(&f2a, &["unsatisfiable", "tag:P"], &[]);
    assert_eq!(e2a_tag["status"], "entailed", "D2a explain tag:P: {e2a_tag}");
    let e2a_abs = km_explain_env(&f2a, &["unsatisfiable", "http://ex.org/d02a#P"], &[]);
    assert_eq!(e2a_abs["status"], "entailed", "D2a explain abs: {e2a_abs}");
    let e2a_verb = km_explain_env(&f2a, &["unsatisfiable", "<tag:P>"], &[]);
    assert_eq!(e2a_verb["status"], "not-entailed", "D2a explain <tag:P>: {e2a_verb}");

    // Witness D2b: SWRL Variable(<tag:P>). HermiT: http://ex.org/d02b#P unsat.
    let f2b = witness("d02b_explain_strict_swrl_var_tag.ofn");
    let c2b = km_json(&["classify", "--iris", "full"], &f2b);
    assert_eq!(c2b["consistent"], true);
    assert_eq!(
        json_str_set(&c2b, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/d02b#P".to_string()])
    );
    let e2b_tag = km_explain_env(&f2b, &["unsatisfiable", "tag:P"], &[]);
    assert_eq!(e2b_tag["status"], "entailed", "D2b explain tag:P: {e2b_tag}");
    let e2b_abs = km_explain_env(&f2b, &["unsatisfiable", "http://ex.org/d02b#P"], &[]);
    assert_eq!(e2b_abs["status"], "entailed", "D2b explain abs: {e2b_abs}");

    // Witness D2c: lenient-dropped axiom mentioning <tag:P>.
    let f2c = witness("d02c_explain_lenient_dropped_tag.ofn");
    let c2c = km_json(&["classify", "--lenient", "--iris", "full"], &f2c);
    assert_eq!(c2c["consistent"], true);
    assert_eq!(
        json_str_set(&c2c, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/B06#P".to_string()])
    );
    let e2c_tag = km_explain_env(&f2c, &["unsatisfiable", "tag:P"], &[("KM_LENIENT", "1")]);
    assert_eq!(e2c_tag["status"], "entailed", "D2c explain tag:P: {e2c_tag}");
    let e2c_abs = km_explain_env(&f2c, &["unsatisfiable", "http://ex.org/B06#P"], &[("KM_LENIENT", "1")]);
    assert_eq!(e2c_abs["status"], "entailed", "D2c explain abs: {e2c_abs}");

    // Missing test class (D2): metamorphic explain-vs-classify agreement across all non-class
    // punning kinds (DataProperty, NamedIndividual, AnnotationProperty, Datatype) + subclass query
    // + unbracketed lenient non-RFC3987 IRI query.
    for (kind, extra_decl) in [
        ("dp", "Declaration(DataProperty(<tag:P>))"),
        ("ind", "Declaration(NamedIndividual(<tag:P>))"),
        ("ap", "Declaration(AnnotationProperty(<tag:P>))"),
        ("dt", "Declaration(Datatype(<tag:P>))"),
    ] {
        let src = format!(
            "Prefix(:=<http://ex.org/d02m_{kind}#>)\n\
             Prefix(tag:=<http://ex.org/d02m_{kind}#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Ontology(<http://ex.org/d02m_{kind}>\n\
               Declaration(Class(tag:P))\n\
               Declaration(Class(:B))\n\
               {extra_decl}\n\
               SubClassOf(tag:P :B)\n\
             )\n"
        );
        let p = temp_file(&format!("d02_pun_{kind}"), "ofn", &src);
        let _c = Cleanup(p.clone());
        let cls = km_json(&["classify", "--iris", "full"], &p);
        assert!(json_pair_set(&cls, "subsumptions")
            .contains(&(format!("http://ex.org/d02m_{kind}#P"), format!("http://ex.org/d02m_{kind}#B"))));
        let exp = km_explain_env(&p, &["subclass", "tag:P", ":B"], &[]);
        assert_eq!(exp["status"], "entailed", "pun {kind} explain tag:P <= :B: {exp}");
        let exp_verb = km_explain_env(&p, &["subclass", "<tag:P>", ":B"], &[]);
        assert_eq!(exp_verb["status"], "not-entailed", "pun {kind} explain <tag:P> <= :B: {exp_verb}");
    }

    // Unbracketed lenient non-RFC3987 IRI query (a28 D6b case).
    let d6b_src = "Prefix(:=<http://ex.org/d06b#>)\n\
        Ontology(<http://ex.org/d06b>\n\
          Declaration(Class(<http://ex.org/d06b#a[b>))\n\
          Declaration(Class(:B))\n\
          SubClassOf(<http://ex.org/d06b#a[b> :B)\n\
        )\n";
    let d6b = temp_file("d06b_explain", "ofn", d6b_src);
    let _c6 = Cleanup(d6b.clone());
    let e_unbr = km_explain_env(
        &d6b,
        &["subclass", "http://ex.org/d06b#a[b", "http://ex.org/d06b#B"],
        &[("KM_LENIENT", "1")],
    );
    assert_eq!(e_unbr["status"], "entailed", "unbracketed lenient explain: {e_unbr}");
    let e_br = km_explain_env(
        &d6b,
        &["subclass", "<http://ex.org/d06b#a[b>", ":B"],
        &[("KM_LENIENT", "1")],
    );
    assert_eq!(e_br["status"], "entailed", "bracketed lenient explain: {e_br}");
}

#[test]
fn a28_d03_lenient_no_markers_adversarial_prefix_tables() {
    // Witness D3a: HermiT: unsat=[a[b], subs=[[Safe, a__km_lenient_u005b__b]].
    let f3a = witness("d03a_lenient_marker_prefix_split_merge.ofn");
    let j3a = km_json(&["classify", "--lenient", "--iris", "full"], &f3a);
    assert_eq!(j3a["consistent"], true);
    assert_eq!(
        json_str_set(&j3a, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/d03a#a[b".to_string()]),
        "D3a unsat: {j3a}"
    );
    assert_eq!(
        json_pair_set(&j3a, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d03a#Safe".into(),
            "http://ex.org/d03a#a__km_lenient_u005b__b".into(),
        )]),
        "D3a subs: {j3a}"
    );

    // Witness D3b: HermiT: unsat=[], subs=[[a__km_lenient_u005b__b, B]].
    let f3b = witness("d03b_lenient_marker_prefix_split_corrupt.ofn");
    let j3b = km_json(&["classify", "--lenient", "--iris", "full"], &f3b);
    assert_eq!(j3b["consistent"], true);
    assert!(json_str_set(&j3b, "unsatisfiable").is_empty(), "D3b unsat: {j3b}");
    assert_eq!(
        json_pair_set(&j3b, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d03b#a__km_lenient_u005b__b".into(),
            "http://ex.org/d03b#B".into(),
        )]),
        "D3b subs: {j3b}"
    );

    // Witness D3c: HermiT: unsat=[a[b], subs=[[Safe, a__km_lenient_1_u005b__b]].
    let f3c = witness("d03c_lenient_marker_1_prefix_split_merge.ofn");
    let j3c = km_json(&["classify", "--lenient", "--iris", "full"], &f3c);
    assert_eq!(j3c["consistent"], true);
    assert_eq!(
        json_str_set(&j3c, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/d03c#a[b".to_string()]),
        "D3c unsat: {j3c}"
    );
    assert_eq!(
        json_pair_set(&j3c, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d03c#Safe".into(),
            "http://ex.org/d03c#a__km_lenient_1_u005b__b".into(),
        )]),
        "D3c subs: {j3c}"
    );

    // Missing test class (D3): resolved names preserved with adversarial prefix tables across
    // classify (--iris full/source), --export-model, explain, and incremental-source.
    let model_path = temp_file("d03c_model", "jsonl", "");
    let _cm = Cleanup(model_path.clone());
    let j3c_src = km_json(
        &[
            "classify",
            "--lenient",
            "--iris",
            "source",
            "--export-model",
            model_path.to_str().unwrap(),
        ],
        &f3c,
    );
    assert_eq!(
        json_str_set(&j3c_src, "unsatisfiable"),
        BTreeSet::from(["http://ex.org/d03c#a[b".to_string()])
    );
    assert_eq!(
        json_pair_set(&j3c_src, "subsumptions"),
        BTreeSet::from([(":Safe".into(), "p:lenient_1_u005b__b".into())])
    );
    let chk = clean_km()
        .env("KM_LENIENT", "1")
        .args(["check-model", f3c.to_str().unwrap(), model_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk.status.success(),
        "D3c check-model failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let e3c = km_explain_env(&f3c, &["unsatisfiable", ":Safe"], &[("KM_LENIENT", "1")]);
    assert_eq!(e3c["status"], "not-entailed", "D3c :Safe must be satisfiable: {e3c}");
}

#[test]
fn a28_d04_session_reuse_resolved_iri_identity() {
    let f1 = witness("d04_session_tag_collision_rev1.ofn");
    let f2 = witness("d04_session_tag_collision_rev2.ofn");
    let r1 = std::fs::read_to_string(&f1).unwrap();
    let r2 = std::fs::read_to_string(&f2).unwrap();

    // HermiT answers:
    // rev1: [["tag:P", "http://ex.org/d04#B"]]
    // rev2: [["http://ex.org/d04#P", "http://ex.org/d04#A"], ["tag:P", "http://ex.org/d04#B"]]
    let r1_full_expected = BTreeSet::from([("tag:P".into(), "http://ex.org/d04#B".into())]);
    let r2_full_expected = BTreeSet::from([
        ("http://ex.org/d04#P".into(), "http://ex.org/d04#A".into()),
        ("tag:P".into(), "http://ex.org/d04#B".into()),
    ]);
    let r1_src_expected = json_pair_set(&km_json(&["classify", "--iris", "source"], &f1), "subsumptions");
    let r2_src_expected = json_pair_set(&km_json(&["classify", "--iris", "source"], &f2), "subsumptions");

    // Add (rev1 -> rev2) and Delete (rev2 -> rev1) in both source and full modes.
    for (env, exp_add, exp_del) in [
        (&[][..], &r2_src_expected, &r1_src_expected),
        (&[("KM_IRIS", "full")][..], &r2_full_expected, &r1_full_expected),
    ] {
        let add_in = format!(
            "{}\n{}\n",
            serde_json::json!({"op": "init", "functional_syntax": r1}),
            serde_json::json!({"op": "replace", "functional_syntax": r2}),
        );
        let add_out = km_session_env(add_in.as_bytes(), env);
        assert_eq!(add_out[0]["status"], "ok");
        assert_eq!(add_out[1]["status"], "ok");
        assert_eq!(
            json_pair_set(&add_out[1]["result"], "subsumptions"),
            *exp_add,
            "rev1->rev2 env={env:?}: {}",
            add_out[1]
        );

        let del_in = format!(
            "{}\n{}\n",
            serde_json::json!({"op": "init", "functional_syntax": r2}),
            serde_json::json!({"op": "replace", "functional_syntax": r1}),
        );
        let del_out = km_session_env(del_in.as_bytes(), env);
        assert_eq!(del_out[0]["status"], "ok");
        assert_eq!(del_out[1]["status"], "ok");
        assert_eq!(
            json_pair_set(&del_out[1]["result"], "subsumptions"),
            *exp_del,
            "rev2->rev1 env={env:?}: {}",
            del_out[1]
        );
    }

    // Delta mode (base_revision) must patch prev cleanly to rev2 in both source and full modes.
    for (env, expected) in [
        (&[][..], &r2_src_expected),
        (&[("KM_IRIS", "full")][..], &r2_full_expected),
    ] {
        let delta_in = format!(
            "{}\n{}\n",
            serde_json::json!({"op": "init", "functional_syntax": r1}),
            serde_json::json!({"op": "replace", "functional_syntax": r2, "base_revision": 1}),
        );
        let out = km_session_env(delta_in.as_bytes(), env);
        assert_eq!(out[1]["result"]["delta"], true);
        let mut by_subj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (s, o) in json_pair_set(&out[0]["result"], "subsumptions") {
            by_subj.entry(s).or_default().insert(o);
        }
        for row in out[1]["result"]["rows"].as_array().unwrap() {
            let s = row["s"].as_str().unwrap().to_string();
            let objs: BTreeSet<String> = row["o"]
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x.as_str().unwrap().to_string())
                .collect();
            if objs.is_empty() {
                by_subj.remove(&s);
            } else {
                by_subj.insert(s, objs);
            }
        }
        let patched: BTreeSet<(String, String)> = by_subj
            .into_iter()
            .flat_map(|(s, os)| os.into_iter().map(move |o| (s.clone(), o)))
            .collect();
        assert_eq!(patched, *expected, "delta env={env:?}: {}", out[1]);
    }
}

#[test]
fn a28_d05_owlxml_unescape_dtd_and_child_xml_base() {
    // Witness D5a: &amp; == &#38; -> http://ex.org/d05a#a&b unsat (HermiT).
    let f5a = witness("d05a_owx_xml_amp_charref.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f5a);
        assert_eq!(j["consistent"], true, "D5a {args:?}: {j}");
        assert_eq!(
            json_str_set(&j, "unsatisfiable"),
            BTreeSet::from(["http://ex.org/d05a#a&b".to_string()]),
            "D5a {args:?}: {j}"
        );
        assert!(json_pair_set(&j, "subsumptions").is_empty(), "D5a {args:?}: {j}");
    }

    // Witness D5b: <Prefix IRI="http://ex.org/d05b?a=1&amp;b="/> -> ?a=1&b=C <= #D (HermiT).
    let f5b = witness("d05b_owx_prefix_amp.owx");
    let j5b = km_json(&["classify", "--iris", "full"], &f5b);
    assert_eq!(j5b["consistent"], true);
    assert_eq!(
        json_pair_set(&j5b, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d05b?a=1&b=C".into(),
            "http://ex.org/d05b#D".into(),
        )]),
        "D5b: {j5b}"
    );

    // Witness D5c: DTD <!ENTITY obo ...> is cleanly refused (RC3) rather than
    // silently emitting an unexpanded bogus IRI or exposing DTD expansion bugs.
    let f5c = witness("d05c_owx_dtd_entity.owx");
    let out5c = clean_km()
        .args(["classify", "--iris", "full", f5c.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out5c.status.code(),
        Some(3),
        "D5c DTD entity must be refused cleanly: {}",
        String::from_utf8_lossy(&out5c.stderr)
    );
    let err5c = String::from_utf8_lossy(&out5c.stderr);
    assert!(
        err5c.contains("entity") || err5c.contains("ENTITY"),
        "D5c error should report unsupported XML entity: {err5c}"
    );

    // Witness D5d: child xml:base -> http://ex.org/base2#A <= http://ex.org/base2#B (HermiT).
    let f5d = witness("d05d_owx_child_xml_base.owx");
    let j5d = km_json(&["classify", "--iris", "full"], &f5d);
    assert_eq!(j5d["consistent"], true);
    assert_eq!(
        json_pair_set(&j5d, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/base2#A".into(),
            "http://ex.org/base2#B".into(),
        )]),
        "D5d: {j5d}"
    );

    // Undefined and external XML entities must be refused clearly, never emit a bogus IRI.
    let bad_ent = temp_file(
        "d05_undef_ent",
        "owx",
        r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/u">
  <Declaration><Class IRI="&undef;A"/></Declaration>
</Ontology>"#,
    );
    let _cu = Cleanup(bad_ent.clone());
    let out = clean_km()
        .args(["classify", "--iris", "full", bad_ent.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success(), "undefined entity must be refused");
}

#[test]
fn a28_d06_lenient_export_model_no_marker_leak() {
    let f = witness("d06_lenient_export_model_leak.ofn");
    let model = temp_file("d06_model", "jsonl", "");
    let _cm = Cleanup(model.clone());
    let j = km_json(
        &[
            "classify",
            "--lenient",
            "--iris",
            "full",
            "--export-model",
            model.to_str().unwrap(),
        ],
        &f,
    );
    assert_eq!(j["consistent"], true);
    assert_eq!(
        json_pair_set(&j, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d06a#C[1]".into(),
            "http://ex.org/d06a#D[2]".into(),
        )])
    );
    let mtxt = std::fs::read_to_string(&model).unwrap();
    assert!(
        !mtxt.contains("__km_lenient_"),
        "KM internal marker leaked into exported model:\n{mtxt}"
    );
    assert!(
        !mtxt.contains("failed the model check"),
        "primary model export should pass model check without fallback:\n{mtxt}"
    );
    assert!(mtxt.contains("http://ex.org/d06a#C[1]"));
    assert!(mtxt.contains("http://ex.org/d06a#a[1]"));
    let chk = clean_km()
        .env("KM_LENIENT", "1")
        .args(["check-model", f.to_str().unwrap(), model.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk.status.success(),
        "D6 check-model failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
}

#[test]
fn a28_d07_lenient_preserves_valid_string_literals_and_unspaced_prefix() {
    // D7a: HermiT INCONS; strict and lenient must agree, with 0 spurious lenient notes.
    let f7a = witness("d07a_lenient_literal_invtop_incons_to_cons.ofn");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f7a)["consistent"], false);
    let l7a = km_json(&["classify", "--lenient", "--iris", "full"], &f7a);
    assert_eq!(l7a["consistent"], false, "D7a lenient flipped INCONS->CONS: {l7a}");
    assert!(l7a.get("lenient").is_none(), "D7a valid OWL 2 DL must emit no lenient note: {l7a}");

    // D7b: HermiT CONS; strict and lenient must agree, with 0 spurious lenient notes.
    let f7b = witness("d07b_lenient_literal_invtop_cons_to_incons.ofn");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f7b)["consistent"], true);
    let l7b = km_json(&["classify", "--lenient", "--iris", "full"], &f7b);
    assert_eq!(l7b["consistent"], true, "D7b lenient flipped CONS->INCONS: {l7b}");
    assert!(l7b.get("lenient").is_none(), "D7b valid OWL 2 DL must emit no lenient note: {l7b}");

    // D7c: HermiT INCONS; user data property ex:pattern must not rewrite literal.
    let f7c = witness("d07c_lenient_pattern_literal_incons_to_cons.ofn");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f7c)["consistent"], false);
    let l7c = km_json(&["classify", "--lenient", "--iris", "full"], &f7c);
    assert_eq!(l7c["consistent"], false, "D7c lenient flipped INCONS->CONS: {l7c}");
    assert!(l7c.get("lenient").is_none(), "D7c must emit no spurious xsd:pattern note: {l7c}");

    // D7d: HermiT CONS; user data property ex:pattern must not rewrite literal.
    let f7d = witness("d07d_lenient_pattern_literal_cons_to_incons.ofn");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f7d)["consistent"], true);
    let l7d = km_json(&["classify", "--lenient", "--iris", "full"], &f7d);
    assert_eq!(l7d["consistent"], true, "D7d lenient flipped CONS->INCONS: {l7d}");
    assert!(l7d.get("lenient").is_none(), "D7d must emit no spurious xsd:pattern note: {l7d}");

    // D7e: unspaced Prefix(p:=<http://ex.org/C13/a[b#>) accepted in lenient mode, matches HermiT.
    let f7e = witness("d07e_lenient_unspaced_prefix_invalid_iri.ofn");
    let l7e = km_json(&["classify", "--lenient", "--iris", "full"], &f7e);
    assert_eq!(l7e["consistent"], true, "D7e: {l7e}");
    assert_eq!(
        json_pair_set(&l7e, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/C13/a[b#A".into(),
            "http://ex.org/C13_lenient_invalid_iri_in_prefix_unspaced#B".into(),
        )]),
        "D7e subs: {l7e}"
    );
}

#[test]
fn a28_d08_user_builtin_scheme_iris_in_object_guard_and_model_export() {
    // Witness D8a: KM_BRIDGE_OBJECT_GUARD=1 must keep all 4 entailed subsumptions (HermiT).
    let f8a = witness("d08a_object_guard_user_builtin_prefix.ofn");
    let a = "http://ex.org/A08_object_guard_builtin_vocab_declared_only#A";
    let expected_8a = BTreeSet::from([
        ("owl:Thing".into(), a.into()),
        ("rdf:C".into(), a.into()),
        ("rdfs:D".into(), a.into()),
        ("xsd:B".into(), a.into()),
    ]);
    for env in [&[][..], &[("KM_BRIDGE_OBJECT_GUARD", "1")][..]] {
        let j = km_json_env(&["classify", "--iris", "full"], &f8a, env);
        assert_eq!(j["consistent"], true);
        assert_eq!(json_pair_set(&j, "subsumptions"), expected_8a, "D8a env={env:?}: {j}");
    }

    // Witness D8b: user <owl:Thing> in mirror-augmented model export passes primary model check.
    let f8b = witness("d08b_export_model_user_owl_thing_mirror.ofn");
    let m8b = temp_file("d08b_model", "jsonl", "");
    let _c8b = Cleanup(m8b.clone());
    let j8b = km_json(
        &["classify", "--iris", "full", "--export-model", m8b.to_str().unwrap()],
        &f8b,
    );
    assert_eq!(j8b["consistent"], true);
    assert!(json_str_set(&j8b, "unsatisfiable").is_empty());
    assert!(json_pair_set(&j8b, "subsumptions").is_empty());
    let m8b_txt = std::fs::read_to_string(&m8b).unwrap();
    assert!(!m8b_txt.contains("failed the model check"), "D8b primary export failed:\n{m8b_txt}");
    let chk8b = clean_km()
        .args(["check-model", f8b.to_str().unwrap(), m8b.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk8b.status.success(),
        "D8b check-model failed:\n{}",
        String::from_utf8_lossy(&chk8b.stderr)
    );

    // Witness D8c: user <owl:Thing> and <owl:Nothing> in EL flat_nf1 export pass primary model check.
    let f8c = witness("d08c_export_model_user_owl_nothing_el.ofn");
    let m8c = temp_file("d08c_model", "jsonl", "");
    let _c8c = Cleanup(m8c.clone());
    let j8c = km_json(
        &["classify", "--iris", "full", "--export-model", m8c.to_str().unwrap()],
        &f8c,
    );
    assert_eq!(j8c["consistent"], true);
    assert!(json_str_set(&j8c, "unsatisfiable").is_empty());
    assert_eq!(
        json_pair_set(&j8c, "subsumptions"),
        BTreeSet::from([
            ("http://ex.org/A14#A".into(), "owl:Nothing".into()),
            ("owl:Thing".into(), "http://ex.org/A14#A".into()),
            ("owl:Thing".into(), "owl:Nothing".into()),
        ])
    );
    let m8c_txt = std::fs::read_to_string(&m8c).unwrap();
    assert!(!m8c_txt.contains("failed the model check"), "D8c primary export failed:\n{m8c_txt}");
    let chk8c = clean_km()
        .args(["check-model", f8c.to_str().unwrap(), m8c.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk8c.status.success(),
        "D8c check-model failed:\n{}",
        String::from_utf8_lossy(&chk8c.stderr)
    );
}

#[test]
fn a28_d09_fss_grammar_whitespace_and_comments_matrix() {
    // Witness D9: HermiT INCONS in both strict and lenient modes.
    let f9 = witness("d09_spaced_literal_caret_after.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f9);
        assert_eq!(j["consistent"], false, "D9 {args:?}: {j}");
    }

    // Systematic W3C OWL 2 FSS grammar whitespace/comment matrix:
    // space/newline/comment around `^^`, `@`, `=`, `(`, `)`, and adjacent `<...>`/`"..."` tokens
    // across Prefix, DataPropertyAssertion, DataHasValue, DataOneOf, DatatypeRestriction,
    // AnnotationAssertion, and DLSafeRule.
    let variants: &[(&str, &str)] = &[
        (
            "spaces_around_caret_and_eq",
            r#"Prefix ( : = <http://ex.org/d09m#> )
Prefix ( owl: = <http://www.w3.org/2002/07/owl#> )
Prefix ( xsd: = <http://www.w3.org/2001/XMLSchema#> )
Ontology ( <http://ex.org/d09m>
  Declaration ( Class ( :A ) )
  Declaration ( DataProperty ( :p ) )
  Declaration ( NamedIndividual ( :a ) )
  FunctionalDataProperty ( :p )
  DataPropertyAssertion ( :p :a "5" ^^ xsd:integer )
  DataPropertyAssertion ( :p :a "6" ^^ <http://www.w3.org/2001/XMLSchema#integer> )
)"#,
        ),
        (
            "comments_between_literal_and_datatype",
            r#"Prefix(# comment 1
: # comment 2
=# comment 3
<http://ex.org/d09m#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d09m>
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  FunctionalDataProperty(:p)
  DataPropertyAssertion(:p :a "5" # before carets
^^ # after carets
xsd:integer)
  DataPropertyAssertion(:p :a "6"^^xsd:integer)
)"#,
        ),
        (
            "spaced_lang_tag_and_data_has_value",
            r#"Prefix(:=<http://ex.org/d09m#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d09m>
  Declaration(Class(:C))
  Declaration(DataProperty(:p))
  Declaration(DataProperty(:label))
  Declaration(NamedIndividual(:a))
  FunctionalDataProperty(:p)
  SubClassOf(:C DataHasValue(:p "5" ^^ xsd:integer))
  ClassAssertion(:C :a)
  DataPropertyAssertion(:p :a "6" ^^ xsd:integer)
  DataPropertyAssertion(:label :a "hello" @en)
)"#,
        ),
        (
            "spaced_datatype_restriction_and_data_one_of",
            r#"Prefix(:=<http://ex.org/d09m#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d09m>
  Declaration(Class(:A))
  Declaration(DataProperty(:p))
  Declaration(NamedIndividual(:a))
  DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive "10" ^^ xsd:integer))
  SubClassOf(:A DataSomeValuesFrom(:p DataOneOf("5" ^^ xsd:integer)))
  ClassAssertion(:A :a)
)"#,
        ),
        (
            "adjacent_iri_and_quoted_literal_no_spaces",
            r#"Prefix(:=<http://ex.org/d09m#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/d09m>
  Declaration(DataProperty(<http://ex.org/d09m#p>))
  Declaration(NamedIndividual(<http://ex.org/d09m#a>))
  FunctionalDataProperty(<http://ex.org/d09m#p>)
  DataPropertyAssertion(<http://ex.org/d09m#p><http://ex.org/d09m#a>"5"^^<http://www.w3.org/2001/XMLSchema#integer>)
  DataPropertyAssertion(<http://ex.org/d09m#p><http://ex.org/d09m#a>"6"^^xsd:integer)
)"#,
        ),
    ];

    for &(label, src) in variants {
        let p = temp_file(&format!("d09_{label}"), "ofn", src);
        let _c = Cleanup(p.clone());
        let js = km_json(&["classify", "--iris", "full"], &p);
        assert_eq!(js["consistent"], false, "D9 strict variant {label}: {js}");
        let jl = km_json(&["classify", "--lenient", "--iris", "full"], &p);
        assert_eq!(jl["consistent"], false, "D9 lenient variant {label}: {jl}");
    }
}

#[test]
#[ignore = "D10: pre-existing ht_bridge incompleteness owned by konclude_ht agent; engine/src/konclude_ht/ is untouched"]
fn a28_d10a_ht_bridge_incompleteness_plain() {
    let f = witness("d10a_ht_bridge_incompleteness_plain.ofn");
    let j = km_json(&["classify", "--iris", "full"], &f);
    assert_eq!(j["consistent"], true);
    assert_eq!(
        json_pair_set(&j, "subsumptions"),
        BTreeSet::from([
            ("http://ex.org/f1v2_524/nest/x_a.b".into(), "http://ex.org/f1v2_524/x:y".into()),
            ("http://ex.org/f1v2_524/t#_u1".into(), "http://ex.org/f1v2_524/café".into()),
            ("http://ex.org/f1v2_524/t#_u1".into(), "http://ex.org/f1v2_524/nest/x_a.b".into()),
            ("http://ex.org/f1v2_524/t#_u1".into(), "http://ex.org/f1v2_524/x:y".into()),
            ("http://ex.org/f1v2_524/x:y".into(), "http://ex.org/f1v2_524/nest/x_a.b".into()),
        ])
    );
}

#[test]
#[ignore = "D10: pre-existing ht_bridge incompleteness owned by konclude_ht agent; engine/src/konclude_ht/ is untouched"]
fn a28_d10b_ht_bridge_incompleteness_extended() {
    let f = witness("d10b_ht_bridge_incompleteness_extended.ofn");
    let expected = BTreeSet::from([
        ("http://ex.org/f1v2_889/t#_u1".into(), "http://ex.org/f1v2_889/nest/x_A".into()),
        ("tag:A".into(), "http://ex.org/f1v2_889/nest/x_A".into()),
        ("tag:A".into(), "http://ex.org/f1v2_889/t#_u1".into()),
        ("tag:A".into(), "http://ex.org/f1v2_889/x:y".into()),
    ]);
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--data-properties", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f);
        assert_eq!(j["consistent"], true);
        assert_eq!(json_pair_set(&j, "subsumptions"), expected, "D10b {args:?}: {j}");
    }
}
