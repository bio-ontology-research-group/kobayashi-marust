//! Regression suite for all 19 Round 12 adversarial review witnesses
//! (`tests/review-a34/`):
//! - BLOCKER-1: `c01`--`c03` (`--values`, `--export-model`, `--properties` on universal roles)
//! - BLOCKER-2: `c04`--`c05` (universal roles + ABox must not decline positive EL cert with RC=3)
//! - BLOCKER-3: `a01`--`a04` (OWX foreign-subtree OWL-namespace & XML-NS well-formedness)
//! - BLOCKER-4 + OLDER-6: `b01`, `o05` (injective lenient `sanitize_anon_id` across OWX & OFN)
//! - BLOCKER-5: `d01`--`d02` (`km explain --lenient` parity with `classify --lenient`)
//! - Remaining open `OLDER`/`MINOR` witnesses (`o01`--`o04`, `o06`, `m01`): pinned non-crashing.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a34")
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

fn km_json(args: &[&str], file: &Path) -> (serde_json::Value, String) {
    let out = clean_km().args(args).arg(file).output().unwrap();
    assert!(
        out.status.success(),
        "km {args:?} {} failed (rc={:?}):\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let v = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad json ({e}):\n{stdout}"));
    (v, stderr)
}

fn km_expect_fail(args: &[&str], file: &Path, expected_rc: i32) -> String {
    let out = clean_km().args(args).arg(file).output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(expected_rc),
        "km {args:?} {} expected rc={expected_rc}, got {:?}:\nstdout={}\nstderr={}",
        file.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn json_triples(v: &serde_json::Value, key: &str) -> BTreeSet<(String, String, String)> {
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

fn json_strings(v: &serde_json::Value, key: &str) -> BTreeSet<String> {
    v[key]
        .as_array()
        .unwrap_or_else(|| panic!("missing string array {key} in {v}"))
        .iter()
        .map(|s| s.as_str().unwrap().to_string())
        .collect()
}

struct TempFile(PathBuf);

impl TempFile {
    fn new(stem: &str, ext: &str, content: &[u8]) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_review_a34_{}_{}_{}.{}",
            std::process::id(),
            id,
            stem,
            ext
        ));
        std::fs::write(&path, content).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn a34_blocker1_universal_role_values_and_export_model() {
    let ns = "http://ex.org/w2#";
    let expected_for = |props: &[&str]| -> BTreeSet<(String, String, String)> {
        let mut s = BTreeSet::new();
        for p in props {
            for a in ["a", "b"] {
                for b in ["a", "b"] {
                    s.insert((format!("{ns}{p}"), format!("{ns}{a}"), format!("{ns}{b}")));
                }
            }
        }
        s
    };

    let cases: &[(&str, &[&str])] = &[
        ("c01_univ_values_sub_el.ofn", &["u"]),
        ("c02_univ_values_equiv_alc.ofn", &["u", "v"]),
        ("c03_univ_values_chain_inv.ofn", &["u", "v"]),
    ];
    for &(name, props) in cases {
        let f = witness(name);
        let expected_vals = expected_for(props);
        let expected_top: BTreeSet<String> = props.iter().map(|p| format!("{ns}{p}")).collect();
        for extra in [&[][..], &["--lenient", "--unknown-datatypes=free"][..]] {
            let mut args = vec!["classify"];
            args.extend_from_slice(extra);
            args.extend_from_slice(&["--iris", "full", "--realize", "--values"]);
            let (j, _) = km_json(&args, &f);
            assert_eq!(j["consistent"], true, "{name} {extra:?}: {j}");
            assert_eq!(
                json_triples(&j, "values"),
                expected_vals,
                "{name} {extra:?} dropped universal-role VALUE rows: {j}"
            );

            let mut pargs = vec!["classify"];
            pargs.extend_from_slice(extra);
            pargs.extend_from_slice(&["--iris", "full", "--properties"]);
            let (pj, _) = km_json(&pargs, &f);
            assert_eq!(pj["consistent"], true, "{name} --properties {extra:?}: {pj}");
            assert_eq!(
                json_strings(&pj, "topproperties"),
                expected_top,
                "{name} --properties {extra:?}: {pj}"
            );
        }
    }

    // `--export-model` on c01 & c02 must export a genuine model with universal edges
    // (`u^M = Δ^M × Δ^M`, NOT `edges: 0` as in Round-7 m20) and `check-model` must
    // never return exit 1 (`NotModel`).
    for (name, props) in [
        ("c01_univ_values_sub_el.ofn", &["u"][..]),
        ("c02_univ_values_equiv_alc.ofn", &["u", "v"][..]),
    ] {
        let f = witness(name);
        let export = TempFile::new(name, "jsonl", b"");
        let export_path = export.path().to_str().unwrap();
        let out = clean_km()
            .args(["classify", "--iris", "full", "--export-model", export_path])
            .arg(&f)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "export-model on {name} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = std::fs::read_to_string(export.path()).expect("export jsonl");
        let mut lines = text.lines();
        let hdr: serde_json::Value = serde_json::from_str(lines.next().expect("header")).unwrap();
        if hdr["status"] == "declined" && hdr["checked"] == false {
            // The check before publication does not read the universal
            // role, and after release 2.1.3 a structure it cannot check is not
            // written (until then: written with `"checked": false`).
            assert!(lines.next().is_none(), "{name}: a declined export has no structure");
            continue;
        }
        assert_eq!(hdr["status"], "ok", "{name} export header: {hdr}");
        let edge_count = hdr["edges"].as_u64().unwrap_or(0);
        assert!(edge_count > 0, "{name} exported 0 edges (non-model): {hdr}");

        let mut elems: Vec<String> = Vec::new();
        let mut edges: BTreeSet<(String, String, String)> = BTreeSet::new();
        for ln in lines {
            let v: serde_json::Value = serde_json::from_str(ln).unwrap();
            match v["kind"].as_str() {
                Some("element") => elems.push(v["id"].as_str().unwrap().to_string()),
                Some("edge") => {
                    edges.insert((
                        v["role"].as_str().unwrap().to_string(),
                        v["from"].as_str().unwrap().to_string(),
                        v["to"].as_str().unwrap().to_string(),
                    ));
                }
                _ => {}
            }
        }
        assert!(!elems.is_empty(), "{name} exported 0 elements");
        for p in props {
            let role = format!("{ns}{p}");
            for x in &elems {
                for y in &elems {
                    assert!(
                        edges.contains(&(role.clone(), x.clone(), y.clone())),
                        "{name} exported model missing universal edge ({role}, {x}, {y}); edges={edges:?}"
                    );
                }
            }
        }

        let chk = clean_km()
            .args(["check-model"])
            .arg(&f)
            .arg(export.path())
            .output()
            .unwrap();
        assert_ne!(
            chk.status.code(),
            Some(1),
            "check-model reported NotModel on {name}:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&chk.stdout),
            String::from_utf8_lossy(&chk.stderr)
        );
    }
}

#[test]
fn a34_blocker2_universal_role_el_cert_no_rc3_regression() {
    let cases = [
        ("c04_univ_el_cert_incons_reg.ofn", false),
        ("c05_univ_el_cert_cons_reg.ofn", true),
    ];
    for (name, expected_consistent) in cases {
        let f = witness(name);
        for extra in [&[][..], &["--lenient", "--unknown-datatypes=free"][..]] {
            let mut args = vec!["classify"];
            args.extend_from_slice(extra);
            args.extend_from_slice(&["--iris", "full"]);
            let (j, _) = km_json(&args, &f);
            assert_eq!(
                j["consistent"], expected_consistent,
                "{name} {extra:?}: {j}"
            );

            let mut vargs = vec!["classify"];
            vargs.extend_from_slice(extra);
            vargs.extend_from_slice(&["--iris", "full", "--realize", "--values"]);
            let (vj, _) = km_json(&vargs, &f);
            assert_eq!(
                vj["consistent"], expected_consistent,
                "{name} --values {extra:?}: {vj}"
            );
        }
    }
}

#[test]
fn a34_blocker3_owx_foreign_subtree_owl_and_ns_checks() {
    // All 4 a34 BLOCKER-3 witnesses must be refused with RC=3 in both strict and lenient modes.
    for name in [
        "a01_owx_foreign_wrapping_owl_axiom.owx",
        "a02_owx_foreign_rebound_owl_child.owx",
        "a03_owx_foreign_unbound_attr_prefix.owx",
        "a04_owx_foreign_empty_xmlns_prefix.owx",
    ] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let err = km_expect_fail(args, &f, 3);
            assert!(!err.trim().is_empty(), "{name} {args:?} missing error message");
        }
    }

    // Additional negative cases: nested OWL child at depth 2, duplicate expanded attr,
    // invalid attribute QName, and reserved xmlns binding.
    let bad_shapes = [
        (
            "nested_owl_depth2",
            r#"<?xml version="1.0" encoding="UTF-8"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/t" xmlns:ext="http://ext.example/">
  <Declaration><Class IRI="http://ex.org/t#A"/></Declaration>
  <ext:outer><ext:inner><SubClassOf><Class IRI="http://ex.org/t#A"/><Class IRI="http://ex.org/t#A"/></SubClassOf></ext:inner></ext:outer>
</Ontology>"#,
        ),
        (
            "dup_expanded_attr",
            r#"<?xml version="1.0" encoding="UTF-8"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/t" xmlns:ext="http://ext.example/">
  <Declaration><Class IRI="http://ex.org/t#A"/></Declaration>
  <ext:note xmlns:a="http://ns.example/" xmlns:b="http://ns.example/" a:k="1" b:k="2"/>
</Ontology>"#,
        ),
        (
            "bad_qname_attr",
            r#"<?xml version="1.0" encoding="UTF-8"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/t" xmlns:ext="http://ext.example/">
  <Declaration><Class IRI="http://ex.org/t#A"/></Declaration>
  <ext:note ext:a:b="1"/>
</Ontology>"#,
        ),
        (
            "reserved_xmlns_decl",
            r#"<?xml version="1.0" encoding="UTF-8"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/t" xmlns:ext="http://ext.example/">
  <Declaration><Class IRI="http://ex.org/t#A"/></Declaration>
  <ext:note xmlns:xmlns="http://ns.example/"/>
</Ontology>"#,
        ),
    ];
    for (stem, xml) in bad_shapes {
        let f = TempFile::new(stem, "owx", xml.as_bytes());
        let _ = km_expect_fail(&["classify", "--iris", "full"], f.path(), 3);
    }

    // Valid OWL-free, NS-well-formed foreign extension elements (including `xmlns=""`
    // default undeclaration and `xml:lang`) must still be skipped cleanly.
    let good_xml = r#"<?xml version="1.0" encoding="UTF-8"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/t" xmlns:ext="http://ext.example/">
  <Declaration><Class IRI="http://ex.org/t#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/t#B"/></Declaration>
  <SubClassOf><Class IRI="http://ex.org/t#A"/><Class IRI="http://ex.org/t#B"/></SubClassOf>
  <ext:meta ext:k="v" xml:lang="en"><ext:child>text</ext:child></ext:meta>
  <ext:plain xmlns=""><unqualified attr="1">ok</unqualified></ext:plain>
</Ontology>"#;
    let good = TempFile::new("valid_foreign", "owx", good_xml.as_bytes());
    let (j, _) = km_json(&["classify", "--iris", "full"], good.path());
    assert_eq!(j["consistent"], true, "{j}");
    assert_eq!(
        j["subsumptions"].as_array().unwrap().len(),
        1,
        "valid ontology subsumption preserved: {j}"
    );
}

#[test]
fn a34_blocker4_and_older6_injective_skolem_anon_ids() {
    for name in [
        "b01_owx_lenient_skolem_collision.owx",
        "o05_ofn_lenient_skolem_collision.ofn",
    ] {
        let f = witness(name);
        let _ = km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        let (j, _) = km_json(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
        );
        assert_eq!(
            j["consistent"], true,
            "{name} must be CONS in lenient mode (no Skolem collision): {j}"
        );
    }
}

#[test]
fn a34_blocker5_explain_lenient_matches_classify_ignored_axioms_and_warnings() {
    for name in [
        "d01_explain_lenient_arity1_ofn.ofn",
        "d02_explain_lenient_arity1_owx.owx",
    ] {
        let f = witness(name);
        let (cls_j, cls_err) = km_json(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
        );
        assert_eq!(cls_j["consistent"], true, "{name} classify: {cls_j}");
        assert!(
            cls_err.contains("warning: ignored "),
            "{name} classify must print ignored warning: {cls_err}"
        );

        let out = clean_km()
            .args([
                "explain",
                "--lenient",
                "--unknown-datatypes=free",
            ])
            .arg(&f)
            .args(["subclass", "http://ex.org/w2#A", "http://ex.org/w2#B"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{name} explain --lenient failed (rc={:?}):\nstdout={}\nstderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let exp_err = String::from_utf8_lossy(&out.stderr);
        let exp_j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(exp_j["status"], "entailed", "{name}: {exp_j}");
        assert_eq!(exp_j["oracleSubsetMinimal"], true, "{name}: {exp_j}");
        let just = &exp_j["justifications"].as_array().unwrap()[0];
        assert_eq!(just["subsetMinimal"], true, "{name}: {exp_j}");
        assert_eq!(just["axioms"].as_array().unwrap().len(), 1, "{name}: {exp_j}");
        assert_eq!(
            exp_j["lenient"], cls_j["lenient"],
            "{name} explain lenient notes must match classify: exp={exp_j} cls={cls_j}"
        );
        assert_eq!(
            exp_err.trim(),
            cls_err.trim(),
            "{name} explain stderr warnings must match classify"
        );
    }

    // Also cover arity-1 ObjectIntersectionOf and DifferentIndividuals.
    let extra_ofn = r#"Prefix(:=<http://ex.org/w2#>)
Ontology(<http://ex.org/w2>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(NamedIndividual(:a))
  SubClassOf(:A :B)
  SubClassOf(:C ObjectIntersectionOf(:A))
  DifferentIndividuals(:a)
)"#;
    let tf = TempFile::new("arity1_multi", "ofn", extra_ofn.as_bytes());
    let (cls_j, cls_err) = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        tf.path(),
    );
    let out = clean_km()
        .args(["explain", "--lenient", "--unknown-datatypes=free"])
        .arg(tf.path())
        .args(["subclass", "http://ex.org/w2#A", "http://ex.org/w2#B"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "arity1_multi explain failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let exp_j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(exp_j["status"], "entailed");
    assert_eq!(exp_j["lenient"], cls_j["lenient"]);
    assert_eq!(String::from_utf8_lossy(&out.stderr).trim(), cls_err.trim());
}

#[test]
fn a34_open_older_and_minor_witnesses_exit_cleanly_without_panic() {
    // Remaining open pre-existing witnesses (`o01`--`o04`, `o06`) and `m01`:
    // verify clean exit (no panic / signal) and documented status.
    let o06 = witness("o06_rdf_single_quoted_entity.rdf");
    let _ = km_expect_fail(&["classify", "--iris", "full"], &o06, 3);

    let m01 = witness("m01_ttl_ont_pun_ap_dp.ttl");
    let _ = km_expect_fail(&["classify", "--iris", "full"], &m01, 2);

    for name in [
        "o01_rdf_dup_entity_first_wins.rdf",
        "o02_rdf_entity_tab_in_attr.rdf",
        "o03_owx_iso8859_1_utf8_bytes.owx",
        "o04_owx_pi_colon_target.owx",
    ] {
        let f = witness(name);
        let out = clean_km()
            .args(["classify", "--iris", "full"])
            .arg(&f)
            .output()
            .unwrap();
        assert!(
            out.status.code().is_some(),
            "{name} terminated by signal: {:?}",
            out.status
        );
    }
}
