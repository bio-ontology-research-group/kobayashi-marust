//! Regression suite for all 38 Round 11 adversarial review witnesses
//! (`tests/review-a33/`: a01-a19, b01-b05, c01, e01-e03, f01-f09, and large
//! XML prolog / 4097-byte bypass shapes from `gen_large_xml_witnesses.py`),
//! plus built-in/equivalence `--properties` shapes under a 5 s limit.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a33")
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

fn km_json(args: &[&str], file: &Path) -> serde_json::Value {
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
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("bad json ({e}):\n{stdout}"))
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

struct TempFile(PathBuf);

impl TempFile {
    fn new(stem: &str, ext: &str, content: &[u8]) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "km_review_a33_{}_{}_{}.{}",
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
fn a33_area_a_xml_dtd_bombs_wellformedness_crlf_and_extensions() {
    // a04: foreign-namespace extension element directly under <Ontology> -> CONS.
    let a04 = witness("a04_owx_unknown_ext_elem_reg.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &a04);
        assert_eq!(j["consistent"], true, "a04 {args:?}: {j}");
    }

    // a11: XML 1.0 §2.11 CRLF normalization inside RDF/XML CDATA -> CONS (never unsound INCONS).
    let a11 = witness("a11_rdf_cdata_crlf_unsound.rdf");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &a11);
        assert_eq!(j["consistent"], true, "a11 {args:?}: {j}");
    }

    // Budget-free plain-string DTD policy & XML 1.0 well-formedness refusals (RC3, < 1 s each):
    // - a01, a13: ill-formed ]]> via &#62; inside entity
    // - a02, a03, a19: forbidden `<`/`>`/markup char refs in DTD entity values
    // - a05-a10: nested entity bombs & 4097-byte entity name bypasses (all sites)
    // - a12: forbidden raw CR/LF in DTD entity value (never unsound INCONS)
    // - a14-a18: leading space/dup/bad-attr XMLDecl & `--` inside RDF body comment
    for name in [
        "a01_owx_cdata_end_charref_reg.owx",
        "a02_owx_unused_lt_entity_reg.owx",
        "a03_owx_quoted_gt_entity_reg.owx",
        "a05_owx_preval_bomb_2g.owx",
        "a06_rdf_preval_bomb_2g.rdf",
        "a07_owx_preval_bomb_8g.owx",
        "a08_rdf_preval_bomb_8g.rdf",
        "a09_rdf_4097_name_bypass_240m.rdf",
        "a10_ttl_ext_4097_name_bypass_240m.ttl",
        "a12_rdf_entity_crlf_unsound.rdf",
        "a13_rdf_cdata_end_charref.rdf",
        "a14_owx_xmldecl_leading_space.owx",
        "a15_rdf_xmldecl_leading_space.rdf",
        "a16_owx_xmldecl_dup.owx",
        "a17_owx_xmldecl_bad_attr.owx",
        "a18_rdf_body_comment_dbl_hyphen.rdf",
        "a19_rdf_doctype_quoted_gt.rdf",
    ] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let t0 = Instant::now();
            km_expect_fail(args, &f, 3);
            assert!(
                t0.elapsed().as_secs_f64() < 1.0,
                "{name} {args:?} took too long ({:?})",
                t0.elapsed()
            );
        }
    }

    // Large XML witnesses from gen_large_xml_witnesses.py:
    // W05c: 4.1 MiB leading comment in OWX saved as `.owl` -> sniffed as OwlXml -> CONS!
    let mut w05c = String::from("<?xml version=\"1.0\"?>\n<!-- ");
    w05c.push_str(&"x".repeat(4 * 1024 * 1024 + 10_000));
    w05c.push_str(" -->\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ex.org/w05c\"><Declaration><Class IRI=\"http://ex.org/w05c#A\"/></Declaration></Ontology>\n");
    let w05c_f = TempFile::new("w05c", "owl", w05c.as_bytes());
    let j_w05c = km_json(&["classify", "--iris", "full"], w05c_f.path());
    assert_eq!(j_w05c["consistent"], true, "W05c: {j_w05c}");

    // W05-shaped 4097-byte entity name bomb -> refused cleanly in < 1 s.
    let long_name = "a".repeat(4097);
    let w05 = format!(
        "<?xml version=\"1.0\"?>\n<!DOCTYPE rdf:RDF [\n  <!ENTITY d0 \"{}\">\n  <!ENTITY {long_name} \"&d0;&d0;\">\n]>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns:ex=\"http://ex.org/w05#\"><owl:Ontology rdf:about=\"http://ex.org/w05\"/><owl:NamedIndividual rdf:about=\"http://ex.org/w05#i\"><ex:p>&{long_name};</ex:p></owl:NamedIndividual></rdf:RDF>\n",
        "B".repeat(4096)
    );
    let w05_f = TempFile::new("w05", "rdf", w05.as_bytes());
    let t0 = Instant::now();
    km_expect_fail(&["classify", "--iris", "full"], w05_f.path(), 3);
    assert!(t0.elapsed().as_secs_f64() < 1.0);
}

#[test]
fn a33_area_b_lenient_nodeid_coreference_and_swrl_dataprop_atom() {
    // b01-b04: non-SPARQL OWX nodeIDs (`a/b`, `1:2#3`, `a.`, `a!b`):
    // strict -> RC2; lenient -> alpha-renamed consistently -> INCONS (never drops logical axioms!).
    for name in [
        "b01_owx_nodeid_slash.owx",
        "b02_owx_nodeid_colon_hash.owx",
        "b03_owx_nodeid_trailing_dot.owx",
        "b04_owx_nodeid_bang.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        let jl = km_json(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
        );
        assert_eq!(jl["consistent"], false, "{name} lenient must be INCONS: {jl}");
    }

    // b05: OWX SWRL DataPropertyAtom with NamedIndividual as arg1 -> INCONS in strict & lenient.
    let b05 = witness("b05_owx_swrl_dataprop_namedind.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &b05);
        assert_eq!(j["consistent"], false, "b05 {args:?}: {j}");
    }
}

#[test]
fn a33_area_c_properties_builtin_equivalence_shapes_within_5s() {
    // c01 witness: must finish well under 5 s with exact TOPPROP / BOTDATAPROP classification.
    let c01 = witness("c01_props_topop_timeout.ofn");
    let t0 = Instant::now();
    let out = clean_km()
        .args(["classify", "--properties", "--lines", "--iris", "full"])
        .arg(&c01)
        .output()
        .unwrap();
    let elapsed = t0.elapsed().as_secs_f64();
    assert!(
        out.status.success(),
        "c01 failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(elapsed < 5.0, "c01 --properties took {elapsed:.2}s (> 5s)");
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("CONSISTENT 1"), "{stdout}");
    assert!(stdout.contains("TOPPROP\thttp://ex.org/g#r1"), "{stdout}");
    assert!(stdout.contains("TOPPROP\thttp://ex.org/g#r2"), "{stdout}");

    // Additional built-in/equivalence `--properties` shapes, each under a 5 s limit.
    let shapes: &[(&str, &str, &[&str])] = &[
        (
            "c_sub_chain_top",
            r#"Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c1>
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:r3))
  SubObjectPropertyOf(owl:topObjectProperty :r1)
  SubObjectPropertyOf(:r1 :r2)
  SubObjectPropertyOf(:r2 :r3)
)"#,
            &[
                "TOPPROP\thttp://ex.org/c#r1",
                "TOPPROP\thttp://ex.org/c#r2",
                "TOPPROP\thttp://ex.org/c#r3",
            ],
        ),
        (
            "c_inv_chain_top",
            r#"Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c2>
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:r3))
  SubObjectPropertyOf(owl:topObjectProperty ObjectInverseOf(:r1))
  InverseObjectProperties(:r1 :r2)
  SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :r3)
)"#,
            &[
                "TOPPROP\thttp://ex.org/c#r1",
                "TOPPROP\thttp://ex.org/c#r2",
                "TOPPROP\thttp://ex.org/c#r3",
            ],
        ),
        (
            "c_disjoint_self_plus_top",
            r#"Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c3>
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:b))
  EquivalentObjectProperties(owl:topObjectProperty :r1)
  SubObjectPropertyOf(:r1 :r2)
  DisjointObjectProperties(:b :b)
)"#,
            &[
                "TOPPROP\thttp://ex.org/c#r1",
                "TOPPROP\thttp://ex.org/c#r2",
            ],
        ),
        (
            "c_sub_bot_plus_top",
            r#"Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c3b>
  Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:b))
  EquivalentObjectProperties(owl:topObjectProperty :r1)
  SubObjectPropertyOf(:r1 :r2)
  SubObjectPropertyOf(:b owl:bottomObjectProperty)
)"#,
            &[
                "TOPPROP\thttp://ex.org/c#r1",
                "TOPPROP\thttp://ex.org/c#r2",
                "BOTPROP\thttp://ex.org/c#b",
            ],
        ),
        (
            "c_punned_universal_role_in_class_and_ind",
            r#"Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c3c>
  Declaration(ObjectProperty(:p)) Declaration(Class(:p)) Declaration(NamedIndividual(:p))
  Declaration(Class(:A))
  EquivalentObjectProperties(owl:topObjectProperty :p)
  SubClassOf(:p :A)
  ClassAssertion(:p :p)
)"#,
            &[
                "TOPPROP\thttp://ex.org/c#p",
                "SUB\thttp://ex.org/c#p\thttp://ex.org/c#A",
            ],
        ),
        (
            "c_top_sub_bot_incons",
            r#"Prefix(:=<http://ex.org/c#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/c4>
  Declaration(ObjectProperty(:r1))
  SubObjectPropertyOf(owl:topObjectProperty :r1)
  SubObjectPropertyOf(:r1 owl:bottomObjectProperty)
)"#,
            &["CONSISTENT 0"],
        ),
    ];
    for &(name, body, expected_lines) in shapes {
        let f = TempFile::new(name, "ofn", body.as_bytes());
        let t0 = Instant::now();
        let out = clean_km()
            .args(["classify", "--properties", "--lines", "--iris", "full"])
            .arg(f.path())
            .output()
            .unwrap();
        let elapsed = t0.elapsed().as_secs_f64();
        assert!(
            out.status.success(),
            "{name} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(elapsed < 5.0, "{name} took {elapsed:.2}s (> 5s)");
        let stdout = String::from_utf8(out.stdout).unwrap();
        for needle in expected_lines {
            assert!(stdout.contains(needle), "{name} missing `{needle}` in:\n{stdout}");
        }
    }
}

#[test]
fn a33_area_e_explain_punned_datatype_definition_minimality() {
    let cases: &[(&str, &[&str], usize)] = &[
        ("e01_explain_punned_dt_ind.ofn", &["inconsistent"], 3),
        (
            "e02_explain_punned_dt_op.ofn",
            &["subclass", "http://ex.org/w#A", "http://ex.org/w#B"],
            2,
        ),
        (
            "e03_explain_punned_dt_dp.ofn",
            &["subclass", "http://ex.org/w#A", "http://ex.org/w#B"],
            2,
        ),
    ];
    for &(name, query, expected_len) in cases {
        let f = witness(name);
        for extra in [&[][..], &["--lenient", "--unknown-datatypes=free"][..]] {
            let mut cmd = clean_km();
            cmd.arg("explain").args(extra).arg(&f).args(query);
            let out = cmd.output().unwrap();
            assert!(
                out.status.success(),
                "explain {name} {extra:?} failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(v["status"], "entailed", "{name} {extra:?}: {v}");
            assert_eq!(v["oracleSubsetMinimal"], true, "{name} {extra:?}: {v}");
            let just = &v["justifications"].as_array().unwrap()[0];
            assert_eq!(just["subsetMinimal"], true, "{name} {extra:?}: {v}");
            let axioms = just["axioms"].as_array().unwrap();
            assert_eq!(
                axioms.len(),
                expected_len,
                "{name} {extra:?} must be strictly minimal ({expected_len} axioms): {v}"
            );
            assert!(
                !axioms.iter().any(|a| a["functionalSyntax"]
                    .as_str()
                    .unwrap_or("")
                    .contains("DatatypeDefinition")),
                "{name} {extra:?} leaked irrelevant DatatypeDefinition: {v}"
            );
        }
    }
}

#[test]
fn a33_area_f_rdf_ontology_header_punning_symmetry_and_anon_versioniri() {
    // f01-f06: punned ontology IRI logical axioms -> INCONS in strict & lenient (symmetric across o1/o2).
    for name in [
        "f01_rdf_ont_pun_subclass.rdf",
        "f02_ttl_ont_pun_subclass.ttl",
        "f03_rdf_ont_pun_dataprop.rdf",
        "f04_rdf_ont_pun_nothing.rdf",
        "f05_rdf_multi_ont_o1_pun_ok.rdf",
        "f06_rdf_multi_ont_o2_pun_refused.rdf",
    ] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let j = km_json(args, &f);
            assert_eq!(j["consistent"], false, "{name} {args:?}: {j}");
        }
    }

    // f07 & f08: multi-ontology undeclared `<meta>` annotation must be treated symmetrically
    // across o1 and o2: strict RC2 citing AnnotationProperty, lenient CONS with A <= B.
    for (name, ns) in [
        ("f07_rdf_multi_ont_o1_annot.rdf", "http://ex.org/f05#"),
        ("f08_rdf_multi_ont_o2_annot.rdf", "http://ex.org/f06#"),
    ] {
        let f = witness(name);
        let err = km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        assert!(
            err.contains("AnnotationProperty"),
            "{name} strict error must classify undeclared meta as AnnotationProperty: {err}"
        );
        let jl = km_json(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
        );
        assert_eq!(jl["consistent"], true, "{name} lenient: {jl}");
        assert_eq!(
            json_pair_set(&jl, "subsumptions"),
            BTreeSet::from([(format!("{ns}A"), format!("{ns}B"))]),
            "{name} lenient: {jl}"
        );
    }

    // f09: anonymous owl:Ontology with owl:versionIRI -> CONS in strict & lenient.
    let f09 = witness("f09_rdf_anon_ont_versioniri.rdf");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f09);
        assert_eq!(j["consistent"], true, "f09 {args:?}: {j}");
    }
}

#[test]
fn a33_lenient_audit_never_drops_logical_axiom_of_strict_valid_witnesses() {
    let mut cmd = clean_km();
    cmd.arg("lenient-audit");
    for name in [
        "a04_owx_unknown_ext_elem_reg.owx",
        "a11_rdf_cdata_crlf_unsound.rdf",
        "b05_owx_swrl_dataprop_namedind.owx",
        "c01_props_topop_timeout.ofn",
        "e01_explain_punned_dt_ind.ofn",
        "e02_explain_punned_dt_op.ofn",
        "e03_explain_punned_dt_dp.ofn",
        "f01_rdf_ont_pun_subclass.rdf",
        "f02_ttl_ont_pun_subclass.ttl",
        "f03_rdf_ont_pun_dataprop.rdf",
        "f04_rdf_ont_pun_nothing.rdf",
        "f05_rdf_multi_ont_o1_pun_ok.rdf",
        "f06_rdf_multi_ont_o2_pun_refused.rdf",
        "f09_rdf_anon_ont_versioniri.rdf",
    ] {
        cmd.arg(witness(name));
    }
    let out = cmd.output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "lenient-audit failed:\nstdout={stdout}\nstderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let rows: Vec<serde_json::Value> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(rows.len(), 14);
    for row in rows {
        assert_eq!(row["strict_valid"], true, "expected strict_valid: {row}");
        assert_eq!(row["ok"], true, "lenient dropped logical axiom: {row}");
    }
}

