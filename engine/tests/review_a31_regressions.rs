//! Regression suite for all Round 9 adversarial review and whole-branch
//! pre-merge witnesses (`tests/review-a31/`, R1-R8 and S1-S9), plus positive
//! and negative grammar, XML 1.0, built-in property, explain, sniffing, and
//! RDF/XML determinism tests.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a31")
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

fn temp_file(stem: &str, ext: &str, contents: &[u8]) -> PathBuf {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("km-review-a31-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{stem}_{id}.{ext}"));
    std::fs::write(&path, contents).unwrap();
    path
}

struct Cleanup(PathBuf);
impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn a31_r1_glued_hash_comments_match_w3c_fss() {
    // R1a: _:b1#c is blank node _:b1 + comment #c -> INCONS in strict & lenient (HermiT/JFact/Konclude).
    let f1a = witness("R1a_glued_hash_bnode_incons.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f1a);
        assert_eq!(j["consistent"], false, "R1a {args:?}: {j}");
    }

    // R1b: _:b1#comment -> CONS in strict & lenient (HermiT/JFact/Konclude).
    let f1b = witness("R1b_glued_hash_bnode_cons.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f1b);
        assert_eq!(j["consistent"], true, "R1b {args:?}: {j}");
    }

    // R1c: owl:Thing#c -> INCONS in strict & lenient (Konclude / W3C FSS).
    let f1c = witness("R1c_glued_hash_class_incons.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f1c);
        assert_eq!(j["consistent"], false, "R1c {args:?}: {j}");
    }

    // A genuinely malformed language tag is rejected in strict mode (rc=2),
    // and in lenient mode is dropped with an explicit lenient warning (matching baseline a19-m6).
    let bad_logical = temp_file(
        "r1_unparseable_logical_incons",
        "ofn",
        b"Prefix(:=<http://ex.org/ul#>)\n\
Ontology(<http://ex.org/ul>\n\
  Declaration(DataProperty(:dp))\n\
  Declaration(NamedIndividual(:a))\n\
  FunctionalDataProperty(:dp)\n\
  DataPropertyAssertion(:dp :a \"one\"@123badtag)\n\
  DataPropertyAssertion(:dp :a \"two\"@123badtag)\n\
)\n",
    );
    let _c = Cleanup(bad_logical.clone());
    km_expect_fail(&["classify", "--iris", "full"], &bad_logical, 2);
    let jbl = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &bad_logical,
    );
    assert!(
        !jbl["lenient"].as_array().map_or(true, Vec::is_empty),
        "lenient mode must record a warning when dropping malformed axioms: {jbl}"
    );
}

#[test]
fn a31_r2_r3_r4_r5_lenient_and_owx_regressions() {
    // R2: undeclared IRI containing `<` in lenient mode -> CONS (under<5 <= B).
    let f2 = witness("R2_lenient_undeclared_lt_iri.ofn");
    km_expect_fail(&["classify", "--iris", "full"], &f2, 2);
    let j2 = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &f2,
    );
    assert_eq!(j2["consistent"], true, "R2: {j2}");
    assert_eq!(
        json_pair_set(&j2, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/r2#under<5".to_string(),
            "http://ex.org/r2#B".to_string(),
        )]),
        "R2: {j2}"
    );

    // R3a: space in AnnotationAssertion IRI in OWX lenient mode -> CONS (A <= B).
    let f3a = witness("R3a_owx_lenient_annot_space_iri.owx");
    km_expect_fail(&["classify", "--iris", "full"], &f3a, 2);
    let j3a = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &f3a,
    );
    assert_eq!(j3a["consistent"], true, "R3a: {j3a}");
    assert_eq!(
        json_pair_set(&j3a, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/r3a#A".to_string(),
            "http://ex.org/r3a#B".to_string(),
        )]),
        "R3a: {j3a}"
    );

    // R3b: space in logical Class IRI in OWX lenient mode -> CONS (`A B` <= `C`).
    let f3b = witness("R3b_owx_lenient_logical_space_iri.owx");
    km_expect_fail(&["classify", "--iris", "full"], &f3b, 2);
    let j3b = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &f3b,
    );
    assert_eq!(j3b["consistent"], true, "R3b: {j3b}");
    assert_eq!(
        json_pair_set(&j3b, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/r3b#A B".to_string(),
            "http://ex.org/r3b#C".to_string(),
        )]),
        "R3b: {j3b}"
    );

    // R4: empty xml:lang="" is treated as no language tag (XML 1.0 §2.12) -> CONS in strict & lenient.
    let f4 = witness("R4_owx_empty_xml_lang.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f4);
        assert_eq!(j["consistent"], true, "R4 {args:?}: {j}");
    }

    // R5: bare <AnonymousIndividual nodeID="a1"/> normalized to _:a1 -> CONS in strict & lenient.
    let f5 = witness("R5_owx_bare_anon_nodeid.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f5);
        assert_eq!(j["consistent"], true, "R5 {args:?}: {j}");
    }

    // R4 (Round 6): OWX bare nodeID with `#` without scheme `:` is refused in
    // strict mode (RC2) and deterministically alpha-renamed in lenient mode so
    // `#` can never inject an OFN comment while matching HermiT/JFact/Konclude.
    let bad_nodeid_hash = temp_file(
        "r5_owx_nodeid_hash_inject",
        "owx",
        br#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/nh">
  <Declaration><Class IRI="http://ex.org/nh#A"/></Declaration>
  <ClassAssertion>
    <Class IRI="http://ex.org/nh#A"/>
    <AnonymousIndividual nodeID="a#comment"/>
  </ClassAssertion>
</Ontology>"#,
    );
    let _c = Cleanup(bad_nodeid_hash.clone());
    km_expect_fail(&["classify", "--iris", "full"], &bad_nodeid_hash, 2);
    let jnh = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &bad_nodeid_hash,
    );
    assert_eq!(jnh["consistent"], true, "lenient nodeID a#comment: {jnh}");
}

#[test]
fn a31_r6_cli_repeated_flag_prefix_refused() {
    // R6: repeated `--flag=` prefixes must NOT be stripped multiple times by trim_start_matches.
    let out_inc = {
        let mut child = clean_km()
            .args(["incremental-source", "--iris=--iris=full"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let _ = child.stdin.as_mut().unwrap().write_all(b"");
        child.wait_with_output().unwrap()
    };
    assert_eq!(
        out_inc.status.code(),
        Some(2),
        "incremental-source --iris=--iris=full must fail with rc=2, got {:?}: {}",
        out_inc.status.code(),
        String::from_utf8_lossy(&out_inc.stderr)
    );

    let f = witness("R1b_glued_hash_bnode_cons.ofn");
    for (bad_flag, exp_rc) in [
        ("--iris=--iris=full", 2),
        ("--route=--route=auto", 2),
        ("--format=--format=functional", 3),
        ("--unknown-datatypes=--unknown-datatypes=free", 2),
    ] {
        km_expect_fail(&["classify", bad_flag], &f, exp_rc);
    }
}

#[test]
fn a31_r7_r8_owx_xml_base_owlapi_and_dtd_entities() {
    // R7: xml:base="http://www.w3.org/2002/07/owl#" + IRI="Thing" concatenates to owl:Thing
    // (OWLAPI OWLXMLPH.getIRI parity), not RFC 3986 http://www.w3.org/2002/07/Thing.
    // Meanwhile xml:base="http://ex.org/base#" + IRI="#Leaf" strips the existing `#`
    // so it never produces an illegal double-hash `##Leaf`.
    let f7 = witness("R7_owx_xml_base_owlapi_compat.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f7);
        assert_eq!(j["consistent"], true, "R7 {args:?}: {j}");
        assert!(json_pair_set(&j, "subsumptions").is_empty(), "R7 {args:?}: {j}");
        assert!(json_str_set(&j, "unsatisfiable").is_empty(), "R7 {args:?}: {j}");
    }
    let f7_hash = temp_file(
        "r7_hash_base_hash_rel",
        "owx",
        br##"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://ex.org/r7h#" ontologyIRI="http://ex.org/r7h">
  <Declaration><Class IRI="#A"/></Declaration>
  <Declaration><Class IRI="#B"/></Declaration>
  <SubClassOf><Class IRI="#A"/><Class IRI="#B"/></SubClassOf>
</Ontology>"##,
    );
    let _c7h = Cleanup(f7_hash.clone());
    let j7h = km_json(&["classify", "--iris", "full"], &f7_hash);
    assert_eq!(j7h["consistent"], true, "R7 # + #: {j7h}");
    assert_eq!(
        json_pair_set(&j7h, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/r7h#A".to_string(),
            "http://ex.org/r7h#B".to_string(),
        )]),
        "R7 # + #: {j7h}"
    );

    // R8: Protégé-style internal general DTD <!ENTITY xsd "..."> expands cleanly in strict & lenient.
    let f8 = witness("R8_owx_dtd_entity_protege.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f8);
        assert_eq!(j["consistent"], true, "R8 {args:?}: {j}");
    }

    // Verify &xsd;integer actually carries xsd:integer semantics (01 == 1 CONS; 1 != 2 INCONS).
    let dtd_sem_cons = temp_file(
        "r8_dtd_xsd_int_cons",
        "owx",
        br#"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY xsd "http://www.w3.org/2001/XMLSchema#">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/r8c">
  <Declaration><DataProperty IRI="http://ex.org/r8c#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/r8c#a"/></Declaration>
  <FunctionalDataProperty><DataProperty IRI="http://ex.org/r8c#dp"/></FunctionalDataProperty>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/r8c#dp"/>
    <NamedIndividual IRI="http://ex.org/r8c#a"/>
    <Literal datatypeIRI="&xsd;integer">01</Literal>
  </DataPropertyAssertion>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/r8c#dp"/>
    <NamedIndividual IRI="http://ex.org/r8c#a"/>
    <Literal datatypeIRI="http://www.w3.org/2001/XMLSchema#integer">1</Literal>
  </DataPropertyAssertion>
</Ontology>"#,
    );
    let _c1 = Cleanup(dtd_sem_cons.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &dtd_sem_cons)["consistent"], true);

    // Redeclaring a predefined XML entity (`lt`) in DOCTYPE is cleanly refused (RC3).
    let dtd_redef_lt = temp_file(
        "r8_dtd_redef_lt",
        "owx",
        br#"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY lt "IGNORED_PREDEFINED">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/r8lt"/>"#,
    );
    let _c_lt = Cleanup(dtd_redef_lt.clone());
    km_expect_fail(&["classify", "--iris", "full"], &dtd_redef_lt, 3);

    let dtd_sem_incons = temp_file(
        "r8_dtd_xsd_int_incons",
        "owx",
        br#"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY xsd "http://www.w3.org/2001/XMLSchema#">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/r8i">
  <Declaration><DataProperty IRI="http://ex.org/r8i#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/r8i#a"/></Declaration>
  <FunctionalDataProperty><DataProperty IRI="http://ex.org/r8i#dp"/></FunctionalDataProperty>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/r8i#dp"/>
    <NamedIndividual IRI="http://ex.org/r8i#a"/>
    <Literal datatypeIRI="&xsd;integer">1</Literal>
  </DataPropertyAssertion>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/r8i#dp"/>
    <NamedIndividual IRI="http://ex.org/r8i#a"/>
    <Literal datatypeIRI="&xsd;integer">2</Literal>
  </DataPropertyAssertion>
</Ontology>"#,
    );
    let _c2 = Cleanup(dtd_sem_incons.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &dtd_sem_incons)["consistent"], false);

    // Predefined entities cannot be overridden (XML 1.0 §4.6): &lt; stays '<', never 'X'.
    let predef = temp_file(
        "r8_predef_immutable",
        "owx",
        br#"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY lt "X">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/r8p">
  <Declaration><DataProperty IRI="http://ex.org/r8p#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/r8p#a"/></Declaration>
  <FunctionalDataProperty><DataProperty IRI="http://ex.org/r8p#dp"/></FunctionalDataProperty>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/r8p#dp"/>
    <NamedIndividual IRI="http://ex.org/r8p#a"/>
    <Literal>&lt;</Literal>
  </DataPropertyAssertion>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/r8p#dp"/>
    <NamedIndividual IRI="http://ex.org/r8p#a"/>
    <Literal>X</Literal>
  </DataPropertyAssertion>
</Ontology>"#,
    );
    let _c3 = Cleanup(predef.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &predef)["consistent"], false);

    // Raw `<` produced by entity replacement text inside an attribute value is illegal (XML 1.0 §3.1).
    let lt_attr = temp_file(
        "r8_lt_in_attr_entity",
        "owx",
        br#"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY bad "http://ex.org/a&#60;b">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/r8lt">
  <Declaration><Class IRI="&bad;"/></Declaration>
</Ontology>"#,
    );
    let _c4 = Cleanup(lt_attr.clone());
    km_expect_fail(&["classify", "--iris", "full"], &lt_attr, 3);
}

#[test]
fn a31_s1_bottom_and_top_properties_soundness() {
    // S1a & S1b: owl:bottomDataProperty assertion (direct or via subproperty) MUST be INCONS.
    for name in [
        "S1a_data_abox_bottom_direct_univ.ofn",
        "S1b_data_abox_bottom_sub_univ.ofn",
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

    // Extra S1 matrix: owl:bottomObjectProperty direct, subproperty, inverse, and owl:Nothing domain.
    let cases = [
        (
            "s1_bottom_obj_direct",
            "Prefix(:=<http://ex.org/s1o#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://ex.org/s1o>\n\
  Declaration(NamedIndividual(:a))\n\
  Declaration(NamedIndividual(:b))\n\
  ObjectPropertyAssertion(owl:bottomObjectProperty :a :b)\n\
)\n",
        ),
        (
            "s1_bottom_obj_sub_and_top",
            "Prefix(:=<http://ex.org/s1os#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://ex.org/s1os>\n\
  Declaration(ObjectProperty(:p))\n\
  Declaration(ObjectProperty(:t))\n\
  Declaration(NamedIndividual(:a))\n\
  Declaration(NamedIndividual(:b))\n\
  SubObjectPropertyOf(owl:topObjectProperty :t)\n\
  SubObjectPropertyOf(:p owl:bottomObjectProperty)\n\
  ObjectPropertyAssertion(:p :a :b)\n\
)\n",
        ),
        (
            "s1_bottom_obj_inverse",
            "Prefix(:=<http://ex.org/s1oi#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://ex.org/s1oi>\n\
  Declaration(ObjectProperty(:p))\n\
  Declaration(NamedIndividual(:a))\n\
  Declaration(NamedIndividual(:b))\n\
  SubObjectPropertyOf(ObjectInverseOf(:p) owl:bottomObjectProperty)\n\
  ObjectPropertyAssertion(:p :a :b)\n\
)\n",
        ),
        (
            "s1_data_domain_nothing",
            "Prefix(:=<http://ex.org/s1dn#>)\n\
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://ex.org/s1dn>\n\
  Declaration(ObjectProperty(:t))\n\
  Declaration(DataProperty(:dp))\n\
  Declaration(NamedIndividual(:a))\n\
  SubObjectPropertyOf(owl:topObjectProperty :t)\n\
  DataPropertyDomain(:dp owl:Nothing)\n\
  DataPropertyAssertion(:dp :a \"1\")\n\
)\n",
        ),
    ];
    for (stem, src) in cases {
        let f = temp_file(stem, "ofn", src.as_bytes());
        let _c = Cleanup(f.clone());
        let j = km_json(&["classify", "--iris", "full"], &f);
        assert_eq!(j["consistent"], false, "{stem} must be INCONS: {j}");
    }
}

#[test]
fn a31_s2_explain_runs_on_prepared_validated_source_for_all_syntaxes() {
    // S2: km explain on OWX must NOT emit empty justification.
    let f2 = witness("S2_explain_owx_empty_justification.owx");
    let out = clean_km()
        .args([
            "explain",
            f2.to_str().unwrap(),
            "subclass",
            "http://ex.org/s2#A",
            "http://ex.org/s2#B",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "S2 explain failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["status"], "entailed", "S2: {report}");
    let justs = report["justifications"].as_array().unwrap();
    assert_eq!(justs.len(), 1, "S2: {report}");
    assert_eq!(justs[0]["axiomCount"], 1, "S2: {report}");
    assert_eq!(justs[0]["verified"], true, "S2: {report}");
    assert!(
        justs[0]["axioms"][0]["functionalSyntax"]
            .as_str()
            .unwrap()
            .contains("SubClassOf"),
        "S2: {report}"
    );

    // Tautology (A <= owl:Thing) legitimately has an empty (0-axiom) justification.
    let out_taut = clean_km()
        .args([
            "explain",
            f2.to_str().unwrap(),
            "subclass",
            "http://ex.org/s2#A",
            "http://www.w3.org/2002/07/owl#Thing",
        ])
        .output()
        .unwrap();
    assert!(
        out_taut.status.success(),
        "S2 tautology explain failed: {}",
        String::from_utf8_lossy(&out_taut.stderr)
    );
    let rt: serde_json::Value = serde_json::from_slice(&out_taut.stdout).unwrap();
    assert_eq!(rt["status"], "entailed", "S2 taut: {rt}");
    assert_eq!(rt["justifications"][0]["axiomCount"], 0, "S2 taut: {rt}");

    // Non-entailment (B <= A) reports not_entailed.
    let out_no = clean_km()
        .args([
            "explain",
            f2.to_str().unwrap(),
            "subclass",
            "http://ex.org/s2#B",
            "http://ex.org/s2#A",
        ])
        .output()
        .unwrap();
    assert!(out_no.status.success(), "S2 non-entailment failed");
    let rn: serde_json::Value = serde_json::from_slice(&out_no.stdout).unwrap();
    assert_eq!(rn["status"], "not-entailed", "S2 non-ent: {rn}");

    // RDF/XML and Turtle inputs also work with km explain.
    let rdf = temp_file(
        "s2_explain_rdf",
        "rdf",
        br#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#">
  <owl:Ontology rdf:about="http://ex.org/s2r"/>
  <owl:Class rdf:about="http://ex.org/s2r#A">
    <rdfs:subClassOf rdf:resource="http://ex.org/s2r#B"/>
  </owl:Class>
  <owl:Class rdf:about="http://ex.org/s2r#B"/>
</rdf:RDF>"#,
    );
    let _cr = Cleanup(rdf.clone());
    let out_r = clean_km()
        .args([
            "explain",
            rdf.to_str().unwrap(),
            "subclass",
            "http://ex.org/s2r#A",
            "http://ex.org/s2r#B",
        ])
        .output()
        .unwrap();
    assert!(
        out_r.status.success(),
        "S2 RDF explain failed: {}",
        String::from_utf8_lossy(&out_r.stderr)
    );
    let rr: serde_json::Value = serde_json::from_slice(&out_r.stdout).unwrap();
    assert_eq!(rr["status"], "entailed", "S2 RDF: {rr}");
    assert_eq!(rr["justifications"][0]["axiomCount"], 1, "S2 RDF: {rr}");

    let ttl = temp_file(
        "s2_explain_ttl",
        "ttl",
        b"@prefix owl: <http://www.w3.org/2002/07/owl#> .\n\
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n\
<http://ex.org/s2t> a owl:Ontology .\n\
<http://ex.org/s2t#A> a owl:Class ; rdfs:subClassOf <http://ex.org/s2t#B> .\n\
<http://ex.org/s2t#B> a owl:Class .\n",
    );
    let _ct = Cleanup(ttl.clone());
    let out_t = clean_km()
        .args([
            "explain",
            ttl.to_str().unwrap(),
            "subclass",
            "http://ex.org/s2t#A",
            "http://ex.org/s2t#B",
        ])
        .output()
        .unwrap();
    assert!(
        out_t.status.success(),
        "S2 TTL explain failed: {}",
        String::from_utf8_lossy(&out_t.stderr)
    );
    let rt2: serde_json::Value = serde_json::from_slice(&out_t.stdout).unwrap();
    assert_eq!(rt2["status"], "entailed", "S2 TTL: {rt2}");
    assert_eq!(rt2["justifications"][0]["axiomCount"], 1, "S2 TTL: {rt2}");
}

#[test]
fn a31_s3_xml10_eol_attr_normalization_and_illegal_raw_chars() {
    // S3a, S3b: raw CRLF / CR in <Literal> normalize to LF (XML 1.0 §2.11) -> CONS.
    for name in ["S3a_owx_crlf_unsound_incons.owx", "S3b_owx_cr_unsound_incons.owx"] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let j = km_json(args, &f);
            assert_eq!(j["consistent"], true, "{name} {args:?}: {j}");
        }
    }

    // S3c: CRLF DataHasValue matches &#10; DataHasValue -> A <= B.
    let f3c = witness("S3c_owx_crlf_incomplete_sub.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f3c);
        assert_eq!(j["consistent"], true, "S3c {args:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(
                "http://ex.org/s3c#A".to_string(),
                "http://ex.org/s3c#B".to_string(),
            )]),
            "S3c {args:?}: {j}"
        );
    }

    // XML 1.0 §2.11: explicit char-ref &#13; is NOT normalized to \n, so line1&#13;line2 != line1&#10;line2 -> INCONS.
    let cr_charref = temp_file(
        "s3_cr_charref_preserved",
        "owx",
        br#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/s3cr">
  <Declaration><DataProperty IRI="http://ex.org/s3cr#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/s3cr#a"/></Declaration>
  <FunctionalDataProperty><DataProperty IRI="http://ex.org/s3cr#dp"/></FunctionalDataProperty>
  <DataPropertyAssertion><DataProperty IRI="http://ex.org/s3cr#dp"/><NamedIndividual IRI="http://ex.org/s3cr#a"/><Literal>line1&#13;line2</Literal></DataPropertyAssertion>
  <DataPropertyAssertion><DataProperty IRI="http://ex.org/s3cr#dp"/><NamedIndividual IRI="http://ex.org/s3cr#a"/><Literal>line1&#10;line2</Literal></DataPropertyAssertion>
</Ontology>"#,
    );
    let _c1 = Cleanup(cr_charref.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &cr_charref)["consistent"], false);

    // XML 1.0 §2.2: raw 0x01 control char in <Literal> and in CDATA MUST be refused (RC3).
    let raw_ctrl_lit = temp_file(
        "s3_raw_ctrl_lit",
        "owx",
        b"<?xml version=\"1.0\"?>\n\
<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ex.org/s3x\">\n\
  <Declaration><DataProperty IRI=\"http://ex.org/s3x#dp\"/></Declaration>\n\
  <Declaration><NamedIndividual IRI=\"http://ex.org/s3x#a\"/></Declaration>\n\
  <DataPropertyAssertion><DataProperty IRI=\"http://ex.org/s3x#dp\"/><NamedIndividual IRI=\"http://ex.org/s3x#a\"/><Literal>a\x01b</Literal></DataPropertyAssertion>\n\
</Ontology>",
    );
    let _c2 = Cleanup(raw_ctrl_lit.clone());
    km_expect_fail(&["classify", "--iris", "full"], &raw_ctrl_lit, 3);
    km_expect_fail(&["classify", "--lenient", "--iris", "full"], &raw_ctrl_lit, 3);

    let raw_ctrl_cdata = temp_file(
        "s3_raw_ctrl_cdata",
        "owx",
        b"<?xml version=\"1.0\"?>\n\
<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ex.org/s3c2\">\n\
  <Declaration><DataProperty IRI=\"http://ex.org/s3c2#dp\"/></Declaration>\n\
  <Declaration><NamedIndividual IRI=\"http://ex.org/s3c2#a\"/></Declaration>\n\
  <DataPropertyAssertion><DataProperty IRI=\"http://ex.org/s3c2#dp\"/><NamedIndividual IRI=\"http://ex.org/s3c2#a\"/><Literal><![CDATA[a\x01b]]></Literal></DataPropertyAssertion>\n\
</Ontology>",
    );
    let _c3 = Cleanup(raw_ctrl_cdata.clone());
    km_expect_fail(&["classify", "--iris", "full"], &raw_ctrl_cdata, 3);

    // XML 1.0 §3.3.3: raw tab/LF in attribute value folds to space, matching space in IRI in lenient mode.
    let attr_ws = temp_file(
        "s3_attr_ws_norm",
        "owx",
        b"<?xml version=\"1.0\"?>\n\
<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ex.org/s3w\">\n\
  <Declaration><Class IRI=\"http://ex.org/s3w#A\tB\"/></Declaration>\n\
  <Declaration><Class IRI=\"http://ex.org/s3w#C\"/></Declaration>\n\
  <SubClassOf><Class IRI=\"http://ex.org/s3w#A\nB\"/><Class IRI=\"http://ex.org/s3w#C\"/></SubClassOf>\n\
</Ontology>",
    );
    let _c4 = Cleanup(attr_ws.clone());
    let jw = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &attr_ws,
    );
    assert_eq!(jw["consistent"], true, "S3 attr ws: {jw}");
    assert_eq!(
        json_pair_set(&jw, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/s3w#A B".to_string(),
            "http://ex.org/s3w#C".to_string(),
        )]),
        "S3 attr ws: {jw}"
    );
}

#[test]
fn a31_s4_bcp47_witnesses_and_comprehensive_positive_negative_tags() {
    for name in [
        "S4a_bcp47_zh_Hans_CN_incons.ofn",
        "S4b_bcp47_zh_Hans_CN_incons.owx",
        "S4c_bcp47_de_1901_incons.ofn",
        "S4d_bcp47_art_lojban_incons.ofn",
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

    // Comprehensive positive RFC 5646 tags (scripts, numeric variants, extlangs, extensions,
    // private-use x/X, 5-8 letter primary languages, irregular & regular grandfathered in mixed case).
    let valid_tags = [
        "en", "EN", "en-US", "zh-Hans", "zh-Hant", "zh-Hans-CN", "zh-Hant-HK", "zh-Hant-TW",
        "sr-Cyrl", "sr-Latn-RS", "sr-Cyrl-ME", "uz-Latn-UZ", "az-Arab-IR", "he-latn", "el-latn",
        "es-419", "es-ES", "de-1901", "de-1996", "de-CH-1901", "de-AT-1996", "sl-rozaj",
        "sl-rozaj-biske", "sl-rozaj-biske-1994", "sl-nedis", "ca-valencia", "hy-arevmda",
        "zh-cmn-Hans-CN", "zh-yue-HK", "ar-afb", "sgn-ase", "en-US-u-ca-gregory",
        "de-DE-u-co-phonebk", "en-t-ja", "en-a-ext1-b-ext2-x-priv", "x-private", "X-CUSTOM-123",
        "en-x-custom", "qaa-x-test", "abcde", "abcdefgh",
        // All RFC 5646 irregular grandfathered tags
        "en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon",
        "i-lux", "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu",
        "sgn-BE-FR", "sgn-BE-NL", "sgn-CH-DE", "I-KLINGON", "en-gb-oed",
        // All RFC 5646 regular grandfathered tags
        "art-lojban", "ART-LOJBAN", "cel-gaulish", "no-bok", "no-nyn",
        "zh-guoyu", "zh-hakka", "zh-min", "zh-min-nan", "ZH-MIN-NAN", "zh-xiang",
    ];
    let mut ofn = String::from(
        "Prefix(:=<http://ex.org/bcp#>)\n\
Ontology(<http://ex.org/bcp>\n\
  Declaration(DataProperty(:dp))\n\
  Declaration(NamedIndividual(:a))\n",
    );
    for (i, tag) in valid_tags.iter().enumerate() {
        ofn.push_str(&format!("  DataPropertyAssertion(:dp :a \"v{i}\"@{tag})\n"));
    }
    ofn.push_str(")\n");
    let valid_file = temp_file("s4_valid_bcp47", "ofn", ofn.as_bytes());
    let _cv = Cleanup(valid_file.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &valid_file)["consistent"], true);

    // Negative malformed BCP 47 tags MUST be rejected (RC2) in strict mode.
    let invalid_tags = [
        "123", "a", "abcdefghi", "en-", "-en", "en--US", "en-12", "en-123456789",
        "x-", "en-a-", "i-klingon-extra", "en-GB-oed-extra", "en-Latn-Latn",
        "en-US-US", "en-123-456",
    ];
    for (i, tag) in invalid_tags.iter().enumerate() {
        let src = format!(
            "Prefix(:=<http://ex.org/bcpbad#>)\n\
Ontology(<http://ex.org/bcpbad>\n\
  Declaration(DataProperty(:dp))\n\
  Declaration(NamedIndividual(:a))\n\
  DataPropertyAssertion(:dp :a \"v\"@{tag})\n\
)\n"
        );
        let f = temp_file(&format!("s4_invalid_bcp47_{i}"), "ofn", src.as_bytes());
        let _c = Cleanup(f.clone());
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
    }
}

#[test]
fn a31_s5_s6_s7_s8_s9_witnesses_and_grammar_edges() {
    // S5: self-closing empty <Ontology .../> -> CONS.
    let f5 = witness("S5_owx_self_closing_empty_ontology.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f5);
        assert_eq!(j["consistent"], true, "S5 {args:?}: {j}");
    }

    // S6a & S6b: Turtle starting with <IRI> (.ttl) and Turtle starting with # (.owl).
    for name in ["S6a_ttl_starts_with_iri.ttl", "S6b_ttl_hash_comment_dot_owl.owl"] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let j = km_json(args, &f);
            assert_eq!(j["consistent"], true, "{name} {args:?}: {j}");
        }
    }

    // S6 extra: UTF-8 BOM across all 4 syntaxes, >8 KiB leading whitespace OWL/XML .owl,
    // lowercase SPARQL `prefix` in .owl, and `<IRI>` Turtle in .owl.
    let bom = b"\xEF\xBB\xBF";
    let mut ofn_bom = bom.to_vec();
    ofn_bom.extend_from_slice(
        b"Prefix(:=<http://ex.org/bom1#>)\nOntology(<http://ex.org/bom1> Declaration(Class(:A)))\n",
    );
    let f_ofn_bom = temp_file("s6_bom_ofn", "ofn", &ofn_bom);
    let _cb1 = Cleanup(f_ofn_bom.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &f_ofn_bom)["consistent"], true);

    let mut ttl_bom = bom.to_vec();
    ttl_bom.extend_from_slice(
        b"@prefix owl: <http://www.w3.org/2002/07/owl#> .\n<http://ex.org/bom2> a owl:Ontology .\n<http://ex.org/bom2#A> a owl:Class .\n",
    );
    let f_ttl_bom = temp_file("s6_bom_ttl", "ttl", &ttl_bom);
    let _cb2 = Cleanup(f_ttl_bom.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &f_ttl_bom)["consistent"], true);

    // Valid XML 1.0 prolog padding (> 8 KiB comment after `<?xml ...?>`) before `<Ontology>`
    // in a `.owl` file must sniff as OWL/XML (note: leading whitespace BEFORE `<?xml ...?>`
    // violates XML 1.0 §2.8 and is refused in Round 7 as `a14_owx_xmldecl_leading_space.owx`).
    let mut owx_pad = b"<?xml version=\"1.0\"?>\n<!-- ".to_vec();
    owx_pad.extend(std::iter::repeat(b' ').take(10_000));
    owx_pad.extend_from_slice(
        br#" --><Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/pad"><Declaration><Class IRI="http://ex.org/pad#A"/></Declaration></Ontology>"#,
    );
    let f_owx_pad = temp_file("s6_pad_owx", "owl", &owx_pad);
    let _cb3 = Cleanup(f_owx_pad.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &f_owx_pad)["consistent"], true);

    let f_ttl_lower = temp_file(
        "s6_lower_prefix_ttl",
        "owl",
        b"prefix owl: <http://www.w3.org/2002/07/owl#>\n<http://ex.org/lp> a owl:Ontology .\n<http://ex.org/lp#A> a owl:Class .\n",
    );
    let _cb4 = Cleanup(f_ttl_lower.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &f_ttl_lower)["consistent"], true);

    // S7: RDF/XML blank-node annotation in strict mode + 5x determinism with owl:inverseOf bnodes.
    let f7 = witness("S7_rdf_bnode_annotation_strict.rdf");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f7)["consistent"], true);

    let rdf_inv = temp_file(
        "s7_rdf_determinism_inverse",
        "rdf",
        br#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#">
  <owl:Ontology rdf:about="http://ex.org/s7d"/>
  <owl:ObjectProperty rdf:about="http://ex.org/s7d#p"/>
  <owl:Class rdf:about="http://ex.org/s7d#A">
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty>
          <rdf:Description>
            <owl:inverseOf rdf:resource="http://ex.org/s7d#p"/>
          </rdf:Description>
        </owl:onProperty>
        <owl:someValuesFrom>
          <owl:Class>
            <owl:intersectionOf rdf:parseType="Collection">
              <owl:Class rdf:about="http://ex.org/s7d#C"/>
              <owl:Class rdf:about="http://ex.org/s7d#D"/>
            </owl:intersectionOf>
          </owl:Class>
        </owl:someValuesFrom>
      </owl:Restriction>
    </rdfs:subClassOf>
    <rdfs:seeAlso><rdf:Description/></rdfs:seeAlso>
  </owl:Class>
  <owl:Class rdf:about="http://ex.org/s7d#B">
    <owl:equivalentClass>
      <owl:Restriction>
        <owl:onProperty>
          <rdf:Description>
            <owl:inverseOf rdf:resource="http://ex.org/s7d#p"/>
          </rdf:Description>
        </owl:onProperty>
        <owl:someValuesFrom rdf:resource="http://ex.org/s7d#C"/>
      </owl:Restriction>
    </owl:equivalentClass>
  </owl:Class>
  <owl:Class rdf:about="http://ex.org/s7d#C"/>
  <owl:Class rdf:about="http://ex.org/s7d#D"/>
</rdf:RDF>"#,
    );
    let _c7 = Cleanup(rdf_inv.clone());
    let mut outputs = BTreeSet::new();
    for _ in 0..5 {
        let out = clean_km()
            .args(["classify", "--iris", "full", rdf_inv.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "S7 determinism run failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(j["consistent"], true);
        assert!(
            json_pair_set(&j, "subsumptions")
                .contains(&("http://ex.org/s7d#A".into(), "http://ex.org/s7d#B".into())),
            "S7 inverseOf restriction must derive A <= B: {j}"
        );
        outputs.insert(out.stdout);
    }
    assert_eq!(outputs.len(), 1, "RDF/XML classify output must be 100% deterministic across 5 runs");

    // S8a & S8b: RFC 3987 IPv6 / IPvFuture valid & invalid cases.
    let f8a = witness("S8a_rfc3987_ipv6_valid_refused.ofn");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f8a)["consistent"], true);
    let f8b = witness("S8b_rfc3987_empty_brackets_accepted.ofn");
    km_expect_fail(&["classify", "--iris", "full"], &f8b, 2);

    let valid_iris = [
        "http://[::1]/A",
        "http://[::]/A",
        "http://[2001:db8::1]/A",
        "http://[2001:db8:85a3::8a2e:370:7334]/A",
        "http://[2001:db8:0:0:0:0:2:1]/A",
        "http://[::ffff:192.0.2.128]/A",
        "http://[fe80::1]/A",
        "http://[1:2:3:4:5:6::8]/A",
        "http://[1:2:3:4:5:6:7::]/A",
        "http://[v1.fe80::a+en1]/A",
        "http://[V1a.foo-bar]/A",
        "http://192.168.0.255/A",
    ];
    let mut ipv6_ofn = String::from("Ontology(<http://ex.org/ipv6>\n");
    for iri in valid_iris {
        ipv6_ofn.push_str(&format!("  Declaration(Class(<{iri}>))\n"));
    }
    ipv6_ofn.push_str(")\n");
    let f_ipv6_ok = temp_file("s8_ipv6_ok", "ofn", ipv6_ofn.as_bytes());
    let _c8ok = Cleanup(f_ipv6_ok.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &f_ipv6_ok)["consistent"], true);

    for (i, bad) in [
        "http://[]/A",
        "http://[:::]/A",
        "http://[2001:db8::1::2]/A",
        "http://[1:2:3:4:5:6:7:8:9]/A",
        "http://[1:2:3:4:5:6:7::8]/A",
        "http://[v.foo]/A",
        "http://[v1.]/A",
        "http://[gggg::1]/A",
    ]
    .iter()
    .enumerate()
    {
        let src = format!("Ontology(<http://ex.org/ipv6b>\n  Declaration(Class(<{bad}>))\n)\n");
        let f = temp_file(&format!("s8_ipv6_bad_{i}"), "ofn", src.as_bytes());
        let _c = Cleanup(f.clone());
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
    }

    // S9: SPARQL PN_LOCAL/PN_PREFIX consecutive dots `..` valid & trailing dot invalid;
    // OWX explicit rdf:langString with xml:lang accepted.
    let f9 = witness("S9_bnode_double_dot_valid.ofn");
    assert_eq!(km_json(&["classify", "--iris", "full"], &f9)["consistent"], true);

    let dd_ok = temp_file(
        "s9_double_dot_prefix_local",
        "ofn",
        b"Prefix(p..q:=<http://ex.org/s9p#>)\n\
Ontology(<http://ex.org/s9p>\n\
  Declaration(Class(p..q:a..b))\n\
  ClassAssertion(p..q:a..b _:x...y)\n\
)\n",
    );
    let _c9a = Cleanup(dd_ok.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &dd_ok)["consistent"], true);

    let dd_bad = temp_file(
        "s9_trailing_dot_bad",
        "ofn",
        b"Prefix(:=<http://ex.org/s9b#>)\n\
Ontology(<http://ex.org/s9b>\n\
  Declaration(Class(:A))\n\
  ClassAssertion(:A _:a..)\n\
)\n",
    );
    let _c9b = Cleanup(dd_bad.clone());
    km_expect_fail(&["classify", "--iris", "full"], &dd_bad, 2);

    let lang_str = temp_file(
        "s9_owx_rdf_langstring",
        "owx",
        br#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/s9l">
  <Declaration><DataProperty IRI="http://ex.org/s9l#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/s9l#a"/></Declaration>
  <FunctionalDataProperty><DataProperty IRI="http://ex.org/s9l#dp"/></FunctionalDataProperty>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/s9l#dp"/>
    <NamedIndividual IRI="http://ex.org/s9l#a"/>
    <Literal datatypeIRI="http://www.w3.org/1999/02/22-rdf-syntax-ns#langString" xml:lang="en">hi</Literal>
  </DataPropertyAssertion>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/s9l#dp"/>
    <NamedIndividual IRI="http://ex.org/s9l#a"/>
    <Literal xml:lang="en">hi</Literal>
  </DataPropertyAssertion>
</Ontology>"#,
    );
    let _c9c = Cleanup(lang_str.clone());
    assert_eq!(km_json(&["classify", "--iris", "full"], &lang_str)["consistent"], true);

    // Ensure R8 DTD expansion bomb refuses instantly even under high nesting.
    let bomb = temp_file(
        "r8_nested_bomb",
        "owx",
        br#"<?xml version="1.0"?>
<!DOCTYPE Ontology [
  <!ENTITY a "xxxxxxxxxx">
  <!ENTITY b "&a;&a;&a;&a;&a;&a;&a;&a;&a;&a;">
  <!ENTITY c "&b;&b;&b;&b;&b;&b;&b;&b;&b;&b;">
  <!ENTITY d "&c;&c;&c;&c;&c;&c;&c;&c;&c;&c;">
  <!ENTITY e "&d;&d;&d;&d;&d;&d;&d;&d;&d;&d;">
  <!ENTITY f "&e;&e;&e;&e;&e;&e;&e;&e;&e;&e;">
]>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/bomb">
  <Declaration><DataProperty IRI="http://ex.org/bomb#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/bomb#a"/></Declaration>
  <DataPropertyAssertion><DataProperty IRI="http://ex.org/bomb#dp"/><NamedIndividual IRI="http://ex.org/bomb#a"/><Literal>&f;</Literal></DataPropertyAssertion>
</Ontology>"#,
    );
    let _cbomb = Cleanup(bomb.clone());
    let start = Instant::now();
    km_expect_fail(&["classify", "--iris", "full"], &bomb, 3);
    assert!(start.elapsed().as_secs_f64() < 5.0);
}
