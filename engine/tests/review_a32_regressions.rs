//! Regression suite for all 24 Round 10 adversarial review witnesses
//! (`tests/review-a32/`: R1-R7 and S1-S12) verified against HermiT/JFact/Konclude
//! and Python expat answers.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a32")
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

#[test]
fn a32_r1_r2_rfc3987_iri_grammar_witnesses() {
    // R1: IPv4-prefixed ireg-name (https://192.168.1.1-host/A) is valid RFC 3987 -> CONS in strict & lenient.
    let r1 = witness("R1_ipv4_prefix_regname_valid_iri.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &r1);
        assert_eq!(j["consistent"], true, "R1 {args:?}: {j}");
    }

    // R2a & R2b: Non-ASCII IPvFuture (http://[v1.é]/A) violates RFC 3986 §3.2.2 -> strict RC2.
    for name in [
        "R2a_ipvfuture_nonascii_illegal_iri.owx",
        "R2b_ipvfuture_nonascii_illegal_iri.ofn",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        let jl = km_json(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
        );
        assert_eq!(jl["consistent"], true, "{name} lenient: {jl}");
    }
}

#[test]
fn a32_r3_r4_lenient_owx_annotations_and_nodeid_witnesses() {
    // R3a & R3b: illegal `>` or LF in OWX annotation IRI -> strict RC2, lenient drops annotation -> CONS (A <= B).
    for (name, ns) in [
        ("R3a_owx_lenient_annot_gt_iri.owx", "http://ex.org/f2a#"),
        ("R3b_owx_lenient_axiom_ann_lf_iri.owx", "http://ex.org/f2b#"),
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        let j = km_json(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
        );
        assert_eq!(j["consistent"], true, "{name} lenient: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(format!("{ns}A"), format!("{ns}B"))]),
            "{name} lenient: {j}"
        );
        assert!(
            !j["lenient"].as_array().map_or(true, Vec::is_empty),
            "{name} must emit a lenient warning note: {j}"
        );
    }

    // R4: OWX <AnonymousIndividual nodeID="a#b"/> in logical axiom -> strict RC2, lenient alpha-renames -> CONS.
    let r4 = witness("R4_owx_lenient_nodeid_schemeless_hash.owx");
    km_expect_fail(&["classify", "--iris", "full"], &r4, 2);
    let j4 = km_json(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &r4,
    );
    assert_eq!(j4["consistent"], true, "R4 lenient: {j4}");
}

#[test]
fn a32_r5_r7_s3_s4_s5_s9_s10_xml_and_dtd_hardening_witnesses() {
    // R5: nested <bogus/> inside <Literal> -> cleanly refused RC3 in strict & lenient (never silently swallowed).
    let r5 = witness("R5_owx_nested_element_in_literal.owx");
    km_expect_fail(&["classify", "--iris", "full"], &r5, 3);
    km_expect_fail(
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
        &r5,
        3,
    );

    // R7a, R7b, R7c: ill-formed DOCTYPE -> cleanly refused RC3 in strict & lenient.
    for name in [
        "R7a_owx_doctype_trailing_garbage.owx",
        "R7b_owx_double_doctype.owx",
        "R7c_owx_doctype_comment_double_hyphen.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 3);
        km_expect_fail(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
            3,
        );
    }

    // S3 (entity containing markup) and S4 (<!ATTLIST> defaults) -> cleanly refused RC3 (never unsound).
    for name in [
        "S3_owx_entity_markup_axiom_silently_dropped.owx",
        "S4_owx_attlist_default_datatype_unsound.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 3);
        km_expect_fail(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
            3,
        );
    }

    // S5: RDF/XML billion laughs DTD bomb -> fast budget refusal RC3 (< 2s) in strict & lenient.
    let s5 = witness("S5_rdfxml_billion_laughs_hang.rdf");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let t0 = Instant::now();
        km_expect_fail(args, &s5, 3);
        assert!(
            t0.elapsed().as_secs_f64() < 2.0,
            "S5 RDF/XML DTD bomb took too long ({:?})",
            t0.elapsed()
        );
    }

    // S9 (oxrdfxml nested relative xml:base) & S10 (quick_xml '>' in DTD entity): clean RC3 refusals.
    for name in [
        "S9_rdfxml_nested_relative_xml_base.rdf",
        "S10_owx_dtd_gt_rbracket_valid_xml_refused.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 3);
        km_expect_fail(
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"],
            &f,
            3,
        );
    }
}

#[test]
fn a32_s1_s6_s7_s8_s11_s12_builtin_properties_plainliteral_and_turtle_witnesses() {
    // S1: EquivalentDataProperties(:dp owl:bottomDataProperty) + DataPropertyAssertion + topObjectProperty -> INCONS.
    let s1 = witness("S1_botdp_equiv_universal_role_unsound.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &s1);
        assert_eq!(j["consistent"], false, "S1 {args:?}: {j}");
    }

    // S6: ObjectMinCardinality(1 owl:bottomObjectProperty :B) is valid OWL 2 DL (§11.1) -> INCONS in strict & lenient.
    let s6 = witness("S6_botop_mincard1_valid_dl_unsound_lenient.ofn");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &s6);
        assert_eq!(j["consistent"], false, "S6 {args:?}: {j}");
    }

    // S7: <Literal datatypeIRI="...rdf#PlainLiteral">hello</Literal> without xml:lang -> INCONS in strict & lenient.
    let s7 = witness("S7_owx_plainliteral_no_lang_unsound_lenient.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &s7);
        assert_eq!(j["consistent"], false, "S7 {args:?}: {j}");
    }

    // S8 & S11: NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :b) -> CONS in strict & lenient.
    for name in [
        "S8_lenient_refuses_valid_strict_cons.ofn",
        "S11_botop_neg_assert_valid_dl_refused.ofn",
    ] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
        ] {
            let j = km_json(args, &f);
            assert_eq!(j["consistent"], true, "{name} {args:?}: {j}");
        }
    }

    // S12: Turtle owl:versionIRI before rdf:type owl:Ontology -> CONS (A <= B) in strict & lenient.
    let s12 = witness("S12_rdf_versioniri_before_ontology_type.ttl");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &s12);
        assert_eq!(j["consistent"], true, "S12 {args:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(
                "http://ex.org/e6e#A".to_string(),
                "http://ex.org/e6e#B".to_string(),
            )]),
            "S12 {args:?}: {j}"
        );
    }

    // S12 multi-header regression (BioPortal WIKIPATHWAYS.owl): two `rdf:type owl:Ontology`
    // subjects where the first carries `owl:versionIRI` must consume the `owl:versionIRI`
    // triple cleanly without leaving an unmapped simple triple.
    let td_s12 = std::env::temp_dir().join(format!("km_r6_s12_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&td_s12);
    let multi_ont = td_s12.join("multi_ontology_viri.ttl");
    std::fs::write(
        &multi_ont,
        "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n\
         @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n\
         <http://ex.org/wp#> a owl:Ontology ; owl:versionIRI <http://ex.org/wp.owl> .\n\
         <http://ex.org/wpTypes#> a owl:Ontology .\n\
         <http://ex.org/wp#A> a owl:Class ; rdfs:subClassOf <http://ex.org/wp#B> .\n\
         <http://ex.org/wp#B> a owl:Class .\n",
    )
    .unwrap();
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &multi_ont);
        assert_eq!(j["consistent"], true, "S12 multi-ont {args:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(
                "http://ex.org/wp#A".to_string(),
                "http://ex.org/wp#B".to_string(),
            )]),
            "S12 multi-ont {args:?}: {j}"
        );
    }
    let _ = std::fs::remove_dir_all(&td_s12);
}

#[test]
fn a32_r6_s2a_s2b_explain_witnesses() {
    // R6: km explain under lenient full repair must return exact user axioms (no synthetic value_blind axiom).
    let r6 = witness("R6_explain_lenient_synthetic_axiom_leak.ofn");
    for extra in [&[][..], &["--lenient"][..]] {
        let mut cmd = clean_km();
        cmd.arg("explain").args(extra).arg(&r6).arg("inconsistent");
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "R6 explain {extra:?} failed (rc={:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let rep: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rep["status"], "entailed", "R6 {extra:?}: {rep}");
        let axioms: BTreeSet<String> = rep["justifications"][0]["axioms"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a["functionalSyntax"].as_str().unwrap().to_string())
            .collect();
        assert_eq!(
            axioms,
            BTreeSet::from([
                "DataPropertyDomain(:p owl:Nothing)".to_string(),
                "DataPropertyAssertion(:p :a \"hello\")".to_string(),
            ]),
            "R6 {extra:?} leaked synthetic axiom: {rep}"
        );
    }

    // S2a: DatatypeDefinition ontology -> km explain subclass :A :B succeeds with [SubClassOf(:A :B)] (never RC=1).
    let s2a = witness("S2a_explain_datatype_def_crash.ofn");
    for extra in [&[][..], &["--lenient"][..]] {
        let mut cmd = clean_km();
        cmd.arg("explain")
            .args(extra)
            .arg(&s2a)
            .args(["subclass", ":A", ":B"]);
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "S2a explain {extra:?} failed (rc={:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let rep: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rep["status"], "entailed", "S2a {extra:?}: {rep}");
        let axioms: Vec<String> = rep["justifications"][0]["axioms"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a["functionalSyntax"].as_str().unwrap().to_string())
            .collect();
        assert_eq!(axioms, vec!["SubClassOf(:A :B)".to_string()], "S2a {extra:?}: {rep}");
    }

    // S2b: <⊥> under lenient mode must NOT fabricate entailed 0-axiom proof for unsatisfiable ⊥ or subclass ⊥ :B.
    let s2b = witness("S2b_explain_lenient_bottom_glyph_fabricates_proof.ofn");
    for query_args in [
        &["unsatisfiable", "⊥"][..],
        &["unsatisfiable", "<⊥>"][..],
        &["subclass", "⊥", ":B"][..],
        &["subclass", "<⊥>", ":B"][..],
    ] {
        let out = clean_km()
            .arg("explain")
            .arg("--lenient")
            .arg(&s2b)
            .args(query_args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "S2b explain {query_args:?} failed (rc={:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let rep: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rep["status"], "not-entailed", "S2b {query_args:?}: {rep}");
        assert!(
            rep["justifications"].as_array().unwrap().is_empty(),
            "S2b {query_args:?}: {rep}"
        );
    }
    // Strict mode on S2b refuses invalid IRI <⊥> with exit code 2 (matching classify).
    let out_strict = clean_km()
        .arg("explain")
        .arg(&s2b)
        .args(["unsatisfiable", "⊥"])
        .output()
        .unwrap();
    assert_eq!(
        out_strict.status.code(),
        Some(2),
        "S2b strict explain should exit 2: {}",
        String::from_utf8_lossy(&out_strict.stderr)
    );

    // Regression: universal-definer elimination must not orphan a declared class whose
    // only clause is `SubClassOf(:A ObjectMinCardinality(0 :r :B))` when paired with a
    // folded `NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :b)` and a data
    // assertion (bi_2832_mixed_valid).
    let td = std::env::temp_dir().join(format!("km_r6_extra_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&td);
    let min0_path = td.join("min0_botop_coverage.ofn");
    std::fs::write(
        &min0_path,
        "Prefix(:=<http://ex.org/m0#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://ex.org/m0>\n\
           Declaration(Class(:A)) Declaration(Class(:B))\n\
           Declaration(ObjectProperty(:r)) Declaration(DataProperty(:dp))\n\
           Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
           DataPropertyAssertion(:dp :a \"v\")\n\
           NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :b)\n\
           SubClassOf(:A ObjectMinCardinality(0 :r :B))\n)\n",
    )
    .unwrap();
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"][..],
    ] {
        let j = km_json(args, &min0_path);
        assert_eq!(j["consistent"], true, "min0_botop {args:?}: {j}");
    }

    // Regression: strict `km explain` on an ontology with a rule-independent ABox clash
    // plus an unsupported SWRL BuiltInAtom rule must agree with strict `km classify` (INCONS)
    // and return the exact minimal 3-axiom ABox clash justification.
    let rule_clash_path = td.join("strict_rule_clash_explain.ofn");
    std::fs::write(
        &rule_clash_path,
        "Prefix(:=<http://ex.org/rc#>)\nPrefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://ex.org/rc>\n\
           Declaration(Class(:A)) Declaration(Class(:B)) Declaration(NamedIndividual(:x))\n\
           DisjointClasses(:A :B)\n\
           ClassAssertion(:A :x)\n\
           ClassAssertion(:B :x)\n\
           DLSafeRule(Body(ClassAtom(:A Variable(:v)) BuiltInAtom(swrlb:greaterThan Variable(:v) \"0\"^^xsd:integer)) Head(ClassAtom(:B Variable(:v))))\n)\n",
    )
    .unwrap();
    let j_rc = km_json(&["classify", "--iris", "full"], &rule_clash_path);
    assert_eq!(j_rc["consistent"], false, "rule_clash classify: {j_rc}");
    for extra in [&[][..], &["--lenient"][..]] {
        let out = clean_km()
            .arg("explain")
            .args(extra)
            .arg("--max-justifications")
            .arg("1")
            .arg(&rule_clash_path)
            .arg("inconsistent")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "rule_clash explain {extra:?} failed (rc={:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let rep: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(rep["status"], "entailed", "rule_clash explain {extra:?}: {rep}");
        assert_eq!(
            rep["justifications"][0]["axiomCount"], 3,
            "rule_clash explain {extra:?} must minimize to exact 3 ABox axioms: {rep}"
        );
    }
    let _ = std::fs::remove_dir_all(&td);
}
