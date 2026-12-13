//! Regression suite for all Round 8 adversarial review witnesses (`tests/review-a30/`, D1-D12)
//! checked against HermiT's answers and KM's soundness/refusal contract.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

fn witness(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a30")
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

fn temp_file(stem: &str, ext: &str, contents: &str) -> PathBuf {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("km-review-a30-{}", std::process::id()));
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

fn km_session(cli_args: &[&str], jsonl: &str, extra_env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = clean_km();
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd
        .arg("incremental-source")
        .args(cli_args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let _ = child.stdin.as_mut().unwrap().write_all(jsonl.as_bytes());
    child.wait_with_output().unwrap()
}

#[test]
fn a30_d01_owx_ofn_injection_blocked_and_lt_in_iri_handled() {
    // D1a & D1b: IRI attribute injection inside AnnotationAssertion.
    // Strict: refused at reading (RC2). Lenient (Round 6 R3): malformed non-logical
    // annotation is warned & dropped -> CONS with 0 subs and 0 unsat (NEVER unsound
    // injection!). Logical-position IRI injection remains RC2 in BOTH strict and lenient.
    for name in [
        "d01a_owx_attr_iri_ofn_injection_subsumption.owx",
        "d01b_owx_attr_iri_ofn_injection_incons.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        let jl = km_json(&["classify", "--lenient", "--iris", "full"], &f);
        assert_eq!(jl["consistent"], true, "{name} lenient must be CONS: {jl}");
        assert!(json_str_set(&jl, "unsatisfiable").is_empty(), "{name}: {jl}");
        assert!(json_pair_set(&jl, "subsumptions").is_empty(), "{name}: {jl}");
    }
    let logical_iri_inj = temp_file(
        "d01_logical_iri_inj",
        "owx",
        r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/li">
  <Declaration><Class IRI="http://ex.org/li#A&gt;) SubClassOf(&lt;http://www.w3.org/2002/07/owl#Thing&gt; &lt;http://www.w3.org/2002/07/owl#Nothing&gt;) Declaration(Class(&lt;http://ex.org/li#B"/></Declaration>
</Ontology>"#,
    );
    let _c0 = Cleanup(logical_iri_inj.clone());
    km_expect_fail(&["classify", "--iris", "full"], &logical_iri_inj, 2);
    km_expect_fail(&["classify", "--lenient", "--iris", "full"], &logical_iri_inj, 2);

    // D1c & D1d: xml:lang injection inside AnnotationAssertion.
    // Strict: refused (RC2). Lenient: invalid annotation omitted -> CONS (0 subs),
    // matching HermiT, JFact, and Konclude.
    for name in [
        "d01c_owx_xml_lang_ofn_injection_subsumption.owx",
        "d01d_owx_xml_lang_ofn_injection_incons.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 2);
        let jl = km_json(&["classify", "--lenient", "--iris", "full"], &f);
        assert_eq!(jl["consistent"], true, "{name} lenient must be CONS: {jl}");
        assert!(json_str_set(&jl, "unsatisfiable").is_empty(), "{name}: {jl}");
        assert!(json_pair_set(&jl, "subsumptions").is_empty(), "{name}: {jl}");
    }

    // D1e: `<` inside IRI (BioPortal OPD-NAMBOBI).
    // Strict: refused (RC2, RFC 3987 violation; HermiT/JFact ERR).
    // Lenient: accepted -> CONS (A <= B), matching Konclude & OPD-NAMBOBI/input.ofn.
    let f1e = witness("d01e_owx_lt_in_iri_opd_nambobi.owx");
    km_expect_fail(&["classify", "--iris", "full"], &f1e, 2);
    let jl = km_json(&["classify", "--lenient", "--iris", "full"], &f1e);
    assert_eq!(jl["consistent"], true, "D1e lenient: {jl}");
    assert_eq!(
        json_pair_set(&jl, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d01d#A".to_string(),
            "http://ex.org/d01d#B".to_string(),
        )]),
        "D1e lenient: {jl}"
    );

    // Extra hardening: logical-axiom xml:lang injection and AnonymousIndividual nodeID
    // injection must also be blocked in both strict and lenient modes.
    let logical_lang_inj = temp_file(
        "d01_logical_lang_inj",
        "owx",
        r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/l">
  <Declaration><DataProperty IRI="http://ex.org/l#dp"/></Declaration>
  <Declaration><NamedIndividual IRI="http://ex.org/l#a"/></Declaration>
  <DataPropertyAssertion>
    <DataProperty IRI="http://ex.org/l#dp"/>
    <NamedIndividual IRI="http://ex.org/l#a"/>
    <Literal xml:lang="en) SubClassOf(owl:Thing owl:Nothing) DataPropertyAssertion(&lt;http://ex.org/l#dp&gt; &lt;http://ex.org/l#a&gt; &quot;y&quot;@en">hi</Literal>
  </DataPropertyAssertion>
</Ontology>"#,
    );
    let _c1 = Cleanup(logical_lang_inj.clone());
    km_expect_fail(&["classify", "--iris", "full"], &logical_lang_inj, 2);
    km_expect_fail(&["classify", "--lenient", "--iris", "full"], &logical_lang_inj, 2);

    let node_inj = temp_file(
        "d01_node_inj",
        "owx",
        r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/n">
  <Declaration><Class IRI="http://ex.org/n#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/n#B"/></Declaration>
  <AnnotationAssertion>
    <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#label"/>
    <AnonymousIndividual nodeID="_:a _:b) SubClassOf(owl:Thing owl:Nothing) AnnotationAssertion(rdfs:label _:c"/>
    <Literal>note</Literal>
  </AnnotationAssertion>
</Ontology>"#,
    );
    let _c2 = Cleanup(node_inj.clone());
    km_expect_fail(&["classify", "--iris", "full"], &node_inj, 2);
    let jn = km_json(&["classify", "--lenient", "--iris", "full"], &node_inj);
    assert_eq!(jn["consistent"], true, "nodeID injection lenient: {jn}");
    assert!(json_pair_set(&jn, "subsumptions").is_empty(), "nodeID injection lenient: {jn}");
}

#[test]
fn a30_d02_d03_d07_d08_owx_dtd_entities_and_charrefs() {
    // D2a: XML 1.0 §4.5 declaration-time char-ref (`<!ENTITY e1 "&#38;amp;">`)
    // expands to `&amp;` -> `&`, equal to `<Literal>&amp;</Literal>` -> CONS (HermiT/expat).
    let f2a = witness("d02a_owx_entity_charref_unsound_incons.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f2a);
        assert_eq!(j["consistent"], true, "D2a {args:?}: {j}");
    }

    // D2b: `<!ENTITY ns "d02b#"><!ENTITY ref "&#38;ns;">` -> `http://ex.org/d02b#A <= #B` (HermiT/expat).
    let f2b = witness("d02b_owx_entity_charref_wrong_iri.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        let j = km_json(args, &f2b);
        assert_eq!(j["consistent"], true, "D2b {args:?}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(
                "http://ex.org/d02b#A".to_string(),
                "http://ex.org/d02b#B".to_string(),
            )]),
            "D2b {args:?}: {j}"
        );
    }

    // D8: Round 6 fail-closed DTD policy refuses ALL external entity declarations
    // (`SYSTEM`/`PUBLIC`), even when shadowed by an earlier internal entity, with RC3.
    let f8 = witness("d08_owx_first_internal_then_external_entity.owx");
    for args in [
        &["classify", "--iris", "full"][..],
        &["classify", "--lenient", "--iris", "full"][..],
    ] {
        km_expect_fail(args, &f8, 3);
    }

    // D3: empty-entity billion-laughs bomb must be refused cleanly and instantly (RC3).
    let f3 = witness("d03_owx_empty_entity_bomb_hang.owx");
    let start = Instant::now();
    let err_s = km_expect_fail(&["classify", "--iris", "full"], &f3, 3);
    let err_l = km_expect_fail(&["classify", "--lenient", "--iris", "full"], &f3, 3);
    assert!(
        start.elapsed().as_secs_f64() < 5.0,
        "D3 took too long: {:?}",
        start.elapsed()
    );
    assert!(
        err_s.contains("entity") && err_l.contains("entity"),
        "D3 must report entity expansion budget: strict={err_s} lenient={err_l}"
    );

    // D7a & D7b: malformed XML 1.0 §4.1 char-refs and illegal XML 1.0 §2.2 control chars
    // must be refused at XML parsing (RC3) in both strict and lenient modes (HermiT/JFact ERR).
    for name in [
        "d07a_owx_strict_malformed_charref.owx",
        "d07b_owx_illegal_xml_ctrl_charref.owx",
    ] {
        let f = witness(name);
        km_expect_fail(&["classify", "--iris", "full"], &f, 3);
        km_expect_fail(&["classify", "--lenient", "--iris", "full"], &f, 3);
    }
}

#[test]
fn a30_d04_lenient_owlapi_bnode_with_hash_classifies_and_bare_hash_atom_refused() {
    // D4a & D4b: OWLAPI _:http://...#genid1 blank nodes must classify CONS (A <= B)
    // in lenient mode (matching HermiT, JFact, Konclude, and baseline m5/a19/merge2).
    for (name, ns) in [
        ("d04a_lenient_annotation_bnode_hash.ofn", "http://ex.org/d04a#"),
        ("d04b_lenient_axiom_bnode_hash.ofn", "http://ex.org/d04b#"),
    ] {
        let f = witness(name);
        let j = km_json(&["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"], &f);
        assert_eq!(j["consistent"], true, "{name}: {j}");
        assert_eq!(
            json_pair_set(&j, "subsumptions"),
            BTreeSet::from([(format!("{ns}A"), format!("{ns}B"))]),
            "{name}: {j}"
        );
    }

    // `#` glued directly onto a bare atom (like `:a#comment`) starts a comment
    // per W3C OWL 2 FSS: `:a` is parsed as `:a` (never misparsed as `:a#comment`),
    // so the two assertions refer to the same individual `:a` and derive INCONS
    // in both strict and lenient modes.
    let glued_hash = temp_file(
        "d04_glued_hash_atom",
        "ofn",
        "Prefix(:=<http://ex.org/gh#>)\n\
Ontology(<http://ex.org/gh>\n\
  Declaration(Class(:A))\n\
  Declaration(Class(:B))\n\
  SubClassOf(:A :B)\n\
  ClassAssertion(:A :a#comment\n)\n\
  ClassAssertion(ObjectComplementOf(:B) :a)\n\
)\n",
    );
    let _c = Cleanup(glued_hash.clone());
    let jgh_s = km_json(&["classify", "--iris", "full"], &glued_hash);
    assert_eq!(jgh_s["consistent"], false, "glued # strict must be INCONS: {jgh_s}");
    let jgh_l = km_json(&["classify", "--lenient", "--iris", "full"], &glued_hash);
    assert_eq!(jgh_l["consistent"], false, "glued # lenient must be INCONS: {jgh_l}");
}

#[test]
fn a30_d05_data_abox_finite_range_clashes_with_lang_literal() {
    let f5 = witness("d05_data_abox_litsuf_missing_at.ofn");
    // HermiT & JFact: INCONS.
    let j = km_json(&["classify", "--iris", "full"], &f5);
    assert_eq!(j["consistent"], false, "D5 classify: {j}");

    // `km ofn <ont> --meta <meta>` must report abox_inconsistent = true (matching m5/a19).
    let meta_path = temp_file("d05_meta", "json", "");
    let _c1 = Cleanup(meta_path.clone());
    let out = clean_km()
        .args([
            "ofn",
            f5.to_str().unwrap(),
            "--meta",
            meta_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "km ofn --meta failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let meta: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&meta_path).unwrap()).unwrap();
    assert_eq!(
        meta["abox_inconsistent"], true,
        "D5 abox_inconsistent must be true: {meta}"
    );
}

#[test]
fn a30_d06_spaced_and_comment_split_double_caret_rejected_strict() {
    let f6 = witness("d06_strict_spaced_comment_double_caret.ofn");
    // Strict mode: HermiT/JFact ERR; KM must reject (RC2).
    km_expect_fail(&["classify", "--iris", "full"], &f6, 2);
    // Lenient mode: drops both invalid DataPropertyAssertions -> CONS with note (matches m5/a19).
    let jl = km_json(&["classify", "--lenient", "--iris", "full"], &f6);
    assert_eq!(jl["consistent"], true, "D6 lenient: {jl}");
    assert!(
        !jl["lenient"].as_array().map_or(true, Vec::is_empty),
        "D6 lenient must record warning for dropped invalid axioms: {jl}"
    );
}

#[test]
fn a30_d09_self_closing_and_empty_iri_elements_accepted() {
    for (name, ns) in [
        ("d09a_owx_self_closing_iri_element.owx", "http://ex.org/d09a#"),
        ("d09b_owx_empty_iri_element.owx", "http://ex.org/d09b#"),
    ] {
        let f = witness(name);
        for args in [
            &["classify", "--iris", "full"][..],
            &["classify", "--lenient", "--iris", "full"][..],
        ] {
            let j = km_json(args, &f);
            assert_eq!(j["consistent"], true, "{name} {args:?}: {j}");
            assert_eq!(
                json_pair_set(&j, "subsumptions"),
                BTreeSet::from([(format!("{ns}A"), format!("{ns}B"))]),
                "{name} {args:?}: {j}"
            );
        }
    }
}

#[test]
fn a30_d10_lenient_diagnostic_does_not_blame_valid_lenient_iri() {
    let f10 = witness("d10_lenient_iri_plus_dgrule_bogus_warning.ofn");
    let j = km_json(&["classify", "--lenient", "--iris", "full"], &f10);
    assert_eq!(j["consistent"], true, "D10: {j}");
    assert_eq!(
        json_pair_set(&j, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d10#C[1]".to_string(),
            "http://ex.org/d10#B".to_string(),
        )]),
        "D10: {j}"
    );
    let notes = json_str_set(&j, "lenient");
    assert!(
        notes.iter().any(|n| n.contains("description-graph extensions")),
        "D10 must report accurate description-graph warning, got: {notes:?}"
    );
    assert!(
        !notes.iter().any(|n| n.contains("SPARQL_PnameLn")),
        "D10 must not emit bogus SPARQL_PnameLn warning: {notes:?}"
    );
}

#[test]
fn a30_d11_xml_sniffing_and_no_rdf_panic() {
    // D11a: OWL/XML with `<!-- ... rdf:RDF ... -->` -> CONS (A <= B), no panic!
    let f11a = witness("d11a_audit155_owx_rdf_comment_panic.owx");
    let j11a = km_json(&["classify", "--iris", "full"], &f11a);
    assert_eq!(j11a["consistent"], true, "D11a: {j11a}");
    assert_eq!(
        json_pair_set(&j11a, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d11a#A".to_string(),
            "http://ex.org/d11a#B".to_string(),
        )]),
        "D11a: {j11a}"
    );

    // Explicitly forcing --format rdfxml on OWL/XML must exit cleanly (RC3), never panic!
    km_expect_fail(&["classify", "--format", "rdfxml", "--iris", "full"], &f11a, 3);

    // D11b: RDF/XML with custom `r:RDF` prefix -> CONS (A <= B).
    let f11b = witness("d11b_audit155_rdfxml_custom_prefix_rc3.rdf");
    let j11b = km_json(&["classify", "--iris", "full"], &f11b);
    assert_eq!(j11b["consistent"], true, "D11b: {j11b}");
    assert_eq!(
        json_pair_set(&j11b, "subsumptions"),
        BTreeSet::from([(
            "http://ex.org/d11b#A".to_string(),
            "http://ex.org/d11b#B".to_string(),
        )]),
        "D11b: {j11b}"
    );
}

#[test]
fn a30_d12_incremental_utf8_prefix_cr_comment_reuse_and_iris_cli_validation() {
    // D12a & D12b: UTF-8 prefix (`à` = C3 A0) and CR-only `# comment\r` must keep
    // incremental module reuse instead of falling back to full_classify.
    for (label, r1_name, r2_name, ns) in [
        (
            "d12a_utf8_prefix",
            "d12a_session_utf8_prefix_rev1.ofn",
            "d12a_session_utf8_prefix_rev2.ofn",
            "http://ex.org/d12a#",
        ),
        (
            "d12b_cr_comment",
            "d12b_session_cr_comment_rev1.ofn",
            "d12b_session_cr_comment_rev2.ofn",
            "http://ex.org/d12b#",
        ),
    ] {
        let rev1 = std::fs::read_to_string(witness(r1_name)).unwrap();
        let rev2 = std::fs::read_to_string(witness(r2_name)).unwrap();
        let reqs = format!(
            "{}\n{}\n",
            serde_json::json!({"op": "replace", "functional_syntax": rev1}),
            serde_json::json!({"op": "replace", "functional_syntax": rev2}),
        );
        let out = km_session(&["--iris", "full"], &reqs, &[]);
        assert!(
            out.status.success(),
            "{label} --iris full failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let lines: Vec<serde_json::Value> = String::from_utf8(out.stdout)
            .unwrap()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines.len(), 2, "{label}: {lines:?}");
        assert_eq!(lines[0]["status"], "ok", "{label} rev1: {}", lines[0]);
        assert_eq!(lines[1]["status"], "ok", "{label} rev2: {}", lines[1]);
        assert_eq!(lines[0]["result"]["consistent"], true, "{label} rev1: {}", lines[0]);
        assert_eq!(lines[1]["result"]["consistent"], true, "{label} rev2: {}", lines[1]);
        assert_ne!(
            lines[1]["strategy"].as_str(),
            Some("full_classify"),
            "{label} rev2 lost incremental reuse: {}",
            lines[1]
        );
        let subs2 = json_pair_set(&lines[1]["result"], "subsumptions");
        assert_eq!(
            subs2,
            BTreeSet::from([
                (format!("{ns}A"), format!("{ns}B")),
                (format!("{ns}A"), format!("{ns}C")),
                (format!("{ns}B"), format!("{ns}C")),
            ]),
            "{label} rev2 subs: {subs2:?}"
        );
    }

    // D12b: --iris=full works; --iris bogus and KM_IRIS=bogus_mode exit 2.
    let ok_full = km_session(&["--iris=full"], "", &[]);
    assert!(ok_full.status.success(), "--iris=full failed");
    let bad_cli = km_session(&["--iris", "bogus_mode"], "", &[]);
    assert_eq!(bad_cli.status.code(), Some(2), "--iris bogus_mode must exit 2");
    let bad_cli_eq = km_session(&["--iris=bogus_mode"], "", &[]);
    assert_eq!(bad_cli_eq.status.code(), Some(2), "--iris=bogus_mode must exit 2");
    let bad_env = km_session(&[], "", &[("KM_IRIS", "bogus_mode")]);
    assert_eq!(bad_env.status.code(), Some(2), "KM_IRIS=bogus_mode must exit 2");
}

#[test]
fn a30_self_review_utf8_backslash_in_xsd_pattern_does_not_panic() {
    let f = temp_file(
        "self_review_utf8_pattern",
        "ofn",
        "Prefix(:=<http://ex.org/p#>)\n\
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
Ontology(<http://ex.org/p>\n\
  Declaration(DataProperty(:dp))\n\
  DataPropertyRange(:dp DatatypeRestriction(xsd:string xsd:pattern \"a\\\\é\\\\~b\"))\n\
)\n",
    );
    let _c = Cleanup(f.clone());
    // Must not panic (rc 0 or clean rc 2/3, never SIGABRT).
    let out = clean_km()
        .args(["classify", "--lenient", "--iris", "full", f.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.code().is_some(),
        "must not terminate via signal/panic: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn a30_self_review_lenient_owx_schemeless_genid_and_rebound_owl_probes() {
    // Real OBO/BioPortal OWX pattern (htn, BP-METADATA, MSV): delimiter-safe
    // schemeless `<_:genid...>` IRIs refused strict (RC2) and classified lenient.
    let owx = temp_file(
        "genid_owx",
        "owx",
        r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex.org/sr_genid">
  <Declaration><Class IRI="http://ex.org/sr_genid#A"/></Declaration>
  <Declaration><Class IRI="http://ex.org/sr_genid#B"/></Declaration>
  <Declaration><DataProperty IRI="_:genid-nodeid-1"/></Declaration>
  <AnnotationPropertyDomain>
    <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#comment"/>
    <IRI>_:genid12140</IRI>
  </AnnotationPropertyDomain>
  <SubClassOf><Class IRI="http://ex.org/sr_genid#A"/><Class IRI="http://ex.org/sr_genid#B"/></SubClassOf>
</Ontology>
"#,
    );
    let _c1 = Cleanup(owx.clone());
    km_expect_fail(&["classify", "--iris", "full"], &owx, 2);
    let j = km_json(&["classify", "--lenient", "--unknown-datatypes=free", "--iris", "full"], &owx);
    assert_eq!(j["consistent"], true, "lenient genid OWX: {j}");
    assert!(
        json_pair_set(&j, "subsumptions")
            .contains(&("http://ex.org/sr_genid#A".into(), "http://ex.org/sr_genid#B".into())),
        "lenient genid OWX missing A <= B: {j}"
    );

    // Ontology with no `owl:` prefix declaration (using `w3o:` for W3C OWL)
    // must still work with `--data-properties` and `--properties` probes.
    let no_owl_prefix = temp_file(
        "no_owl_prefix_probes",
        "ofn",
        "Prefix(:=<http://ex.org/rb#>)\n\
Prefix(w3o:=<http://www.w3.org/2002/07/owl#>)\n\
Ontology(<http://ex.org/rb>\n\
  Declaration(Class(:A))\n\
  Declaration(ObjectProperty(:r))\n\
  Declaration(ObjectProperty(:s))\n\
  Declaration(DataProperty(:dp1))\n\
  Declaration(DataProperty(:dp2))\n\
  SubObjectPropertyOf(w3o:topObjectProperty :r)\n\
  SubObjectPropertyOf(:r :s)\n\
  SubDataPropertyOf(:dp1 :dp2)\n\
)\n",
    );
    let _c2 = Cleanup(no_owl_prefix.clone());
    let jp = km_json(&["classify", "--properties", "--data-properties", "--iris", "full"], &no_owl_prefix);
    assert_eq!(jp["consistent"], true, "no-owl-prefix probes: {jp}");
    assert!(
        json_pair_set(&jp, "subdataproperties")
            .contains(&("http://ex.org/rb#dp1".into(), "http://ex.org/rb#dp2".into())),
        "no-owl-prefix missing dp1 <= dp2: {jp}"
    );
    assert!(
        json_str_set(&jp, "topproperties").contains("http://ex.org/rb#r"),
        "no-owl-prefix missing top property r: {jp}"
    );
}
