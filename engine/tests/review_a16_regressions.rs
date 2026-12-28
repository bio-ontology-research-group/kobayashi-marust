//! End-to-end regression tests for all 7 adversarial review-a16 witnesses
//! plus unified synthetic-entity tracking and lenient-mode rule audit checks:
//! * A16-1 (`a16_d1`): `realize::classify_extended` and `incremental-source`
//!   propagate lenient Skolem individuals via `frontend::synthetic` across
//!   subprocess `km ofn` (`KM_NO_INPROC_OFN=1` and >= 4 MiB inputs).
//! * A16-2 (`a16_d2`): `--export-model` never leaks synthetic ground-rule
//!   classes (`urn:km:ground-rule#__ground_assertion_0`) in element `"classes"`.
//! * A16-3 (`a16_d3`): `--export-model` and `abox_rows` use exact synthetic
//!   tracking with zero name-prefix filters, preserving user classes,
//!   individuals, and properties under `http://km.invalid/`.
//! * A16-4 (`a16_d4a..d4c`): `free_datatypes` handles `DataPropertyAtom`
//!   inside `DLSafeRule`, blocking unsound range and `DataAllValuesFrom`
//!   relaxation under `--lenient` and `--unknown-datatypes=free`.
//! * A16-5 (`a16_d5`): `parse.rs` preserves head-only object variables dropped
//!   when simplifying `ClassAtom(owl:Nothing Var)` or `ClassAtom(owl:Thing Var)`
//!   so empty-body rules remain vacuous when `N_I(O)` is empty.
//! * Extra lenient-mode rule audit: `closed_enumerations` declines when
//!   `DLSafeRule` is present so `EquivalentClasses(:X ObjectOneOf(:a))`
//!   retains `:X <= :D` entailed through rules.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn witness(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/review-a16")
        .join(name)
}

fn clean_km_cmd() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    cmd.env_remove("KM_ROUTE")
        .env_remove("KM_NO_IDLE_OBJECT_PROPERTIES")
        .env_remove("KM_NO_IDLE_DATA_PROPERTIES")
        .env_remove("KM_NO_IDLE_RULES")
        .env_remove("KM_NO_HT_RULES")
        .env_remove("KM_NO_RULE_CHAINS")
        .env_remove("KM_NO_DATA_RULE_TABLES")
        .env_remove("KM_NO_RULE_DATA_ATOMS")
        .env_remove("KM_NO_RULE_COMPONENTS")
        .env_remove("KM_NO_UNIVERSAL_ROLE_HUB")
        .env_remove("KM_JSON_GRAPH_EDGES")
        .env_remove("KM_LENIENT")
        .env_remove("KM_UNKNOWN_DATATYPES")
        .env_remove("KM_NO_INPROC_OFN")
        .env_remove("KM_SYNTHETIC_ENTITIES_FILE")
        .env_remove("KM_GROUND_RULE_COMPILED")
        .env_remove("KM_QUERY_EXCLUDE_FILE");
    cmd
}

fn run_km_path(
    path: &Path,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> std::process::Output {
    let mut cmd = clean_km_cmd();
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("classify");
    for arg in extra_args {
        cmd.arg(arg);
    }
    cmd.arg(path);
    cmd.output().expect("run km classify")
}

fn classify_path(
    label: &str,
    path: &Path,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> serde_json::Value {
    let out = run_km_path(path, extra_args, extra_env);
    assert!(
        out.status.success(),
        "{label} ({extra_args:?}, {extra_env:?}) failed with {:?}: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{label}: invalid JSON ({e}): {}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    assert_eq!(val["dropped"], 0, "{label}: unexpected dropped axioms: {val}");
    for u in val["unsatisfiable"].as_array().unwrap() {
        let s = u.as_str().unwrap();
        assert!(
            !s.contains("urn:km:internal:")
                && !s.contains("urn:km:ground-rule")
                && !s.contains("urn:km:lenient:"),
            "{label}: leaked synthetic class in unsatisfiable: {s}"
        );
    }
    for row in val["subsumptions"].as_array().unwrap() {
        for cell in row.as_array().unwrap() {
            let s = cell.as_str().unwrap();
            assert!(
                !s.contains("urn:km:internal:")
                    && !s.contains("urn:km:ground-rule")
                    && !s.contains("urn:km:lenient:"),
                "{label}: leaked synthetic class in subsumptions: {s}"
            );
        }
    }
    val
}

fn canon(s: &str) -> String {
    if let Some(rest) = s.strip_prefix("http://ex.org/a16#") {
        format!(":{rest}")
    } else if let Some(rest) = s.strip_prefix("http://ex.org/a16t#") {
        format!(":{rest}")
    } else {
        s.to_string()
    }
}

fn unsat(val: &serde_json::Value) -> BTreeSet<String> {
    val["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| canon(x.as_str().unwrap()))
        .collect()
}

fn pairs(val: &serde_json::Value) -> BTreeSet<(String, String)> {
    val["subsumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let arr = row.as_array().unwrap();
            (canon(arr[0].as_str().unwrap()), canon(arr[1].as_str().unwrap()))
        })
        .collect()
}

fn temp_file(tag: &str, ext: &str) -> PathBuf {
    let n = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!(
        "km-review-a16-{tag}-{}-{n}.{ext}",
        std::process::id()
    ))
}

fn read_export_lines(path: &Path) -> Vec<serde_json::Value> {
    let text = std::fs::read_to_string(path).expect("read export file");
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid export JSONL"))
        .collect()
}

fn assert_no_synthetic_in_export(label: &str, lines: &[serde_json::Value]) {
    for row in lines {
        match row["kind"].as_str() {
            Some("element") => {
                for c in row["classes"].as_array().into_iter().flatten() {
                    let s = c.as_str().unwrap();
                    assert!(
                        !s.contains("urn:km:ground-rule")
                            && !s.contains("__ground_assertion_")
                            && !s.contains("urn:km:internal:")
                            && !s.contains("urn:km:lenient:")
                            && !s.starts_with("http://km.invalid/top#")
                            && !s.starts_with("http://km.invalid/realize#")
                            && !s.starts_with("http://km.invalid/properties#")
                            && !s.starts_with("http://km.invalid/dataproperties#"),
                        "{label}: leaked synthetic class in exported element: {s}"
                    );
                }
                for ind in row["individuals"].as_array().into_iter().flatten() {
                    let s = ind.as_str().unwrap();
                    assert!(
                        !s.contains("urn:km:ground-rule")
                            && !s.contains("urn:km:internal:")
                            && !s.contains("urn:km:lenient:")
                            && !s.contains("positive-abox-quotient"),
                        "{label}: leaked synthetic individual in exported element: {s}"
                    );
                }
            }
            Some("edge") => {
                let r = row["role"].as_str().unwrap();
                assert!(
                    !r.contains("urn:km:ground-rule") && !r.contains("urn:km:internal:"),
                    "{label}: leaked synthetic role in exported edge: {r}"
                );
            }
            Some("witness") => {
                let c = row["class"].as_str().unwrap();
                assert!(
                    !c.contains("urn:km:ground-rule")
                        && !c.contains("__ground_assertion_")
                        && !c.contains("urn:km:internal:")
                        && !c.contains("urn:km:lenient:"),
                    "{label}: leaked synthetic class in exported witness: {c}"
                );
            }
            _ => {}
        }
    }
}

#[test]
fn a16_d1_lenient_extended_and_incremental_propagate_skolems_across_subprocesses() {
    let path = witness("a16_d1_lenient_extended_skolem_subproc.ofn");
    let expected_unsat = BTreeSet::from([":Bad".to_string()]);
    let modes: &[&[&str]] = &[
        &["--lenient"],
        &["--lenient", "--top"],
        &["--lenient", "--realize"],
        &["--lenient", "--properties"],
        &["--lenient", "--data-properties"],
        &[
            "--lenient",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
        ],
    ];
    for extra_env in [&[][..], &[("KM_NO_INPROC_OFN", "1")][..]] {
        for args in modes {
            let val = classify_path("a16_d1", &path, args, extra_env);
            assert_eq!(
                val["consistent"], true,
                "a16_d1 ({args:?}, {extra_env:?}) must be consistent; got {val}"
            );
            assert_eq!(
                unsat(&val),
                expected_unsat,
                "a16_d1 ({args:?}, {extra_env:?}) unsat mismatch; got {val}"
            );
            if let Some(types) = val["types"].as_array() {
                for row in types {
                    let s = row.to_string();
                    assert!(
                        !s.contains("km_lenient_anon") && !s.contains("urn:km:lenient:"),
                        "a16_d1 ({args:?}) leaked skolem in types: {s}"
                    );
                }
            }
        }
    }

    // Also test incremental-source under KM_LENIENT=1 + KM_NO_INPROC_OFN=1,
    // followed by a replace to confirm no skolem state leaks across revisions.
    let d1_text = std::fs::read_to_string(&path).expect("read a16_d1");
    let clean_next = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/after>
Declaration(Class(:A))
Declaration(Class(:Bad))
Declaration(NamedIndividual(:a))
SubClassOf(:Bad owl:Nothing)
ClassAssertion(:A :a)
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:Bad Variable(:x))))
)";
    let session_in = format!(
        "{}\n{}\n{}\n{}\n",
        serde_json::json!({"op": "init", "functional_syntax": d1_text}),
        serde_json::json!({"op": "classify"}),
        serde_json::json!({"op": "replace", "functional_syntax": clean_next}),
        serde_json::json!({"op": "classify"}),
    );
    let mut child = clean_km_cmd()
        .env("KM_LENIENT", "1")
        .env("KM_NO_INPROC_OFN", "1")
        .arg("incremental-source")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn km incremental-source");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(session_in.as_bytes())
        .expect("write incremental-source stdin");
    let output = child.wait_with_output().expect("wait incremental-source");
    assert!(
        output.status.success(),
        "incremental-source failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let replies: Vec<serde_json::Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid reply JSON"))
        .collect();
    assert_eq!(replies.len(), 4, "expected 4 JSONL replies: {replies:?}");
    assert_eq!(replies[1]["status"], "ok", "{:?}", replies[1]);
    assert_eq!(
        replies[1]["result"]["consistent"], true,
        "a16_d1 must be consistent in incremental-source: {:?}",
        replies[1]
    );
    assert_eq!(replies[3]["status"], "ok", "{:?}", replies[3]);
    assert_eq!(
        replies[3]["result"]["consistent"], false,
        "clean_next must be inconsistent after replace: {:?}",
        replies[3]
    );
}

/// Both inputs assert a data value. The check before publication reads no
/// data values, and after release 2.1.3 a structure it cannot check is not written:
/// the file is one `declined` line with `"checked": false`. Then there is no
/// structure to look at; when KM learns to check data values, the assertions
/// on the elements apply again.
fn export_declined_as_unverifiable(lines: &[serde_json::Value]) -> bool {
    let declined = lines[0]["status"] == "declined" && lines[0]["checked"] == false;
    if declined {
        assert_eq!(lines.len(), 1, "a declined export has no structure: {lines:?}");
    }
    declined
}

#[test]
fn a16_d2_export_model_never_leaks_ground_assertion_classes() {
    let path = witness("a16_d2_export_model_ground_assertion_leak.ofn");
    for extra_env in [&[][..], &[("KM_NO_INPROC_OFN", "1")][..]] {
        for mode_args in [&[][..], &["--top"][..], &["--realize"][..]] {
            let export_path = temp_file("d2", "jsonl");
            let export_str = export_path.to_string_lossy().into_owned();
            let mut args: Vec<&str> = mode_args.to_vec();
            args.push("--export-model");
            args.push(&export_str);
            let val = classify_path("a16_d2", &path, &args, extra_env);
            assert_eq!(val["consistent"], true, "{val}");
            let lines = read_export_lines(&export_path);
            let _ = std::fs::remove_file(&export_path);
            assert_no_synthetic_in_export("a16_d2", &lines);
            if export_declined_as_unverifiable(&lines) {
                continue;
            }
            assert_eq!(lines[0]["status"], "ok", "{lines:?}");
            let has_a_class = lines.iter().any(|r| {
                r["kind"] == "element"
                    && r["classes"].as_array().is_some_and(|cs| {
                        cs.iter()
                            .any(|c| c == "http://ex.org/a16#A" || c == ":A")
                    })
            });
            let has_a_ind = lines.iter().any(|r| {
                r["kind"] == "element"
                    && r["individuals"].as_array().is_some_and(|is| {
                        is.iter()
                            .any(|i| i == "http://ex.org/a16#a" || i == ":a")
                    })
            });
            assert!(has_a_class, "a16_d2 missing :A in exported model: {lines:?}");
            assert!(has_a_ind, "a16_d2 missing :a in exported model: {lines:?}");
        }
    }
}

#[test]
fn a16_d3_export_model_and_probes_preserve_user_km_invalid_iris() {
    // 1. Exact witness a16_d3: user class + individual under http://km.invalid/user#
    let path = witness("a16_d3_export_model_kminvalid_user_drop.ofn");
    for extra_env in [&[][..], &[("KM_NO_INPROC_OFN", "1")][..]] {
        for mode_args in [&[][..], &["--top"][..]] {
            let export_path = temp_file("d3", "jsonl");
            let export_str = export_path.to_string_lossy().into_owned();
            let mut args: Vec<&str> = mode_args.to_vec();
            args.push("--export-model");
            args.push(&export_str);
            let val = classify_path("a16_d3", &path, &args, extra_env);
            assert_eq!(val["consistent"], true, "{val}");
            let lines = read_export_lines(&export_path);
            let _ = std::fs::remove_file(&export_path);
            assert_no_synthetic_in_export("a16_d3", &lines);
            if export_declined_as_unverifiable(&lines) {
                continue;
            }
            assert_eq!(lines[0]["status"], "ok", "{lines:?}");
            let has_user_class = lines.iter().any(|r| {
                r["kind"] == "element"
                    && r["classes"].as_array().is_some_and(|cs| {
                        cs.iter().any(|c| c == "http://km.invalid/user#A")
                    })
            });
            let has_user_ind = lines.iter().any(|r| {
                r["kind"] == "element"
                    && r["individuals"].as_array().is_some_and(|is| {
                        is.iter().any(|i| i == "http://km.invalid/user#a")
                    })
            });
            assert!(
                has_user_class,
                "a16_d3 dropped user class http://km.invalid/user#A: {lines:?}"
            );
            assert!(
                has_user_ind,
                "a16_d3 dropped user individual http://km.invalid/user#a: {lines:?}"
            );
        }
    }

    // 2. Object-only ontology under http://km.invalid/user#:
    //    `--export-model` must pass `km check-model` (exit 0), and
    //    `--values --different --realize --properties --top` must preserve all entities.
    let obj_src = "\
Prefix(u:=<http://km.invalid/user#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://km.invalid/user/obj>
Declaration(Class(u:A))
Declaration(Class(u:B))
Declaration(ObjectProperty(u:r))
Declaration(NamedIndividual(u:a))
Declaration(NamedIndividual(u:b))
SubClassOf(u:A u:B)
ClassAssertion(u:A u:a)
ObjectPropertyAssertion(u:r u:a u:b)
DifferentIndividuals(u:a u:b)
)";
    let obj_ofn = temp_file("d3_obj", "ofn");
    let obj_export = temp_file("d3_obj", "jsonl");
    std::fs::write(&obj_ofn, obj_src).unwrap();
    let export_str = obj_export.to_string_lossy().into_owned();
    let val = classify_path(
        "d3_obj",
        &obj_ofn,
        &[
            "--realize",
            "--properties",
            "--top",
            "--values",
            "--different",
            "--export-model",
            &export_str,
        ],
        &[],
    );
    assert_eq!(val["consistent"], true, "{val}");
    let has_val = val["values"].as_array().unwrap().iter().any(|v| {
        v == &serde_json::json!(["u:r", "u:a", "u:b"])
            || v == &serde_json::json!([
                "http://km.invalid/user#r",
                "http://km.invalid/user#a",
                "http://km.invalid/user#b"
            ])
    });
    assert!(has_val, "missing value row for http://km.invalid/user#: {val}");
    let has_diff = val["different"].as_array().unwrap().iter().any(|v| {
        v == &serde_json::json!(["u:a", "u:b"])
            || v == &serde_json::json!([
                "http://km.invalid/user#a",
                "http://km.invalid/user#b"
            ])
    });
    assert!(has_diff, "missing different row for http://km.invalid/user#: {val}");
    let check = clean_km_cmd()
        .args(["check-model"])
        .arg(&obj_ofn)
        .arg(&obj_export)
        .output()
        .expect("run km check-model");
    let _ = std::fs::remove_file(&obj_ofn);
    let _ = std::fs::remove_file(&obj_export);
    assert!(
        check.status.success(),
        "km check-model rejected http://km.invalid/user# model ({:?}): stdout={} stderr={}",
        check.status.code(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );

    // 3. User class under http://km.invalid/ defining owl:topObjectProperty + rule:
    //    named_role_bound must NOT skip it as if it were a synthetic probe.
    let nrb_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/nrb_kminvalid>
Declaration(Class(<http://km.invalid/user#P>))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:Bad))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
EquivalentClasses(<http://km.invalid/user#P> ObjectSomeValuesFrom(owl:topObjectProperty :B))
SubClassOf(:A ObjectSomeValuesFrom(:r :B))
SubClassOf(:Bad owl:Nothing)
ClassAssertion(:A :a)
DLSafeRule(Body(ClassAtom(<http://km.invalid/user#P> Variable(:x))) Head(ClassAtom(:Bad Variable(:x))))
)";
    let nrb_ofn = temp_file("d3_nrb", "ofn");
    std::fs::write(&nrb_ofn, nrb_src).unwrap();
    let nrb_val = classify_path("d3_nrb", &nrb_ofn, &[], &[]);
    let _ = std::fs::remove_file(&nrb_ofn);
    assert_eq!(
        nrb_val["consistent"], false,
        "http://km.invalid/user#P equivalence with owl:topObjectProperty must fire rule: {nrb_val}"
    );

    // 4. User ontology naming `<http://km.invalid/dataproperties#free>` with `--data-properties`:
    //    (a) A user literal typed `<http://km.invalid/dataproperties#free>` must NEVER be
    //        mistaken for a synthetic data-property probe (neither strict nor lenient accepts
    //        it by prefix; both refuse cleanly with rc=3).
    //    (b) When the user occupies `<http://km.invalid/dataproperties#free>` as a declared
    //        datatype alongside valid OWL 2 literals, `--data-properties` renames its probe
    //        namespace (`dataproperties1#`), succeeds, and reports `:dp1 <= :dp2`.
    let dp_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/a16t/dp_kminvalid>
Declaration(Datatype(<http://km.invalid/dataproperties#free>))
Declaration(DataProperty(:dp1))
Declaration(DataProperty(:dp2))
Declaration(NamedIndividual(:a))
SubDataPropertyOf(:dp1 :dp2)
DataPropertyAssertion(:dp1 :a \"v\"^^<http://km.invalid/dataproperties#free>)
)";
    let dp_ofn = temp_file("d3_dp", "ofn");
    std::fs::write(&dp_ofn, dp_src).unwrap();
    for mode in [
        &["--unknown-datatypes=free", "--data-properties"][..],
        &["--lenient", "--unknown-datatypes=free", "--data-properties"][..],
    ] {
        let out = run_km_path(&dp_ofn, mode, &[]);
        assert_eq!(
            out.status.code(),
            Some(3),
            "user <http://km.invalid/dataproperties#free> literal must not be treated as a probe ({mode:?}): stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = std::fs::remove_file(&dp_ofn);

    let dp_coll_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/a16t/dp_kminvalid_coll>
Declaration(Datatype(<http://km.invalid/dataproperties#free>))
Declaration(DataProperty(:dp1))
Declaration(DataProperty(:dp2))
Declaration(NamedIndividual(:a))
SubDataPropertyOf(:dp1 :dp2)
DataPropertyAssertion(:dp1 :a \"hello\"^^xsd:string)
)";
    let dp_coll_ofn = temp_file("d3_dp_coll", "ofn");
    std::fs::write(&dp_coll_ofn, dp_coll_src).unwrap();
    let dp_val = classify_path(
        "d3_dp_coll",
        &dp_coll_ofn,
        &["--unknown-datatypes=free", "--data-properties"],
        &[],
    );
    let _ = std::fs::remove_file(&dp_coll_ofn);
    assert_eq!(dp_val["consistent"], true, "{dp_val}");
    assert!(
        dp_val["subdataproperties"]
            .as_array()
            .unwrap()
            .iter()
            .any(|row| row == &serde_json::json!([":dp1", ":dp2"])
                || row
                    == &serde_json::json!([
                        "http://ex.org/a16t#dp1",
                        "http://ex.org/a16t#dp2"
                    ])),
        "expected :dp1 <= :dp2 in subdataproperties: {dp_val}"
    );
    assert!(
        !dp_val.to_string().contains("dataproperties1#"),
        "renamed synthetic probe leaked in d3_dp_coll: {dp_val}"
    );

    // 5. Data-property probes alongside a DataPropertyAtom rule (S13 shape):
    //    `data_probe_datatypes` must propagate across `bigstack` and `rayon`
    //    threads into in-process `konclude_ht::bridge`, and colliding user
    //    classes under `urn:km:ground-rule#` must remain in the taxonomy.
    let s13_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(gr:=<urn:km:ground-rule#>)
Ontology(<http://ex.org/a16t/s13_bigstack_data_probe>
Declaration(Class(gr:__ground_assertion_0))
Declaration(Class(:B))
Declaration(ObjectProperty(:p))
Declaration(ObjectProperty(:q))
Declaration(DataProperty(:dp))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
SubClassOf(gr:__ground_assertion_0 :B)
DataPropertyAssertion(:dp :a \"hello\"^^xsd:string)
ObjectPropertyAssertion(:p :a :b)
DLSafeRule(Body(ObjectPropertyAtom(:p Variable(:x) Variable(:y)) DataPropertyAtom(:dp Variable(:x) \"hello\"^^xsd:string))
           Head(ObjectPropertyAtom(:q Variable(:x) Variable(:y))))
)";
    let s13_ofn = temp_file("d3_s13", "ofn");
    std::fs::write(&s13_ofn, s13_src).unwrap();
    let s13_out = run_km_path(
        &s13_ofn,
        &[
            "--iris",
            "full",
            "--top",
            "--realize",
            "--properties",
            "--data-properties",
        ],
        &[],
    );
    let _ = std::fs::remove_file(&s13_ofn);
    assert!(
        s13_out.status.success(),
        "d3_s13 failed ({:?}): {}",
        s13_out.status.code(),
        String::from_utf8_lossy(&s13_out.stderr)
    );
    let s13_val: serde_json::Value =
        serde_json::from_slice(&s13_out.stdout).expect("valid JSON for d3_s13");
    assert_eq!(s13_val["consistent"], true, "{s13_val}");
    assert_eq!(s13_val["dropped"], 0, "{s13_val}");
    assert!(
        s13_val["subsumptions"].as_array().unwrap().iter().any(|row| {
            row == &serde_json::json!([
                "urn:km:ground-rule#__ground_assertion_0",
                "http://ex.org/a16t#B"
            ])
        }),
        "expected user gr:__ground_assertion_0 <= :B in S13 extended output: {s13_val}"
    );
    assert!(
        !s13_val.to_string().contains("__ground_assertion_1")
            && !s13_val.to_string().contains("http://km.invalid/"),
        "synthetic renamed class or probe leaked in S13: {s13_val}"
    );
}

#[test]
fn a16_d4_lenient_and_free_datatypes_preserve_rule_data_property_conflicts() {
    for name in [
        "a16_d4a_lenient_drt_free_datatypes_range.ofn",
        "a16_d4b_lenient_free_datatypes_head_dpa_direct.ofn",
        "a16_d4c_lenient_drt_free_datatypes_dataall.ofn",
    ] {
        let path = witness(name);
        for extra_env in [&[][..], &[("KM_NO_INPROC_OFN", "1")][..]] {
            for args in [
                &[][..],
                &["--lenient"][..],
                &["--lenient", "--unknown-datatypes=free"][..],
                &["--lenient", "--realize"][..],
                &["--lenient", "--data-properties"][..],
            ] {
                let val = classify_path(name, &path, args, extra_env);
                assert_eq!(
                    val["consistent"], false,
                    "{name} ({args:?}, {extra_env:?}) must be inconsistent; got {val}"
                );
            }
        }
    }
}

#[test]
fn a16_d5_empty_body_head_only_variables_are_vacuous_when_ni_empty() {
    let path = witness("a16_d5_emptybody_nothing_var_empty_ni.ofn");
    for extra_env in [&[][..], &[("KM_NO_INPROC_OFN", "1")][..]] {
        for args in [
            &[][..],
            &["--lenient"][..],
            &["--top"][..],
            &["--realize"][..],
        ] {
            let val = classify_path("a16_d5", &path, args, extra_env);
            assert_eq!(
                val["consistent"], true,
                "a16_d5 ({args:?}, {extra_env:?}) must be consistent when N_I is empty; got {val}"
            );
            assert!(unsat(&val).is_empty(), "{val}");
        }
    }

    // Adding one named individual makes the same rule inconsistent.
    let with_ind_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/d5_nonempty_ni>
Declaration(Class(:A))
Declaration(NamedIndividual(:a))
DLSafeRule(Body() Head(ClassAtom(owl:Nothing Variable(:y))))
)";
    let p_nonempty = temp_file("d5_nonempty", "ofn");
    std::fs::write(&p_nonempty, with_ind_src).unwrap();
    let v_nonempty = classify_path("d5_nonempty", &p_nonempty, &[], &[]);
    let _ = std::fs::remove_file(&p_nonempty);
    assert_eq!(
        v_nonempty["consistent"], false,
        "a16_d5 with N_I = {{:a}} must be inconsistent: {v_nonempty}"
    );

    // Multi-atom head with owl:Nothing(?y) and ClassAtom(:A ?z), N_I empty -> consistent.
    let multi_empty_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/d5_multi_empty>
Declaration(Class(:A))
DLSafeRule(Body() Head(ClassAtom(owl:Nothing Variable(:y)) ClassAtom(:A Variable(:z))))
)";
    let p_multi = temp_file("d5_multi", "ofn");
    std::fs::write(&p_multi, multi_empty_src).unwrap();
    let v_multi = classify_path("d5_multi", &p_multi, &[], &[]);
    let _ = std::fs::remove_file(&p_multi);
    assert_eq!(
        v_multi["consistent"], true,
        "multi-atom empty-body Nothing(?y) with empty N_I must be consistent: {v_multi}"
    );

    // owl:Thing(?y) beside DataRangeAtom(xsd:string "3"^^xsd:integer), N_I empty -> consistent.
    let top_data_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://ex.org/a16t/d5_top_data_empty>
Declaration(Class(:A))
DLSafeRule(Body() Head(ClassAtom(owl:Thing Variable(:y)) DataRangeAtom(xsd:string \"3\"^^xsd:integer)))
)";
    let p_td = temp_file("d5_top_data", "ofn");
    std::fs::write(&p_td, top_data_src).unwrap();
    let v_td = classify_path("d5_top_data", &p_td, &[], &[]);
    let _ = std::fs::remove_file(&p_td);
    assert_eq!(
        v_td["consistent"], true,
        "empty-body Thing(?y) + false DataRangeAtom with empty N_I must be consistent: {v_td}"
    );
}

#[test]
fn lenient_closed_enumerations_preserves_rule_entailed_subsumptions() {
    for (tag, src) in [
        (
            "empty_body_rule",
            "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/closed_enum_rule_1>
Declaration(Class(:X))
Declaration(Class(:D))
Declaration(NamedIndividual(:a))
EquivalentClasses(:X ObjectOneOf(:a))
DLSafeRule(Body() Head(ClassAtom(:D Variable(:x))))
)",
        ),
        (
            "superclass_body_rule",
            "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/closed_enum_rule_2>
Declaration(Class(:X))
Declaration(Class(:P))
Declaration(Class(:D))
Declaration(NamedIndividual(:a))
SubClassOf(:X :P)
EquivalentClasses(:X ObjectOneOf(:a))
DLSafeRule(Body(ClassAtom(:P Variable(:x))) Head(ClassAtom(:D Variable(:x))))
)",
        ),
    ] {
        let p = temp_file(tag, "ofn");
        std::fs::write(&p, src).unwrap();
        for args in [&[][..], &["--lenient"][..]] {
            let val = classify_path(tag, &p, args, &[]);
            assert_eq!(val["consistent"], true, "{tag} ({args:?}): {val}");
            assert!(
                pairs(&val).contains(&(":X".to_string(), ":D".to_string())),
                "{tag} ({args:?}) must entail :X <= :D; got {val}"
            );
        }
        let _ = std::fs::remove_file(&p);
    }

    // Disjunctive enumeration + rule (`X <= P v Q`, `X == {a}`, `P(?x) -> D(?x)`):
    // neither `X <= Q` nor `X <= D` is entailed in strict or `--lenient` mode.
    let disj_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/closed_enum_disj_rule>
Declaration(Class(:X))
Declaration(Class(:P))
Declaration(Class(:Q))
Declaration(Class(:D))
Declaration(NamedIndividual(:a))
SubClassOf(:X ObjectUnionOf(:P :Q))
EquivalentClasses(:X ObjectOneOf(:a))
DLSafeRule(Body(ClassAtom(:P Variable(:x))) Head(ClassAtom(:D Variable(:x))))
)";
    let p_disj = temp_file("disj_enum_rule", "ofn");
    std::fs::write(&p_disj, disj_src).unwrap();
    for args in [&[][..], &["--lenient"][..]] {
        let val = classify_path("disj_enum_rule", &p_disj, args, &[]);
        assert_eq!(val["consistent"], true, "{args:?}: {val}");
        let subs = pairs(&val);
        assert!(
            !subs.contains(&(":X".to_string(), ":Q".to_string())),
            "disj_enum_rule ({args:?}) must not entail :X <= :Q: {val}"
        );
        assert!(
            !subs.contains(&(":X".to_string(), ":D".to_string())),
            "disj_enum_rule ({args:?}) must not entail :X <= :D: {val}"
        );
    }
    let _ = std::fs::remove_file(&p_disj);

    // Disjunctive `Thing <= Q v D` + closed enumeration `X == {a}` + rule
    // `Q(?x) -> R(?x)`: `S` forces `a in N <= not Q`, so `S'` derives false
    // `X <= D`. The single-run closed-enum certificate must reject `S'` and
    // fall back cleanly so `--lenient` matches strict (neither `X <= D` nor
    // `X <= R`).
    let top_disj_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/closed_enum_top_disj_rule>
Declaration(Class(:X))
Declaration(Class(:Q))
Declaration(Class(:D))
Declaration(Class(:R))
Declaration(NamedIndividual(:a))
SubClassOf(owl:Thing ObjectUnionOf(:Q :D))
EquivalentClasses(:X ObjectOneOf(:a))
DLSafeRule(Body(ClassAtom(:Q Variable(:x))) Head(ClassAtom(:R Variable(:x))))
)";
    let p_top_disj = temp_file("top_disj_enum_rule", "ofn");
    std::fs::write(&p_top_disj, top_disj_src).unwrap();
    for args in [&[][..], &["--lenient"][..]] {
        let val = classify_path("top_disj_enum_rule", &p_top_disj, args, &[]);
        assert_eq!(val["consistent"], true, "{args:?}: {val}");
        let subs = pairs(&val);
        assert!(
            !subs.contains(&(":X".to_string(), ":D".to_string())),
            "top_disj_enum_rule ({args:?}) must not entail :X <= :D: {val}"
        );
        assert!(
            !subs.contains(&(":X".to_string(), ":R".to_string())),
            "top_disj_enum_rule ({args:?}) must not entail :X <= :R: {val}"
        );
    }
    let _ = std::fs::remove_file(&p_top_disj);

    // Positive single-run closed-enum idle rule: `X == {a, b}`, `X <= P`,
    // `P <= SuperP`, idle property rule `r(?x,?y) -> Q(?x)`. Both strict and
    // `--lenient` must derive exact `X <= P`, `X <= SuperP`, `P <= SuperP`
    // and NOT `X <= Q`.
    let idle_enum_src = "\
Prefix(:=<http://ex.org/a16t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/a16t/closed_enum_idle_prop_rule>
Declaration(Class(:X))
Declaration(Class(:P))
Declaration(Class(:SuperP))
Declaration(Class(:Q))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
SubClassOf(:X :P)
SubClassOf(:P :SuperP)
EquivalentClasses(:X ObjectOneOf(:a :b))
DifferentIndividuals(:a :b)
DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:y))) Head(ClassAtom(:Q Variable(:x))))
)";
    let p_idle_enum = temp_file("idle_enum_rule", "ofn");
    std::fs::write(&p_idle_enum, idle_enum_src).unwrap();
    for args in [&[][..], &["--lenient"][..]] {
        let val = classify_path("idle_enum_rule", &p_idle_enum, args, &[]);
        assert_eq!(val["consistent"], true, "{args:?}: {val}");
        let subs = pairs(&val);
        assert!(
            subs.contains(&(":X".to_string(), ":P".to_string()))
                && subs.contains(&(":X".to_string(), ":SuperP".to_string()))
                && subs.contains(&(":P".to_string(), ":SuperP".to_string())),
            "idle_enum_rule ({args:?}) missing told/transitive subsumptions: {val}"
        );
        assert!(
            !subs.contains(&(":X".to_string(), ":Q".to_string())),
            "idle_enum_rule ({args:?}) must not entail :X <= :Q: {val}"
        );
    }
    let timed = run_km_path(&p_idle_enum, &["--lenient"], &[("KM_TIMING", "1")]);
    assert!(timed.status.success());
    let stderr = String::from_utf8_lossy(&timed.stderr);
    assert!(
        stderr.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "idle_enum_rule should use single-run closed-enum exact path, stderr: {stderr}"
    );
    let _ = std::fs::remove_file(&p_idle_enum);
}
