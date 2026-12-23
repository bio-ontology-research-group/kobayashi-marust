//! Independent adversarial review test suite (agent a99) for agent a96's
//! SITBAC / GEO changes (commits `6215bfab7`, `900481cb5`, `5e682add3`, `69ada9161`).
//!
//! Covers:
//! 1. Killing surviving mutants from the 20-mutant campaign:
//!    - `M02`: `apply_rule_free_datatypes` must respect `!export_was_active`
//!      (`KM_EXPORT_MODEL_ACTIVE=1`).
//!    - `M03`: single-run closed-enums shortcut must respect `!closed_removed`
//!      when `fresh_class.is_none()` and an enumerated class has a non-told
//!      inferred superclass.
//!    - `M05`: `DisjointObjectProperties` with two non-bottom properties must
//!      not be excised as a tautology in `abox_quotient`.
//!    - `M15`: `ObjectMinCardinality(2 ...)` under negation must guard its role
//!      in `abox_quotient` guarded `pi`-pullback.
//!    - `M20`: `tbox_extension_evidence_exact` (`bridge.rs`) must still check
//!      each keyed value against non-keyed built-in datatypes.
//! 2. Adversarial regression coverage for Claims 1-5:
//!    - Claim 1: rule-free `free_datatypes` with `xsd:dateTime`/`xsd:dateTimeStamp`
//!      timezones, equal lexical forms, out-of-range facet clashes, and opaque
//!      `rdfs:Literal` values alongside dormant built-in rules.
//!    - Claim 2: `>= 4.3 MB` scaled tautology excision, non-tautology traps,
//!      punning, and undeclared classes under `--lenient`.
//!    - Claim 3: `>= 4.3 MB` scaled guarded `pi`-pullback covering IEEE 754
//!      specials (`NaN`, `-0.0`, `+0.0`, `INF`, `-INF`), `float` vs `double`
//!      disjointness, `DataMinCardinality 0|1|2`, qualified `DataMinCardinality 1`,
//!      nominal complement guards, forward/inverse guarded roles, and blank nodes.
//!    - Claim 4: conservative head-role rule elimination (classify & `--realize`)
//!      and non-conservative traps.
//!    - Claim 5: pre-`a96` `:q`-headed `release211_a73` fixture verified exact
//!      on both `classify` and `--realize`.
//! 3. `#[ignore]` reproducers for unfixed `a96` Defect #1 (`idle_rules.rs:907`:
//!    `ObjectPropertyChain` containing `owl:topObjectProperty` bypasses
//!    `tainted_roles`, producing unsound consistency and incomplete
//!    classification/realization on strict OWL 2 DL). Run with `-- --ignored`.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use kobayashi_marust::frontend::ofn_to_clauses;
use kobayashi_marust::konclude_ht::bridge::datatype_bridge_route_exact;
use kobayashi_marust::orchestrate::cb_to_ht::{self, HAtom};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_temp_path(tag: &str, ext: &str) -> std::path::PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "km-rel212-a99-{tag}-{}-{stamp}-{seq}.{ext}",
        std::process::id()
    ))
}

fn classify_with_env(
    tag: &str,
    source: &str,
    extra_args: &[&str],
    extra_env: &[(&str, &str)],
) -> Output {
    let input = unique_temp_path(tag, "ofn");
    std::fs::write(&input, source).expect("write test ontology");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_km"));
    for (k, _) in std::env::vars() {
        if k.starts_with("KM_") {
            cmd.env_remove(k);
        }
    }
    cmd.env("KM_THREADS", "1");
    let has_incompatible_edges = extra_args
        .iter()
        .any(|a| matches!(*a, "--realize" | "--properties" | "--top" | "--values"));
    if !has_incompatible_edges {
        cmd.env("KM_JSON_GRAPH_EDGES", "1");
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.args(["classify", "--route", "auto"])
        .args(extra_args)
        .arg(&input);
    let out = cmd.output().expect("spawn km classify");
    let _ = std::fs::remove_file(&input);
    out
}

fn parse_json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "invalid JSON ({err}): status={:?} stdout={} stderr={}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        )
    })
}

fn sub_set(v: &serde_json::Value) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    if let Some(arr) = v["subsumptions"].as_array() {
        for pair in arr {
            if let (Some(a), Some(b)) = (pair[0].as_str(), pair[1].as_str()) {
                out.insert((a.to_string(), b.to_string()));
            }
        }
    } else if let Some(obj) = v["subsumptions"].as_object() {
        for (a, bs) in obj {
            if let Some(list) = bs.as_array() {
                for b in list {
                    if let Some(bs) = b.as_str() {
                        out.insert((a.clone(), bs.to_string()));
                    }
                }
            }
        }
    }
    out
}

fn ind_types(v: &serde_json::Value, ind: &str) -> BTreeSet<String> {
    v["types"]
        .as_array()
        .unwrap_or(&Vec::new())
        .iter()
        .filter_map(|pair| {
            let arr = pair.as_array()?;
            (arr.first()?.as_str()? == ind)
                .then(|| arr.get(1)?.as_str().map(str::to_string))?
        })
        .collect()
}

/// Build a `>= 4.3 MB` (`> MIN_SOURCE_BYTES = 4_000_000`), `>= 17,000`-assertion
/// OWL 2 functional-syntax ontology that exercises `abox_quotient` live.
fn build_scaled_4mb_ontology(
    decls: &[&str],
    tbox: &[&str],
    abox_small: &[&str],
    n_pad: usize,
    pad_class: &str,
    pad_prop: Option<(&str, &str)>,
    use_bnodes: bool,
) -> String {
    let mut out = String::with_capacity(5_200_000);
    out.push_str(
        "Prefix(:=<http://example.org/a99s#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a99s>\n",
    );
    for line in decls {
        out.push_str(line);
        out.push('\n');
    }
    for line in tbox {
        out.push_str(line);
        out.push('\n');
    }
    for line in abox_small {
        out.push_str(line);
        out.push('\n');
    }
    const PAD_STEM: &str =
        "individual_padding_entity_with_very_long_unique_identifier_to_reliably_exceed_four_megabyte_abox_quotient_threshold_";
    for i in 0..n_pad {
        if use_bnodes {
            out.push_str(&format!("ClassAssertion({pad_class} _:{PAD_STEM}{i:05})\n"));
        } else {
            out.push_str(&format!("ClassAssertion({pad_class} :{PAD_STEM}{i:05})\n"));
        }
        if let Some((prop, dt)) = pad_prop {
            let lit = match dt {
                "xsd:double" => format!("\"{i}.5\"^^xsd:double"),
                "xsd:float" => format!("\"{i}.25\"^^xsd:float"),
                "xsd:float_specials" => match i % 6 {
                    0 => "\"NaN\"^^xsd:float".to_string(),
                    1 => "\"-0.0\"^^xsd:float".to_string(),
                    2 => "\"+0.0\"^^xsd:float".to_string(),
                    3 => "\"INF\"^^xsd:float".to_string(),
                    4 => "\"-INF\"^^xsd:float".to_string(),
                    _ => format!("\"{i}.25\"^^xsd:float"),
                },
                "xsd:double_specials" => match i % 6 {
                    0 => "\"NaN\"^^xsd:double".to_string(),
                    1 => "\"-0.0\"^^xsd:double".to_string(),
                    2 => "\"+0.0\"^^xsd:double".to_string(),
                    3 => "\"INF\"^^xsd:double".to_string(),
                    4 => "\"-INF\"^^xsd:double".to_string(),
                    _ => format!("\"{i}.5\"^^xsd:double"),
                },
                "xsd:integer" => format!("\"{i}\"^^xsd:integer"),
                _ => format!("\"{i}\"^^{dt}"),
            };
            if use_bnodes {
                out.push_str(&format!(
                    "DataPropertyAssertion({prop} _:{PAD_STEM}{i:05} {lit})\n"
                ));
            } else {
                out.push_str(&format!(
                    "DataPropertyAssertion({prop} :{PAD_STEM}{i:05} {lit})\n"
                ));
            }
        }
    }
    out.push_str(")\n");
    assert!(
        out.len() >= 4_100_000,
        "scaled fixture must exceed MIN_SOURCE_BYTES (4 MB), got {} bytes",
        out.len()
    );
    out
}

// ===========================================================================
// 1. Surviving mutant killers (M02, M03, M05, M15, M20)
// ===========================================================================

/// Kills `M02_mod_ignore_export_active_in_rule_free_dt`:
/// When `KM_EXPORT_MODEL_ACTIVE=1`, `idle_rules` must NOT apply
/// `free_datatypes::encode` to the rule-free probe source.
#[test]
fn a99_kills_m02_rule_free_dt_respects_export_model_active() {
    let src = r#"Prefix(:=<http://example.org/a99_m02#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a99_m02>
  Declaration(Class(:Dormant))
  Declaration(Class(:Bad))
  Declaration(DataProperty(:hasDate))
  Declaration(NamedIndividual(:d1))
  FunctionalDataProperty(:hasDate)
  DataPropertyRange(:hasDate xsd:date)
  DataPropertyAssertion(:hasDate :d1 "2008-03-27"^^xsd:date)
  DLSafeRule(
    Body(ClassAtom(:Dormant Variable(:x)) DataPropertyAtom(:hasDate Variable(:x) Variable(:v)) BuiltInAtom(<http://example.org/bi#custom> Variable(:v)))
    Head(ClassAtom(:Bad Variable(:x)))
  )
)"#;
    let dump_off = unique_temp_path("m02-dump-off", "ofn");
    let dump_on = unique_temp_path("m02-dump-on", "ofn");

    let out_off = classify_with_env(
        "m02-off",
        src,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_IDLE_RULE_DUMP", dump_off.to_str().unwrap())],
    );
    assert!(
        out_off.status.success(),
        "without export active, rule-free W7 must solve: {}",
        String::from_utf8_lossy(&out_off.stderr)
    );
    let dumped_off = std::fs::read_to_string(&dump_off).expect("read dump_off");
    let _ = std::fs::remove_file(&dump_off);
    assert!(
        !dumped_off.contains("\"2008-03-27\""),
        "without export active, xsd:date assertion must be rewritten:\n{dumped_off}"
    );

    let _out_on = classify_with_env(
        "m02-on",
        src,
        &["--lenient", "--unknown-datatypes=free"],
        &[
            ("KM_EXPORT_MODEL_ACTIVE", "1"),
            ("KM_IDLE_RULE_DUMP", dump_on.to_str().unwrap()),
        ],
    );
    let dumped_on = std::fs::read_to_string(&dump_on).expect("read dump_on");
    let _ = std::fs::remove_file(&dump_on);
    assert!(
        dumped_on.contains("\"2008-03-27\""),
        "with KM_EXPORT_MODEL_ACTIVE=1, rule-free probe must NOT rewrite xsd:date assertion:\n{dumped_on}"
    );
}

/// Kills `M03_mod_closed_enums_drop_closed_removed_guard`:
/// When `fresh_class.is_none()` (all rules conservative) AND `closed_removed == true`
/// AND a closed-enumeration class gains a non-told inferred superclass, the
/// single-run closed-enums shortcut must NOT short-circuit past
/// `closed_enumerations_exact_in_strong`.
#[test]
fn a99_kills_m03_closed_enums_respects_closed_removed_guard() {
    let src = r#"Prefix(:=<http://example.org/a99_m03#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a99_m03>
  Declaration(Class(:E))
  Declaration(Class(:P))
  Declaration(Class(:Q))
  Declaration(Class(:Extra))
  Declaration(Class(:Quality))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  EquivalentClasses(:E ObjectOneOf(:a))
  SubClassOf(:E ObjectIntersectionOf(:P :Q))
  SubClassOf(ObjectIntersectionOf(:P :Q) :Extra)
  SubObjectPropertyOf(:hq :has_char)
  ObjectPropertyRange(:hq :Quality)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ClassAssertion(:Quality :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
)"#;
    let out = classify_with_env(
        "m03",
        src,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true, "{v}");
    assert!(
        sub_set(&v).contains(&(":E".into(), ":Extra".into())),
        "expected :E <= :Extra in taxonomy: {v}"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("idle rules (closed-enums): single-run exact taxonomy verified"),
        "closed_removed=true with non-told inferred super :E <= :Extra must not bypass closed_enumerations_exact_in_strong:\n{stderr}"
    );
}

/// Kills `M05_aq_disjop_count_le_2`:
/// `DisjointObjectProperties(:r :s)` has 2 non-bottom properties and is NOT a
/// tautology; excising it would turn a `>= 4.3 MB` inconsistent ontology into
/// a false `consistent = true`.
#[test]
fn a99_kills_m05_disjoint_object_properties_two_nonbottom_not_tautology() {
    let src = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:Pad))",
            "Declaration(ObjectProperty(:r))",
            "Declaration(ObjectProperty(:s))",
            "Declaration(NamedIndividual(:x1))",
            "Declaration(NamedIndividual(:x2))",
        ],
        &["DisjointObjectProperties(:r :s)"],
        &[
            "ObjectPropertyAssertion(:r :x1 :x2)",
            "ObjectPropertyAssertion(:s :x1 :x2)",
        ],
        30_000,
        ":Pad",
        None,
        false,
    );
    let out = classify_with_env("m05", &src, &[], &[]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "DisjointObjectProperties(:r :s) with shared assertion MUST be inconsistent: {v}"
    );
}

/// Kills `M15_aq_drop_objmin2_guard`:
/// `ObjectComplementOf(ObjectMinCardinality(2 :r :Pad))` uses `ObjectMinCardinality(2)`
/// (not `ObjectMaxCardinality(1)`) to enforce `<= 1 :r :Pad`. Without `:r` in
/// `guarded_roles`, `:x1` and `:x2` (distinct because functional `:f` maps them
/// to `1.5` and `2.5`) would merge into one duplicated block, yielding a false
/// `consistent = true`.
#[test]
fn a99_kills_m15_objmin2_complement_requires_pi_pullback_guard() {
    let src = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:Pad))",
            "Declaration(Class(:Z))",
            "Declaration(ObjectProperty(:r))",
            "Declaration(DataProperty(:f))",
            "Declaration(NamedIndividual(:z))",
            "Declaration(NamedIndividual(:x1))",
            "Declaration(NamedIndividual(:x2))",
        ],
        &[
            "FunctionalDataProperty(:f)",
            "SubClassOf(:Z ObjectComplementOf(ObjectMinCardinality(2 :r :Pad)))",
        ],
        &[
            "ClassAssertion(:Z :z)",
            "ClassAssertion(:Pad :x1)",
            "ClassAssertion(:Pad :x2)",
            "DataPropertyAssertion(:f :x1 \"1.5\"^^xsd:double)",
            "DataPropertyAssertion(:f :x2 \"2.5\"^^xsd:double)",
            "ObjectPropertyAssertion(:r :z :x1)",
            "ObjectPropertyAssertion(:r :z :x2)",
        ],
        18_000,
        ":Pad",
        Some((":f", "xsd:double")),
        false,
    );
    let out = classify_with_env("m15", &src, &[], &[]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "ObjectComplementOf(ObjectMinCardinality(2 :r :Pad)) with 2 distinct :f-valued :r-successors MUST be inconsistent: {v}"
    );
}

/// Kills `M20_bridge_skip_all_others_for_keyed`:
/// In `tbox_extension_evidence_exact` (`bridge.rs`), a keyed extension value
/// (`__dt__val__...` for `"1.5"^^xsd:double`) MUST still be checked against
/// non-keyed built-in atomic datatypes (`xsd:string`). Dropping its relation
/// clause must cause `datatype_bridge_route_exact` to fail closed (`false`).
#[test]
fn a99_kills_m20_bridge_keyed_value_checks_non_keyed_builtin_datatype() {
    let src = r#"Prefix(:=<http://example.org/a99_m20#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a99_m20>
  Declaration(Class(:A))
  Declaration(DataProperty(:f))
  DataPropertyRange(:f xsd:string)
  SubClassOf(:A DataHasValue(:f "1.5"^^xsd:double))
)"#;
    let fr = ofn_to_clauses(src).expect("frontend ok");
    let named: std::collections::HashSet<String> = fr.named.iter().cloned().collect();
    let input = cb_to_ht::convert(
        &fr.clauses,
        Some(&fr.rbox),
        &named,
        &fr.cardinalities,
        &fr.definers,
        &fr.source_axioms,
        true,
        &fr.rules,
        false,
    );
    assert!(
        datatype_bridge_route_exact(&input, true),
        "complete bridge input with double value and xsd:string range must be admitted"
    );
    let val_ids: BTreeSet<usize> = input
        .concepts
        .iter()
        .enumerate()
        .filter(|(_, name)| name.starts_with("__dt__val__"))
        .map(|(i, _)| i)
        .collect();
    assert!(
        !val_ids.is_empty(),
        "expected keyed __dt__val__ concept in {:?}",
        input.concepts
    );

    let mut stripped = input.clone();
    let before = stripped.clauses.len();
    stripped.clauses.retain(|cl| {
        let all_concept = cl
            .body
            .iter()
            .chain(cl.head.iter())
            .all(|a| matches!(a, HAtom::Concept { .. }));
        if !all_concept {
            return true;
        }
        let touches_val = cl.body.iter().chain(cl.head.iter()).any(|a| match a {
            HAtom::Concept { c, .. } => val_ids.contains(c),
            _ => false,
        });
        !touches_val
    });
    assert!(
        stripped.clauses.len() < before,
        "expected at least one datatype relation clause involving __dt__val__"
    );
    assert!(
        !datatype_bridge_route_exact(&stripped, true),
        "removing relation clauses between keyed __dt__val__ and non-keyed xsd:string must cause datatype_bridge_route_exact to defer"
    );
}

// ===========================================================================
// 2. Claims 1-5 adversarial regression tests
// ===========================================================================

/// Claim 1: `apply_rule_free_datatypes` exactness across `xsd:dateTimeStamp`
/// timezones (equal instant vs distinct instants), equal integer lexical forms,
/// out-of-range facet clashes, and opaque `rdfs:Literal` values alongside
/// dormant SWRL built-in rules.
#[test]
fn a99_claim1_rule_free_dt_timezones_lexical_facets_and_opaque_literals() {
    let wrap = |extra: &str| {
        format!(
            r#"Prefix(:=<http://example.org/a99_c1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(swrlb:=<http://www.w3.org/2003/11/swrlb#>)
Ontology(<http://example.org/a99_c1>
  Declaration(Class(:Dormant))
  Declaration(Class(:Bad))
  Declaration(DataProperty(:dt))
  Declaration(DataProperty(:n))
  Declaration(NamedIndividual(:a))
  FunctionalDataProperty(:dt)
  FunctionalDataProperty(:n)
  DLSafeRule(
    Body(ClassAtom(:Dormant Variable(:x)) DataPropertyAtom(:dt Variable(:x) Variable(:v)) BuiltInAtom(swrlb:greaterThan Variable(:v) "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp))
    Head(ClassAtom(:Bad Variable(:x)))
  )
  {extra}
)"#
        )
    };

    // Identical timezone instants on functional :dt (Z vs +00:00 per OWL 2 2nd Ed §4.7) -> consistent.
    let eq_tz = wrap(
        r#"DataPropertyAssertion(:dt :a "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp)
           DataPropertyAssertion(:dt :a "2020-01-01T00:00:00+00:00"^^xsd:dateTimeStamp)"#,
    );
    let out = classify_with_env("c1-eqtz", &eq_tz, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], true);

    // Same physical instant with different timezone offset (Z vs +01:00: distinct in OWL 2 2nd Ed §4.7) -> inconsistent.
    let diff_offset = wrap(
        r#"DataPropertyAssertion(:dt :a "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp)
           DataPropertyAssertion(:dt :a "2020-01-01T01:00:00+01:00"^^xsd:dateTimeStamp)"#,
    );
    let out = classify_with_env("c1-difftz", &diff_offset, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], false);

    // Unequal timezone instants on functional :dt -> inconsistent.
    let neq_tz = wrap(
        r#"DataPropertyAssertion(:dt :a "2020-01-01T00:00:00Z"^^xsd:dateTimeStamp)
           DataPropertyAssertion(:dt :a "2020-01-01T02:00:00+01:00"^^xsd:dateTimeStamp)"#,
    );
    let out = classify_with_env("c1-neqtz", &neq_tz, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], false);

    // Equal integer values with distinct lexical forms ("01" vs "+1") -> consistent.
    let eq_lex = wrap(
        r#"DataPropertyAssertion(:n :a "01"^^xsd:integer)
           DataPropertyAssertion(:n :a "+1"^^xsd:integer)"#,
    );
    let out = classify_with_env("c1-eqlex", &eq_lex, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], true);

    // Value outside facet range -> inconsistent.
    let out_of_range = wrap(
        r#"DataPropertyRange(:n DatatypeRestriction(xsd:integer xsd:maxInclusive "10"^^xsd:integer))
           DataPropertyAssertion(:n :a "11"^^xsd:integer)"#,
    );
    let out = classify_with_env("c1-oor", &out_of_range, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], false);

    // Opaque rdfs:Literal value compatible with xsd:dateTimeStamp under W7 free datatypes -> consistent.
    let opaque_lit = wrap(
        r#"DataPropertyRange(:dt xsd:dateTimeStamp)
           DataPropertyAssertion(:dt :a ""^^rdfs:Literal)"#,
    );
    let out = classify_with_env("c1-opaque", &opaque_lit, &["--lenient", "--unknown-datatypes=free"], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], true);
}

/// Claim 2: Scaled `>= 4.3 MB` tautology excision accepts genuine tautologies
/// through `abox_quotient`, preserves punning, and retains undeclared classes
/// in `--lenient` mode.
#[test]
fn a99_claim2_scaled_tautologies_punning_and_undeclared_lenient() {
    let taut_src = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:P))",
            "Declaration(ObjectProperty(:P))",
            "Declaration(NamedIndividual(:P))",
            "Declaration(Class(:Sup))",
            "Declaration(ObjectProperty(:r))",
            "Declaration(ObjectProperty(:s))",
            "Declaration(DataProperty(:f))",
        ],
        &[
            "FunctionalDataProperty(:f)",
            "SubClassOf(:P :Sup)",
            "SubObjectPropertyOf(:P owl:topObjectProperty)",
            "SubObjectPropertyOf(ObjectPropertyChain(:r owl:bottomObjectProperty :s) :r)",
            "SubClassOf(:P ObjectSomeValuesFrom(owl:topObjectProperty :P))",
            "SubClassOf(ObjectAllValuesFrom(owl:topObjectProperty :P) :P)",
            "HasKey(:P (:r) (owl:bottomDataProperty))",
            "SubClassOf(owl:Thing :Sup)",
            "SubClassOf(:UndeclaredGhost owl:Thing)",
        ],
        &[
            "ClassAssertion(:P :P)",
            "DataPropertyAssertion(:f :P \"1.5\"^^xsd:double)",
        ],
        18_000,
        ":P",
        Some((":f", "xsd:double")),
        false,
    );
    let out = classify_with_env(
        "c2-scaled",
        &taut_src,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_TIMING", "1")],
    );
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("ABox quotient accepted"),
        "expected abox_quotient to accept scaled tautology ontology:\n{stderr}"
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true, "{v}");
    let subs = sub_set(&v);
    assert!(subs.contains(&(":P".into(), ":Sup".into())), "{v}");
    assert!(
        subs.contains(&(":UndeclaredGhost".into(), ":Sup".into()))
            || subs.contains(&("http://example.org/a99s#UndeclaredGhost".into(), ":Sup".into())),
        "undeclared class appearing only in excised tautology must remain in --lenient taxonomy: {v}"
    );
}

/// Claim 3: Scaled `>= 4.3 MB` guarded `pi`-pullback exactness for IEEE 754
/// specials (`NaN`, `-0.0`, `+0.0`, `INF`, `-INF`), `float` vs `double`
/// disjointness, `DataMinCardinality 0|1|2`, nominal complement guards, and
/// blank nodes.
#[test]
fn a99_claim3_scaled_pi_pullback_ieee_cards_nominals_and_bnodes() {
    // 1. IEEE float specials + blank nodes + TBox nominal + DataMinCardinality(1 :f rdfs:Literal) -> accepted consistent.
    let ok_src = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:Pad))",
            "Declaration(Class(:Sup))",
            "Declaration(Class(:NomCls))",
            "Declaration(DataProperty(:f))",
            "Declaration(NamedIndividual(:o1))",
        ],
        &[
            "FunctionalDataProperty(:f)",
            "SubClassOf(:Pad :Sup)",
            "SubClassOf(:Pad DataMinCardinality(0 :f))",
            "SubClassOf(:Pad DataMinCardinality(1 :f rdfs:Literal))",
            "SubClassOf(:NomCls ObjectOneOf(:o1))",
        ],
        &["ClassAssertion(:NomCls :o1)"],
        18_000,
        ":Pad",
        Some((":f", "xsd:float_specials")),
        true,
    );
    let out = classify_with_env("c3-ok", &ok_src, &[], &[("KM_TIMING", "1")]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("ABox quotient accepted"),
        "expected abox_quotient acceptance on float specials + bnodes + nominal:\n{stderr}"
    );
    let v = parse_json(&out);
    assert_eq!(v["consistent"], true, "{v}");
    assert!(sub_set(&v).contains(&(":Pad".into(), ":Sup".into())), "{v}");

    // 2. -0.0 vs +0.0 on the same individual under FunctionalDataProperty -> inconsistent.
    let neg_pos_zero = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:Pad))",
            "Declaration(DataProperty(:f))",
            "Declaration(NamedIndividual(:x1))",
        ],
        &["FunctionalDataProperty(:f)"],
        &[
            "ClassAssertion(:Pad :x1)",
            "DataPropertyAssertion(:f :x1 \"-0.0\"^^xsd:float)",
            "DataPropertyAssertion(:f :x1 \"+0.0\"^^xsd:float)",
        ],
        18_000,
        ":Pad",
        Some((":f", "xsd:float")),
        false,
    );
    let out = classify_with_env("c3-zero", &neg_pos_zero, &[], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], false);

    // 3. TBox nominal collapsing all Pad individuals onto :o1 with distinct doubles -> inconsistent.
    let nom_collapse = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:Pad))",
            "Declaration(DataProperty(:f))",
            "Declaration(NamedIndividual(:o1))",
        ],
        &[
            "FunctionalDataProperty(:f)",
            "SubClassOf(:Pad ObjectOneOf(:o1))",
        ],
        &["ClassAssertion(:Pad :o1)"],
        18_000,
        ":Pad",
        Some((":f", "xsd:double_specials")),
        false,
    );
    let out = classify_with_env("c3-nomcol", &nom_collapse, &[], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], false);

    // 4. DataMinCardinality(2 :f) on functional :f -> inconsistent.
    let min2 = build_scaled_4mb_ontology(
        &[
            "Declaration(Class(:Pad))",
            "Declaration(DataProperty(:f))",
        ],
        &[
            "FunctionalDataProperty(:f)",
            "SubClassOf(:Pad DataMinCardinality(2 :f))",
        ],
        &[],
        18_000,
        ":Pad",
        Some((":f", "xsd:double")),
        false,
    );
    let out = classify_with_env("c3-min2", &min2, &[], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(parse_json(&out)["consistent"], false);
}

/// Claim 4: Conservative head-role rule elimination preserves both `classify`
/// and `--realize`, and rejects non-conservative traps (`SubObjectPropertyOf(:hq :qof)`,
/// `NegativeObjectPropertyAssertion`).
#[test]
fn a99_claim4_conservative_head_role_classify_realize_and_traps() {
    let base = r#"Prefix(:=<http://example.org/a99_c4#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a99_c4>
  Declaration(Class(:Quality))
  Declaration(Class(:SubQual))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:char_of))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:qof))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  InverseObjectProperties(:char_of :has_char)
  InverseObjectProperties(:qof :hq)
  SubObjectPropertyOf(:hq :has_char)
  SubObjectPropertyOf(:qof :char_of)
  ObjectPropertyRange(:hq :Quality)
  SubClassOf(:SubQual :Quality)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ClassAssertion(:SubQual :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
"#;
    let ok_src = format!("{base})\n");
    let out_r = classify_with_env("c4-ok-r", &ok_src, &["--realize"], &[]);
    assert!(out_r.status.success(), "{}", String::from_utf8_lossy(&out_r.stderr));
    let vr = parse_json(&out_r);
    assert_eq!(vr["consistent"], true, "{vr}");
    assert!(ind_types(&vr, ":d0").contains(":Quality"), "{vr}");
    assert!(ind_types(&vr, ":d0").contains(":SubQual"), "{vr}");

    // NegativeObjectPropertyAssertion(:hq :e0 :d0) contradicts the rule -> inconsistent.
    let neg_trap = format!("{base}  NegativeObjectPropertyAssertion(:hq :e0 :d0)\n)\n");
    let out_n = classify_with_env("c4-neg", &neg_trap, &[], &[]);
    assert!(out_n.status.success(), "{}", String::from_utf8_lossy(&out_n.stderr));
    assert_eq!(parse_json(&out_n)["consistent"], false);

    // SubObjectPropertyOf(:hq :qof) forces symmetry (:d0, :e0) in :hq -> :e0 in :Quality!
    let sym_trap = format!("{base}  SubObjectPropertyOf(:hq :qof)\n)\n");
    let out_s = classify_with_env("c4-sym-r", &sym_trap, &["--realize"], &[]);
    assert!(out_s.status.success(), "{}", String::from_utf8_lossy(&out_s.stderr));
    let vs = parse_json(&out_s);
    assert_eq!(vs["consistent"], true, "{vs}");
    assert!(
        ind_types(&vs, ":e0").contains(":Quality"),
        "SubObjectPropertyOf(:hq :qof) + ObjectPropertyRange(:hq :Quality) must entail (:e0, :Quality): {vs}"
    );
}

/// Claim 5: Verify the pre-`a96` `:q`-headed fixture from `release211_a73.rs`
/// produces exact `classify` and `--realize` results.
#[test]
fn a99_claim5_a73_original_q_head_fixture_exact_classify_and_realize() {
    let orig_a73 = r#"Prefix(:=<http://example.org/a73_orig#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(
  Declaration(Class(:Y))
  Declaration(Class(:YP))
  Declaration(Class(:Tag))
  Declaration(Class(:Sup))
  Declaration(ObjectProperty(:r))
  Declaration(ObjectProperty(:p))
  Declaration(ObjectProperty(:q))
  Declaration(NamedIndividual(:a))
  SubClassOf(:Y :YP)
  SubClassOf(:Y ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
  ClassAssertion(:Tag :a)
  SubClassOf(ObjectSomeValuesFrom(:r :Tag) :Sup)
  DLSafeRule(
    Body(ObjectPropertyAtom(:p Variable(<urn:v#x>) Variable(<urn:v#y>)))
    Head(ObjectPropertyAtom(:q Variable(<urn:v#x>) Variable(<urn:v#y>)))
  )
)"#;
    let out_c = classify_with_env("c5-cls", orig_a73, &["--lenient"], &[]);
    assert!(out_c.status.success(), "{}", String::from_utf8_lossy(&out_c.stderr));
    let vc = parse_json(&out_c);
    assert_eq!(vc["consistent"], true, "{vc}");
    let subs = sub_set(&vc);
    assert!(subs.contains(&(":Y".into(), ":YP".into())), "{vc}");
    assert!(subs.contains(&(":Y".into(), ":Sup".into())), "{vc}");

    let out_r = classify_with_env("c5-real", orig_a73, &["--lenient", "--realize"], &[]);
    assert!(out_r.status.success(), "{}", String::from_utf8_lossy(&out_r.stderr));
    let vr = parse_json(&out_r);
    assert_eq!(vr["consistent"], true, "{vr}");
    assert!(ind_types(&vr, ":a").contains(":Tag"), "{vr}");
}

// ===========================================================================
// 3. Reproducers for unfixed a96 Defect #1 (idle_rules.rs:907)
//    Marked #[ignore] so `cargo test --test release212_a99_review` passes on
//    69ada9161 (allowing mutant-kill verification); run `-- --ignored` to
//    reproduce the unsoundness and incompleteness on 69ada9161.
// ===========================================================================

/// Unfixed `a96` Defect #1 (unsound false consistent on strict OWL 2 DL):
/// `SubObjectPropertyOf(ObjectPropertyChain(:hq owl:topObjectProperty) :sup)`
/// triggers `top(args[0])` in `idle_rules.rs:907`, skipping `tainted_roles` for
/// `:hq` and falsely eliminating the rule `A(?x) -> hq(?x, ?x)`.
/// Ground truth (HermiT 1.4.5.519, Konclude 1138, KM base 7ebc75187): INCONSISTENT.
/// `a96` (`69ada9161`): UNSOUNDLY returns `consistent = true`.
#[test]
#[ignore = "reproduces unfixed a96 defect #1 (idle_rules.rs:907 topObjectProperty chain)"]
fn a99_defect1_top_object_property_chain_unsound_consistency() {
    let witness = r#"Prefix(:=<http://example.org/a99_bug1#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a99_bug1>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:sup))
  Declaration(NamedIndividual(:a))
  SubObjectPropertyOf(ObjectPropertyChain(:hq owl:topObjectProperty) :sup)
  SubClassOf(ObjectSomeValuesFrom(:sup :A) owl:Nothing)
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:hq Variable(:x) Variable(:x))))
)"#;
    let out = classify_with_env("d1-incons", witness, &[], &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "strict OWL 2 DL ontology entails :sup(:a, :a) and :A(:a) => contradiction: {v}"
    );
}

/// Unfixed `a96` Defect #1 (incomplete classification and realization on strict OWL 2 DL):
/// Same root cause (`idle_rules.rs:907`), yielding a consistent ontology where
/// `:A <= :B` and `(:a, :B)` are entailed by HermiT 1.4.5.519, Konclude 1138,
/// and KM base `7ebc75187`, but omitted by `a96` (`69ada9161`).
#[test]
#[ignore = "reproduces unfixed a96 defect #1 (idle_rules.rs:907 topObjectProperty chain)"]
fn a99_defect1_top_object_property_chain_incomplete_classify_and_realize() {
    let witness = r#"Prefix(:=<http://example.org/a99_bug1s#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a99_bug1s>
  Declaration(Class(:A))
  Declaration(Class(:B))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:sup))
  Declaration(NamedIndividual(:a))
  SubObjectPropertyOf(ObjectPropertyChain(:hq owl:topObjectProperty) :sup)
  SubClassOf(ObjectSomeValuesFrom(:sup :A) :B)
  SubClassOf(:A ObjectOneOf(:a))
  ClassAssertion(:A :a)
  DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ObjectPropertyAtom(:hq Variable(:x) Variable(:x))))
)"#;
    let out_c = classify_with_env("d1-sub", witness, &[], &[]);
    assert!(out_c.status.success(), "{}", String::from_utf8_lossy(&out_c.stderr));
    let vc = parse_json(&out_c);
    assert_eq!(vc["consistent"], true, "{vc}");
    assert!(
        sub_set(&vc).contains(&(":A".into(), ":B".into())),
        "expected :A <= :B in classify output: {vc}"
    );

    let out_r = classify_with_env("d1-sub-r", witness, &["--realize"], &[]);
    assert!(out_r.status.success(), "{}", String::from_utf8_lossy(&out_r.stderr));
    let vr = parse_json(&out_r);
    assert_eq!(vr["consistent"], true, "{vr}");
    assert!(
        ind_types(&vr, ":a").contains(":B"),
        "expected (:a, :B) in --realize output: {vr}"
    );
}
