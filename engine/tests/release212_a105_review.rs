//! Round-2 independent adversarial review test suite (agent a105) for agent
//! a96's reworked SITBAC / GEO changes (`git diff 7ebc75187..970a365f7`,
//! including rework commits `efb163cfb` and `970a365f7`).
//!
//! Covers:
//! 1. Killing all 13 surviving mutants from the 26-new-mutant campaign (`N01..N26`):
//!    - `N05`: `DisjointObjectProperties` must taint ALL argument roles, not only
//!      the first (`idle_rules.rs`).
//!    - `N08`: `rbox_oriented_edges` BFS for conservative head-role elimination
//!      must not walk through properties inside `G` (`idle_rules.rs`).
//!    - `N09`: `ObjectPropertyDomain` on the inverse member of a conservative
//!      pair `G = {p, q}` must populate `required_ran_classes`, not
//!      `required_dom_classes` (`idle_rules.rs`).
//!    - `N10`: rules with mixed role heads (`G` plus non-`G`) must disqualify
//!      `G` rather than silently eliminating the non-`G` head atom (`idle_rules.rs`).
//!    - `N12`: a second rule whose `Head` mentions `G` inside a `ClassAtom`
//!      must block conservative elimination of `G` (`idle_rules.rs`).
//!    - `N13`: a second rule whose `Body` mentions `G` inside a `ClassAtom`
//!      must block conservative elimination of `G` (`idle_rules.rs`).
//!    - `N14`: `InverseObjectProperties` requires mutual uniqueness
//!      (`back.len() == 1`); a shared inverse (`:hq <-> :qof <-> :hq2`) must
//!      disqualify `G` (`idle_rules.rs`).
//!    - `N18`: `DataOneOf` containing a non-OWL-2 datatype (`xsd:date`) must set
//!      `string_sensitive = true` and disable S2 string renaming (`abox_quotient.rs`).
//!    - `N19`: `DataOneOf` containing `rdfs:Literal` must set
//!      `string_sensitive = true` and disable S2 string renaming (`abox_quotient.rs`).
//!    - `N21`: early `site 7` lower bound must use strict `>` (not `>=`) so the
//!      exact `assertions == MIN_REDUCTION * min_distinct_lines` boundary is
//!      accepted (`abox_quotient.rs`).
//!    - `N24`: fast-path `ClassAssertion(xsd:token ...)` is unreachable on the
//!      public CLI (strict validation rejects reserved XSD datatypes as classes
//!      and `--lenient` strips them before `abox_quotient::try_build`); verified
//!      here alongside the reachable `ClassAssertion(DataSomeValuesFrom(:s xsd:token) ...)`
//!      path (`abox_quotient.rs`).
//!    - `N25`: guarded `pi`-pullback must treat `vals.len() >= 2` (not `>= 3`)
//!      as a merged value block so a 2-value functional block is abstracted and
//!      accepted without false self-clash (`abox_quotient.rs`).
//!    - `N26`: `apply_rule_free_datatypes` must fire on `BuiltInAtom` rules even
//!      when no `DataPropertyAtom` occurs anywhere in the ontology
//!      (`orchestrate/mod.rs`).
//! 2. Targeted regressions on the reworked invariants:
//!    - `ObjectPropertyChain` containing `owl:topObjectProperty` at first,
//!      middle, last, and inverse positions across `classify`, `--realize`,
//!      `--properties`, `--values`, and `--different`.
//!    - Exact OWL 2 datatype map (`is_owl2_datatype_angle`): non-OWL-2 XSD/RDF
//!      datatypes (`xsd:date`, `xsd:duration`, `rdf:HTML`) are never abstracted
//!      in `abox_quotient`.
//!    - Copy-safe S3 vs guarded `pi`-pullback fallback when a counted object
//!      role has two asserted successors with distinct functional data values.
//!    - Rule-free `free_datatypes` strict inconsistency with `dropped == 0`
//!      alongside a dormant rule.

use std::collections::BTreeSet;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_temp_path(tag: &str, ext: &str) -> std::path::PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "km-rel212-a105-{tag}-{}-{stamp}-{seq}.{ext}",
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
    let has_incompatible_edges = extra_args.iter().any(|a| {
        matches!(
            *a,
            "--realize" | "--properties" | "--top" | "--values" | "--different"
        )
    });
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

/// Build a `>= 4.1 MB` scaled ontology with `n_pad` distinct individuals,
/// each asserting `ClassAssertion(:Pad :ind_i)` and a unique `xsd:string`
/// value on `:s` (which is declared `DisjointDataProperties(:s :s2)` so S1
/// cannot thin it and S3 cannot abstract it; only S2 string renaming can
/// collapse the `n_pad` components into one).
fn build_string_renaming_probe(extra_tbox: &[&str], extra_abox: &[&str]) -> String {
    let mut out = String::with_capacity(5_200_000);
    out.push_str(
        "Prefix(:=<http://example.org/a105str#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a105str>\n\
           Declaration(Class(:Pad))\n\
           Declaration(Class(:Sup))\n\
           Declaration(DataProperty(:s))\n\
           Declaration(DataProperty(:s2))\n\
           Declaration(DataProperty(:g))\n\
           SubClassOf(:Pad :Sup)\n\
           DisjointDataProperties(:s :s2)\n",
    );
    for line in extra_tbox {
        out.push_str("  ");
        out.push_str(line);
        out.push('\n');
    }
    for line in extra_abox {
        out.push_str("  ");
        out.push_str(line);
        out.push('\n');
    }
    const STEM: &str =
        "string_renaming_probe_individual_with_long_name_exceeding_four_megabyte_threshold_";
    for i in 0..20_000usize {
        out.push_str(&format!(
            "ClassAssertion(:Pad :{STEM}{i:05})\n\
             DataPropertyAssertion(:s :{STEM}{i:05} \"unique_val_{i:05}\"^^xsd:string)\n"
        ));
    }
    out.push_str(")\n");
    assert!(
        out.len() >= 4_100_000,
        "probe must exceed MIN_SOURCE_BYTES, got {} bytes",
        out.len()
    );
    out
}

// ===========================================================================
// 1. Surviving mutant killers (N05, N08, N09, N10, N12, N13, N14,
//                               N18, N19, N21, N24, N25, N26)
// ===========================================================================

/// Kills `N05_ir_disjop_taint_only_first`:
/// `DisjointObjectProperties(:other :hq)` places `:hq` in the second argument;
/// `:hq` must still be tainted so the `:hq`-headed rule is NOT conservatively
/// eliminated.
#[test]
fn a105_kills_n05_disjoint_obj_props_second_arg_taints_head_role() {
    let src = r#"Prefix(:=<http://example.org/a105_n05#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n05>
  Declaration(Class(:Quality))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:other))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  SubObjectPropertyOf(:hq :has_char)
  ObjectPropertyRange(:hq :Quality)
  DisjointObjectProperties(:other :hq)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ObjectPropertyAssertion(:other :e0 :d0)
  ClassAssertion(:Quality :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
)"#;
    let out = classify_with_env("n05", src, &[], &[]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "DisjointObjectProperties(:other :hq) must taint :hq and entail inconsistency: {v}"
    );
}

/// Kills `N08_ir_rbox_bfs_walk_through_g`:
/// `SubObjectPropertyOf(:body_r :hq)` and `SubObjectPropertyOf(:hq :sup)` form
/// a path `:body_r -> :hq -> :sup` ONLY by walking through `:hq in G`. The
/// conservative-extension BFS must stay outside `G` (`!in_g(&src.0) && !in_g(&dst.0)`),
/// so `idle_rules` must NOT eliminate the rule and must emit the `Unrelated`
/// `:body_r` guard in `KM_IDLE_RULE_DUMP`.
#[test]
fn a105_kills_n08_rbox_bfs_does_not_walk_through_conservative_group() {
    let src = r#"Prefix(:=<http://example.org/a105_n08#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n08>
  Declaration(ObjectProperty(:body_r))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:sup))
  Declaration(NamedIndividual(:a))
  Declaration(NamedIndividual(:b))
  SubObjectPropertyOf(:body_r :hq)
  SubObjectPropertyOf(:hq :sup)
  ObjectPropertyAssertion(:body_r :a :b)
  DLSafeRule(
    Body(ObjectPropertyAtom(:body_r Variable(:x) Variable(:y)))
    Head(ObjectPropertyAtom(:hq Variable(:x) Variable(:y)))
  )
)"#;
    let dump = unique_temp_path("n08-dump", "ofn");
    let out = classify_with_env(
        "n08",
        src,
        &[],
        &[("KM_IDLE_RULE_DUMP", dump.to_str().unwrap())],
    );
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let strong = std::fs::read_to_string(&dump).expect("read n08 idle-rule dump");
    let _ = std::fs::remove_file(&dump);
    assert!(
        strong.contains("Unrelated") && strong.contains("ObjectAllValuesFrom(:body_r"),
        "BFS must not walk through :hq in G to discharge required super :sup; expected :body_r guard in dump:\n{strong}"
    );
    assert_eq!(parse_json(&out)["consistent"], true);
}

/// Kills `N09_ir_dom_ran_ignore_rel_dir`:
/// In `G = {:hq, :qof}` (`p_fwd = :hq` < `:qof`), `ObjectPropertyDomain(:qof :Bearer)`
/// constrains the SECOND argument (`?d`) of `:hq(?e, ?d)`, i.e. `required_ran_classes`.
/// Ignoring `rel_dir` misclassifies `:Bearer` as `required_dom_classes` (satisfied by
/// `:Bearer(?e)` in the body) and unsoundly eliminates the rule, losing the clash
/// `:Bearer(:d0)` vs `:NotBearer(:d0)`.
#[test]
fn a105_kills_n09_inverse_domain_maps_to_required_range_class() {
    let src = r#"Prefix(:=<http://example.org/a105_n09#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n09>
  Declaration(Class(:Bearer))
  Declaration(Class(:NotBearer))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:qof))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  InverseObjectProperties(:hq :qof)
  SubObjectPropertyOf(:hq :has_char)
  ObjectPropertyDomain(:qof :Bearer)
  DisjointClasses(:Bearer :NotBearer)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ClassAssertion(:Bearer :e0)
  ClassAssertion(:NotBearer :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Bearer Variable(:e)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
)"#;
    let out = classify_with_env("n09", src, &[], &[]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "ObjectPropertyDomain(:qof :Bearer) on inverse :qof must entail :Bearer(:d0) and clash: {v}"
    );
}

/// Kills `N10_ir_allow_mixed_role_head_in_g`:
/// A rule whose `Head` derives both `:hq` (in `G`) and `:other` (not in `G`,
/// disjoint with `:has_char`) must NOT be eliminated with `G`.
#[test]
fn a105_kills_n10_mixed_role_head_not_eliminated() {
    let src = r#"Prefix(:=<http://example.org/a105_n10#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n10>
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:other))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  DisjointObjectProperties(:has_char :other)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)))
    Head(
      ObjectPropertyAtom(:hq Variable(:e) Variable(:d))
      ObjectPropertyAtom(:other Variable(:e) Variable(:d))
    )
  )
)"#;
    let out = classify_with_env("n10", src, &[], &[]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "mixed role head deriving both :hq and disjoint :other MUST entail inconsistency: {v}"
    );
}

/// Kills `N12_ir_drop_head_classatom_role_check`:
/// When a second rule has `head_obj_atoms = None` (because its `Head` is a
/// `ClassAtom`) and mentions `:hq` inside `ObjectAllValuesFrom(:hq :Bad)`,
/// `:hq` must NOT be conservatively eliminated (so `strong` in
/// `KM_IDLE_RULE_DUMP` must still guard Rule 1's `:has_char` body atom).
#[test]
fn a105_kills_n12_head_classatom_role_blocks_conservative_elimination() {
    let src = r#"Prefix(:=<http://example.org/a105_n12#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n12>
  Declaration(Class(:Dormant))
  Declaration(Class(:Bad))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  SubClassOf(:Bad owl:Nothing)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
  DLSafeRule(
    Body(ClassAtom(:Dormant Variable(:e)))
    Head(ClassAtom(ObjectAllValuesFrom(:hq :Bad) Variable(:e)))
  )
)"#;
    let dump = unique_temp_path("n12-dump", "ofn");
    let out = classify_with_env(
        "n12",
        src,
        &[],
        &[
            ("KM_NO_RULE_DATA_ATOMS", "1"),
            ("KM_IDLE_RULE_DUMP", dump.to_str().unwrap()),
        ],
    );
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let strong = std::fs::read_to_string(&dump).expect("read n12 idle-rule dump");
    let _ = std::fs::remove_file(&dump);
    assert!(
        strong.contains("Unrelated") && strong.contains("ObjectAllValuesFrom(:has_char"),
        "Rule 2 mentions :hq in Head ClassAtom, so Rule 1 must NOT be conservatively eliminated:\n{strong}"
    );
    assert_eq!(parse_json(&out)["consistent"], true);
}

/// Kills `N13_ir_drop_body_classatom_role_check`:
/// When a second rule mentions `:hq` inside a `Body` `ClassAtom`
/// (`ObjectSomeValuesFrom(:hq :Q)`), `:hq` must NOT be conservatively
/// eliminated (so `strong` in `KM_IDLE_RULE_DUMP` must still guard Rule 1's
/// `:has_char` body atom).
#[test]
fn a105_kills_n13_body_classatom_role_blocks_conservative_elimination() {
    let src = r#"Prefix(:=<http://example.org/a105_n13#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n13>
  Declaration(Class(:Dormant))
  Declaration(Class(:Q))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ClassAssertion(:Q :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
  DLSafeRule(
    Body(
      ClassAtom(:Dormant Variable(:e))
      ClassAtom(ObjectSomeValuesFrom(:hq :Q) Variable(:e))
    )
    Head(ClassAtom(owl:Nothing Variable(:e)))
  )
)"#;
    let dump = unique_temp_path("n13-dump", "ofn");
    let out = classify_with_env(
        "n13",
        src,
        &[],
        &[
            ("KM_NO_RULE_DATA_ATOMS", "1"),
            ("KM_IDLE_RULE_DUMP", dump.to_str().unwrap()),
        ],
    );
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let strong = std::fs::read_to_string(&dump).expect("read n13 idle-rule dump");
    let _ = std::fs::remove_file(&dump);
    assert!(
        strong.contains("Unrelated") && strong.contains("ObjectAllValuesFrom(:has_char"),
        "Rule 2 mentions :hq in Body ClassAtom, so Rule 1 must NOT be conservatively eliminated:\n{strong}"
    );
    assert_eq!(parse_json(&out)["consistent"], true);
}

/// Kills `N14_ir_drop_inv_mutual_uniqueness`:
/// `InverseObjectProperties(:hq :qof)` + `InverseObjectProperties(:qof :hq2)`
/// entails `:hq == :hq2`. Because `:qof` has two declared inverses (`back.len() == 2`),
/// `closed_group(":hq")` must return `None`; dropping `back.len() != 1` ignores
/// tainted `:hq2` (disjoint with `:has_char`) and unsoundly classifies an
/// inconsistent ontology as consistent.
#[test]
fn a105_kills_n14_non_unique_inverse_disqualifies_conservative_group() {
    let src = r#"Prefix(:=<http://example.org/a105_n14#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://example.org/a105_n14>
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:qof))
  Declaration(ObjectProperty(:hq2))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  InverseObjectProperties(:hq :qof)
  InverseObjectProperties(:qof :hq2)
  SubObjectPropertyOf(:hq :has_char)
  DisjointObjectProperties(:hq2 :has_char)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
)"#;
    let out = classify_with_env("n14", src, &[], &[]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = parse_json(&out);
    assert_eq!(
        v["consistent"], false,
        "shared inverse :hq <-> :qof <-> :hq2 with DisjointObjectProperties(:hq2 :has_char) MUST be inconsistent: {v}"
    );
}

/// Kills `N18_aq_dataoneof_ignore_unknown_dt`:
/// `DataPropertyRange(:g DataOneOf("2020-01-01"^^xsd:date))` mentions the
/// non-OWL-2 datatype `xsd:date` inside `DataOneOf`; `abox_quotient` must set
/// `string_sensitive = true` and disable S2 string renaming so the 20k distinct
/// string components cannot collapse at `abox_quotient::try_build`.
#[test]
fn a105_kills_n18_dataoneof_unknown_datatype_disables_string_renaming() {
    let src = build_string_renaming_probe(
        &["DataPropertyRange(:g DataOneOf(\"2020-01-01\"^^xsd:date))"],
        &[],
    );
    let out = classify_with_env(
        "n18",
        &src,
        &["--unknown-datatypes=free"],
        &[("KM_TIMING", "1"), ("KM_NO_POSITIVE_ABOX_QUOTIENT", "1")],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("ABox quotient built"),
        "DataOneOf with unknown xsd:date must disable S2 string renaming and decline quotient:\n{stderr}"
    );
    assert!(
        stderr.contains("ABox quotient not built: site 7"),
        "expected site 7 decline once S2 string renaming is disabled:\n{stderr}"
    );
}

/// Kills `N19_aq_dataoneof_ignore_rdfs_lit`:
/// Under `--unknown-datatypes=free`, `DataPropertyRange(:g DataOneOf("marker"^^rdfs:Literal))`
/// passes W7 validation into `abox_quotient::try_build`, which must treat
/// `rdfs:Literal` inside `DataOneOf` as `string_sensitive = true`, disabling
/// S2 string renaming.
#[test]
fn a105_kills_n19_dataoneof_rdfs_literal_disables_string_renaming() {
    let src = build_string_renaming_probe(
        &["DataPropertyRange(:g DataOneOf(\"marker\"^^rdfs:Literal))"],
        &[],
    );
    let out = classify_with_env(
        "n19",
        &src,
        &["--unknown-datatypes=free"],
        &[("KM_TIMING", "1"), ("KM_NO_POSITIVE_ABOX_QUOTIENT", "1")],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("ABox quotient built"),
        "DataOneOf with rdfs:Literal must disable S2 string renaming and decline quotient:\n{stderr}"
    );
    assert!(
        stderr.contains("ABox quotient not built: site 7"),
        "expected site 7 decline once S2 string renaming is disabled:\n{stderr}"
    );
}

/// Kills `N21_aq_early_site7_off_by_one_ge`:
/// Exact `MIN_REDUCTION = 2` boundary: `10,000` distinct classes with `2`
/// assertions each (`assertions = 20,000`, `min_distinct_lines = 10,000`, so
/// `min_distinct_lines * 2 == assertions`). Early `site 7` must use strict `>`
/// so this ontology is accepted rather than declined early.
#[test]
fn a105_kills_n21_early_site7_exact_min_reduction_boundary_accepted() {
    let mut src = String::with_capacity(5_200_000);
    src.push_str(
        "Prefix(:=<http://example.org/a105n21#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Ontology(<http://example.org/a105n21>\n",
    );
    const CLS_STEM: &str =
        "ExactBoundaryClassNameWithLongPaddingToExceedFourMegabytesForSiteSevenCheck_";
    const IND_STEM: &str =
        "exact_boundary_individual_padding_for_site_seven_reduction_ratio_check_";
    for i in 0..10_000usize {
        src.push_str(&format!("Declaration(Class(:{CLS_STEM}{i:05}))\n"));
    }
    src.push_str(&format!(
        "SubClassOf(:{CLS_STEM}00000 ObjectUnionOf(:{CLS_STEM}00000 :{CLS_STEM}00001))\n"
    ));
    for i in 0..10_000usize {
        src.push_str(&format!(
            "ClassAssertion(:{CLS_STEM}{i:05} :{IND_STEM}a_{i:05})\n\
             ClassAssertion(:{CLS_STEM}{i:05} :{IND_STEM}b_{i:05})\n"
        ));
    }
    src.push_str(")\n");
    assert!(
        src.len() >= 4_100_000,
        "fixture must exceed MIN_SOURCE_BYTES, got {} bytes",
        src.len()
    );
    let out = classify_with_env(
        "n21",
        &src,
        &[],
        &[("KM_TIMING", "1"), ("KM_NO_POSITIVE_ABOX_QUOTIENT", "1")],
    );
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !stderr.contains("ABox quotient reduction too small (early)"),
        "exact 2x boundary (20000 assertions, 10000 distinct classes) must NOT early-decline:\n{stderr}"
    );
    assert!(
        stderr.contains("ABox quotient built"),
        "expected ABox quotient to build at exact 2x reduction boundary:\n{stderr}"
    );
    assert_eq!(parse_json(&out)["consistent"], true);
}

/// Verifies why `N24_aq_fast_ca_skip_str_derived` is equivalent/unreachable on
/// the public CLI (strict validation rejects `ClassAssertion(xsd:token ...)` as
/// a reserved IRI used as Class before `abox_quotient::try_build` runs), while
/// a valid OWL 2 DL `ClassAssertion(DataSomeValuesFrom(:s xsd:token) :tok_ind)`
/// DOES reach `abox_quotient` and disables S2 string renaming.
#[test]
fn a105_n24_reserved_xsd_token_class_rejected_and_data_some_disables_renaming() {
    let invalid = build_string_renaming_probe(&[], &["ClassAssertion(xsd:token :tok_ind)"]);
    let out_bad = classify_with_env("n24-bad", &invalid, &[], &[]);
    assert!(
        !out_bad.status.success(),
        "strict OWL 2 DL validation must reject xsd:token used as Class"
    );
    let err_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        err_bad.contains("reserved IRI") && err_bad.contains("cannot be used as Class"),
        "expected reserved-IRI Class error:\n{err_bad}"
    );

    let valid = build_string_renaming_probe(
        &[],
        &["ClassAssertion(DataSomeValuesFrom(:s xsd:token) :tok_ind)"],
    );
    let out_ok = classify_with_env(
        "n24-ok",
        &valid,
        &[],
        &[("KM_TIMING", "1"), ("KM_NO_POSITIVE_ABOX_QUOTIENT", "1")],
    );
    assert!(
        out_ok.status.success(),
        "valid OWL 2 DL ontology must succeed: {}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let err_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert!(
        !err_ok.contains("ABox quotient built"),
        "ClassAssertion(DataSomeValuesFrom(:s xsd:token) ...) must disable S2 string renaming:\n{err_ok}"
    );
    assert!(
        err_ok.contains("ABox quotient not built: site 7"),
        "expected site 7 decline once xsd:token disables S2 string renaming:\n{err_ok}"
    );
}

/// Kills `N25_aq_guarded_dup_threshold_3_instead_of_2`:
/// In guarded `pi`-pullback mode (`SymmetricObjectProperty` + `FunctionalObjectProperty`),
/// when a merged block combines EXACLTY 2 distinct `xsd:double` values on a
/// `FunctionalDataProperty(:f)`, `vals.len() >= 2` must include `(block, :f)`
/// in `merged_block_props` so the quotient abstracts them to a single value and
/// is accepted consistent (a `>= 3` threshold leaves both values on the same
/// merged representative, making the quotient self-contradictory and rejected).
#[test]
fn a105_kills_n25_guarded_pullback_two_distinct_values_merges_and_accepts() {
    let mut src = String::with_capacity(5_200_000);
    src.push_str(
        "Prefix(:=<http://example.org/a105n25#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/a105n25>\n\
           Declaration(Class(:Pad))\n\
           Declaration(Class(:Sup))\n\
           Declaration(ObjectProperty(:r))\n\
           Declaration(DataProperty(:f))\n\
           SubClassOf(:Pad :Sup)\n\
           SymmetricObjectProperty(:r)\n\
           FunctionalObjectProperty(:r)\n\
           FunctionalDataProperty(:f)\n",
    );
    const STEM: &str =
        "guarded_pullback_two_distinct_double_values_individual_padding_exceeding_four_megabytes_";
    for i in 0..20_000usize {
        let val = if i % 2 == 0 {
            "\"1.5\"^^xsd:double"
        } else {
            "\"2.5\"^^xsd:double"
        };
        src.push_str(&format!(
            "ClassAssertion(:Pad :{STEM}{i:05})\n\
             DataPropertyAssertion(:f :{STEM}{i:05} {val})\n"
        ));
    }
    src.push_str(")\n");
    assert!(
        src.len() >= 4_100_000,
        "fixture must exceed MIN_SOURCE_BYTES, got {} bytes",
        src.len()
    );
    let out = classify_with_env(
        "n25",
        &src,
        &[],
        &[("KM_TIMING", "1"), ("KM_NO_POSITIVE_ABOX_QUOTIENT", "1")],
    );
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("ABox quotient accepted"),
        "guarded pi-pullback block merging exactly 2 distinct functional values MUST be abstracted and accepted:\n{stderr}"
    );
    assert_eq!(parse_json(&out)["consistent"], true);
}

/// Kills `N26_mod_rule_free_dt_drop_builtin_trigger`:
/// Under `--lenient --unknown-datatypes=free`, when the ONLY rule data/built-in
/// atom is a `BuiltInAtom` (with ZERO `DataPropertyAtom` occurrences anywhere),
/// lenient step 6b leaves unknown-datatype assertions intact while the rule is
/// present, so `apply_rule_free_datatypes` MUST trigger via `source.contains("BuiltInAtom")`
/// after `idle_rules` strips the rule.
/// Tests both (a) single-run consistent classification (verifying `xsd:date`
/// rewrite in `KM_IDLE_RULE_DUMP` and zero lenient drops) and (b) sandwich-mode
/// inconsistency with `EquivalentClasses(:E ObjectOneOf(:d1))` proving
/// `consistent == false` without ignoring the `xsd:date` assertion or rule.
#[test]
fn a105_kills_n26_rule_free_dt_fires_on_builtin_atom_without_data_prop_atom() {
    // (a) Single-run consistent ontology: BuiltInAtom only (no DataPropertyAtom).
    let cons_src = r#"Prefix(:=<http://example.org/a105_n26a#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a105_n26a>
  Declaration(Class(:Dormant))
  Declaration(Class(:Bad))
  Declaration(DataProperty(:hasDate))
  Declaration(NamedIndividual(:d1))
  FunctionalDataProperty(:hasDate)
  DataPropertyRange(:hasDate xsd:date)
  DataPropertyAssertion(:hasDate :d1 "2021-05-05"^^xsd:date)
  DLSafeRule(
    Body(ClassAtom(:Dormant Variable(:x)) BuiltInAtom(<http://example.org/bi#custom> Variable(:x)))
    Head(ClassAtom(:Bad Variable(:x)))
  )
)"#;
    let dump = unique_temp_path("n26-dump", "ofn");
    let out_a = classify_with_env(
        "n26a",
        cons_src,
        &["--lenient", "--unknown-datatypes=free"],
        &[("KM_IDLE_RULE_DUMP", dump.to_str().unwrap())],
    );
    assert!(
        out_a.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_a.stderr)
    );
    let dumped = std::fs::read_to_string(&dump).expect("read n26 idle-rule dump");
    let _ = std::fs::remove_file(&dump);
    assert!(
        !dumped.contains("\"2021-05-05\""),
        "rule-free probe must apply free_datatypes::encode when rule uses BuiltInAtom without DataPropertyAtom:\n{dumped}"
    );
    let va = parse_json(&out_a);
    assert_eq!(va["consistent"], true, "{va}");
    assert_eq!(va["dropped"].as_u64().unwrap_or(0), 0, "{va}");
    let lenient_notes = va["lenient"].to_string();
    assert!(
        !lenient_notes.contains("ignored") && !lenient_notes.contains("missing from the answer"),
        "single-run rule-free W7 must solve without dropping the rule or xsd:date assertion: {va}"
    );

    // (b) Sandwich-mode inconsistent ontology: BuiltInAtom only (no DataPropertyAtom).
    let incons_src = r#"Prefix(:=<http://example.org/a105_n26b#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a105_n26b>
  Declaration(Class(:Dormant))
  Declaration(Class(:Bad))
  Declaration(Class(:E))
  Declaration(DataProperty(:hasDate))
  Declaration(NamedIndividual(:d1))
  EquivalentClasses(:E ObjectOneOf(:d1))
  DataPropertyRange(:hasDate xsd:date)
  SubClassOf(DataSomeValuesFrom(:hasDate rdfs:Literal) owl:Nothing)
  DataPropertyAssertion(:hasDate :d1 "2021-05-05"^^xsd:date)
  DLSafeRule(
    Body(ClassAtom(:Dormant Variable(:x)) BuiltInAtom(<http://example.org/bi#custom> Variable(:x)))
    Head(ClassAtom(:Bad Variable(:x)))
  )
)"#;
    let out_b = classify_with_env(
        "n26b",
        incons_src,
        &["--lenient", "--unknown-datatypes=free"],
        &[],
    );
    assert!(
        out_b.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_b.stderr)
    );
    let vb = parse_json(&out_b);
    assert_eq!(
        vb["consistent"], false,
        "sandwich weak=O\\R with free_datatypes MUST prove inconsistency without dropping xsd:date: {vb}"
    );
    assert_eq!(vb["dropped"].as_u64().unwrap_or(0), 0, "{vb}");
}

// ===========================================================================
// 2. Round-2 targeted regressions on a96's reworked invariants
// ===========================================================================

/// Regression for Defect #1 rework (`efb163cfb`): `ObjectPropertyChain`
/// containing `owl:topObjectProperty` at first, middle, last, and inverse
/// positions must taint `:hq` and preserve exact results across `classify`,
/// `--realize`, `--properties`, `--values`, and `--different`.
#[test]
fn a105_rework_chain_with_top_object_property_all_positions_and_modes() {
    let chains = [
        ("first", "ObjectPropertyChain(owl:topObjectProperty :hq)"),
        ("middle", "ObjectPropertyChain(:r1 owl:topObjectProperty :hq)"),
        ("last", "ObjectPropertyChain(:hq owl:topObjectProperty)"),
        (
            "inverse",
            "ObjectPropertyChain(owl:topObjectProperty ObjectInverseOf(:hq))",
        ),
    ];
    for (label, chain) in chains {
        let src = format!(
            r#"Prefix(:=<http://example.org/a105_ch_{label}#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/a105_ch_{label}>
  Declaration(Class(:Quality))
  Declaration(Class(:Mark))
  Declaration(ObjectProperty(:has_char))
  Declaration(ObjectProperty(:r1))
  Declaration(ObjectProperty(:hq))
  Declaration(ObjectProperty(:leak))
  Declaration(DataProperty(:val))
  Declaration(NamedIndividual(:e0))
  Declaration(NamedIndividual(:d0))
  Declaration(NamedIndividual(:z0))
  SubObjectPropertyOf(:hq :has_char)
  ObjectPropertyRange(:hq :Quality)
  SubObjectPropertyOf({chain} :leak)
  ObjectPropertyRange(:leak :Mark)
  ObjectPropertyAssertion(:has_char :e0 :d0)
  ObjectPropertyAssertion(:r1 :z0 :e0)
  ClassAssertion(:Quality :d0)
  DataPropertyAssertion(:val :e0 "7"^^xsd:integer)
  DLSafeRule(
    Body(ObjectPropertyAtom(:has_char Variable(:e) Variable(:d)) ClassAtom(:Quality Variable(:d)))
    Head(ObjectPropertyAtom(:hq Variable(:e) Variable(:d)))
  )
)"#
        );
        // Expected entailed target of :leak is :d0 (first/middle), :e0 (inverse), or every individual (last).
        let expected_ind = match label {
            "inverse" => ":e0",
            _ => ":d0",
        };
        let out_r = classify_with_env(&format!("ch-{label}-r"), &src, &["--realize"], &[]);
        assert!(
            out_r.status.success(),
            "{label} --realize failed: {}",
            String::from_utf8_lossy(&out_r.stderr)
        );
        let vr = parse_json(&out_r);
        assert_eq!(vr["consistent"], true, "{label}: {vr}");
        assert!(
            ind_types(&vr, expected_ind).contains(":Mark"),
            "{label}: expected ({expected_ind}, :Mark) entailed via {chain}: {vr}"
        );

        let out_p = classify_with_env(&format!("ch-{label}-p"), &src, &["--properties"], &[]);
        assert!(
            out_p.status.success(),
            "{label} --properties failed: {}",
            String::from_utf8_lossy(&out_p.stderr)
        );
        assert_eq!(parse_json(&out_p)["consistent"], true);

        let out_v = classify_with_env(&format!("ch-{label}-v"), &src, &["--values"], &[]);
        assert!(
            out_v.status.success(),
            "{label} --values failed: {}",
            String::from_utf8_lossy(&out_v.stderr)
        );
        assert_eq!(parse_json(&out_v)["consistent"], true);

        let out_d = classify_with_env(&format!("ch-{label}-d"), &src, &["--different"], &[]);
        assert!(
            out_d.status.success(),
            "{label} --different failed: {}",
            String::from_utf8_lossy(&out_d.stderr)
        );
        assert_eq!(parse_json(&out_d)["consistent"], true);
    }
}

/// Regression for Defect #2 rework (`efb163cfb`): non-OWL-2 XSD/RDF datatypes
/// (`xsd:date`, `xsd:duration`, `rdf:HTML`) must NOT be matched by
/// `is_owl2_datatype_angle`, so `abox_quotient` declines value abstraction and
/// preserves exact inconsistency on `>= 4.1 MB` scaled ontologies under
/// `--lenient --unknown-datatypes=free`.
#[test]
fn a105_rework_non_owl2_xsd_rdf_datatypes_never_abstracted_in_quotient() {
    for (tag, dt, lit) in [
        ("date", "xsd:date", "\"2021-05-05\"^^xsd:date"),
        ("dur", "xsd:duration", "\"P1Y\"^^xsd:duration"),
        ("html", "rdf:HTML", "\"<b>x</b>\"^^rdf:HTML"),
    ] {
        let mut src = String::with_capacity(5_200_000);
        src.push_str(&format!(
            "Prefix(:=<http://example.org/a105dt_{tag}#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
             Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a105dt_{tag}>\n\
               Declaration(Class(:Pad))\n\
               Declaration(Class(:Bad))\n\
               Declaration(DataProperty(:f))\n\
               FunctionalDataProperty(:f)\n\
               SubClassOf(:Bad DataSomeValuesFrom(:f {dt}))\n\
               SubClassOf(:Bad DataAllValuesFrom(:f DataComplementOf({dt})))\n\
               ClassAssertion(:Bad :bad0)\n"
        ));
        const STEM: &str =
            "non_owl2_datatype_scaled_individual_padding_exceeding_four_megabyte_threshold_";
        for i in 0..18_000usize {
            src.push_str(&format!(
                "ClassAssertion(:Pad :{STEM}{i:05})\n\
                 DataPropertyAssertion(:f :{STEM}{i:05} {lit})\n"
            ));
        }
        src.push_str(")\n");
        assert!(src.len() >= 4_100_000);

        let out = classify_with_env(
            &format!("dt-{tag}"),
            &src,
            &["--lenient", "--unknown-datatypes=free"],
            &[("KM_TIMING", "1")],
        );
        assert!(
            out.status.success(),
            "{tag} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !stderr.contains("count-restricted data values abstracted"),
            "{tag}: non-OWL-2 datatype {dt} must NOT be abstracted in abox_quotient:\n{stderr}"
        );
        let v = parse_json(&out);
        assert_eq!(v["consistent"], false, "{tag}: expected inconsistent: {v}");
    }
}

/// Regression for copy-safe S3 vs guarded `pi`-pullback rework (`970a365f7`):
/// when a counted object role `:r` (`FunctionalObjectProperty(:r)`) has TWO
/// distinct asserted successors `:x1` and `:x2` carrying distinct `xsd:double`
/// values on `FunctionalDataProperty(:f)`, `copy_safe` MUST drop to `false`
/// (guarded `pi`-pullback) so `:x1` and `:x2` are NOT merged and the clash is
/// detected (`consistent == false`). Conversely, when `:r` has at most one
/// successor per subject, copy-safe S3 accepts the scaled ontology cleanly.
#[test]
fn a105_rework_copy_safe_vs_two_successor_guarded_pullback() {
    let make = |second_succ: bool| {
        let mut src = String::with_capacity(5_200_000);
        src.push_str(
            "Prefix(:=<http://example.org/a105cs#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/a105cs>\n\
               Declaration(Class(:Pad))\n\
               Declaration(Class(:Sup))\n\
               Declaration(ObjectProperty(:r))\n\
               Declaration(DataProperty(:f))\n\
               Declaration(NamedIndividual(:hub))\n\
               Declaration(NamedIndividual(:x1))\n\
               Declaration(NamedIndividual(:x2))\n\
               SubClassOf(:Pad :Sup)\n\
               FunctionalObjectProperty(:r)\n\
               FunctionalDataProperty(:f)\n\
               ClassAssertion(:Pad :x1)\n\
               ClassAssertion(:Pad :x2)\n\
               DataPropertyAssertion(:f :x1 \"1.5\"^^xsd:double)\n\
               DataPropertyAssertion(:f :x2 \"2.5\"^^xsd:double)\n\
               ObjectPropertyAssertion(:r :hub :x1)\n",
        );
        if second_succ {
            src.push_str("  ObjectPropertyAssertion(:r :hub :x2)\n");
        }
        const STEM: &str =
            "copy_safe_versus_guarded_pullback_individual_padding_exceeding_four_megabytes_";
        for i in 0..18_000usize {
            src.push_str(&format!(
                "ClassAssertion(:Pad :{STEM}{i:05})\n\
                 DataPropertyAssertion(:f :{STEM}{i:05} \"{i}.5\"^^xsd:double)\n"
            ));
        }
        src.push_str(")\n");
        assert!(src.len() >= 4_100_000);
        src
    };

    let safe_out = classify_with_env("cs-safe", &make(false), &[], &[("KM_TIMING", "1")]);
    assert!(
        safe_out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&safe_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&safe_out.stderr).contains("ABox quotient accepted"),
        "single-successor copy-safe case should accept ABox quotient"
    );
    assert_eq!(parse_json(&safe_out)["consistent"], true);

    let clash_out = classify_with_env("cs-clash", &make(true), &[], &[]);
    assert!(
        clash_out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&clash_out.stderr)
    );
    assert_eq!(
        parse_json(&clash_out)["consistent"],
        false,
        "two distinct :f-valued :r-successors under FunctionalObjectProperty(:r) MUST be inconsistent"
    );
}
