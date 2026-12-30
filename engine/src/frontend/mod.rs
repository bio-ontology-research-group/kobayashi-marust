//! OWL functional-syntax (`.ofn`) normalisation frontend.
//!
//! Rust port of `engine/py/frontend.py` + `moose.sroiq.normalisation` +
//! `engine/py/preprocess.py`. Produces the engine JSON clause set
//! (`ofn_to_clauses`) that is structurally equivalent (modulo internal-symbol
//! renaming) to `frontend.ofn_to_clauses`, plus the `iri_map` / `named` /
//! `declared` side outputs that drive `owl_classify`'s output mapping.

pub mod abox_consistency;
pub mod bottom_prepass;
pub mod bottom_role;
pub mod cbalg_source;
pub(crate) mod builtin_aliases;
pub mod clauses;
pub mod el_front;
pub mod conformance;
pub mod data_abox;
pub mod data_range;
pub(crate) mod datatype_defs;
pub mod datatypes;
pub mod data_rules;
pub(crate) mod fresh_iri;
pub mod ground_rules;
mod rule_paths;
mod rule_chains;
pub mod ground_rule_source;
pub mod named_role_bound;
pub mod data_abox_projection;
mod finite_data_rules;
mod rule_assertions;
mod pass_cache;
pub(crate) use pass_cache::with_scope as with_pass_cache;
mod isolated_rules;
pub mod iri;
pub mod lenient;
pub mod literal_profiles;
pub mod value_projection;
pub mod normalise;
pub mod object_guard;
pub mod parse;
pub mod preprocess;
pub mod profile;
mod datetime_value;
pub mod rbox;
mod rule_certificate;
mod unary_rules;
pub mod sexpr;
pub mod sorts;
pub mod synthetic;
pub mod syntax;
pub mod top_role;
pub mod universal_role;
pub(crate) mod has_key;
pub(crate) mod closed_enumerations;
pub(crate) mod data_rule_tables;
pub(crate) mod disjoint_apart;
pub(crate) mod free_datatypes;
pub(crate) mod idle_data_properties;
pub(crate) mod idle_object_properties;
pub(crate) mod idle_rules;
pub(crate) mod private_data_expr;
pub(crate) mod rule_components;
pub(crate) mod rule_data_atoms;

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use clauses::{clause, clause_into_json, Atom, DLClause, Term};
use iri::IriRegistry;

/// Largest finite range the relation clauses enumerate for data counting.
const MAX_COUNTED_COVER: usize = 4096;

/// Coverage diagnostic for data-property assertions the clause set does not
/// carry (`"<n> data-property assertion axiom(s) are unsupported"`).
pub const DATA_ASSERTIONS_UNSUPPORTED_SUFFIX: &str = " data-property assertion axiom(s) are unsupported";
/// Suffix of the `NominalAboxMeta::unsupported` diagnostic flagging DL-safe
/// rules. Rule-free native-bridge consumers see `complete = false`; the
/// native-rule bridge strips only this exact entry once every rule passes
/// admission.
pub const RULES_ABOX_UNSUPPORTED_SUFFIX: &str =
    " DL-safe rule axiom(s) require a separate ABox contract";

/// Provenance of an ABox elided by `omit_separable_abox`, retained only when
/// `KM_EXPORT_MODEL_ACTIVE` is set so `--export-model` can reconstruct the
/// ABox individuals on top of the TBox model without re-running the solver.
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SeparableAboxExport {
    #[serde(default)]
    pub positive_separable: bool,
    #[serde(default)]
    pub top_identity_separable: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ind_components: Vec<Vec<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub object_roles: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub atomic_individual_classes: Vec<(String, String)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub existential_assertions: Vec<(String, String, String)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inert_probes: Vec<(String, String)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inert_role_assertions: Vec<(String, String, String)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inert_extra_individuals: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub projected_data_assertions: Vec<(String, String, String)>,
}

/// Result of `ofn_to_clauses`: the JSON clause set plus the output-mapping
/// side data.
pub struct FrontendResult {
    pub clauses: Vec<crate::json_io::JClause>,
    /// RBox side data retained for production role-automata construction.
    pub rbox: Vec<Vec<String>>,
    /// engine-internal short name -> full IRI (port of `full_iri`'s `_short_owner`).
    pub iri_map: std::collections::BTreeMap<String, String>,
    /// internal names backed by a real IRI (port of `is_named_iri`).
    pub named: Vec<String>,
    /// short names of every `Declaration(Class(...))`.
    pub declared: Vec<String>,
    /// whether the RBox is safe for the EL completion reasoner (port of
    /// `el_route.rbox_el_safe`); lets `owl_classify` route without re-parsing.
    pub el_rbox_safe: bool,
    /// the ABox forces an individual into two disjoint named classes, so the
    /// ontology is inconsistent (see `abox_consistency`). The CB engine drops
    /// ABox clauses and would miss this, so `owl_classify` short-circuits to an
    /// inconsistent result when set.
    pub abox_inconsistent: bool,
    /// named classes provably containing at least one asserted individual
    /// (direct `ClassAssertion` plus domain/range typing of asserted roles).
    /// If classification later proves such a class unsatisfiable, the ontology
    /// is inconsistent; `owl_classify` applies that rule after the engine runs.
    pub asserted_classes: Vec<String>,
    /// Exact nominal/ABox provenance for the native Konclude bridge. Empty on
    /// nominal-free inputs; `complete=false` makes the bridge fail closed.
    pub nominal_abox: crate::json_io::NominalAboxMeta,
    /// Positive and negative `DataPropertyAssertion` axioms the clause set does
    /// not carry and whose omission is not certified harmless. The orchestrator
    /// re-runs the frontend with `KM_DATA_ASSERTION_AS_CLASS` when this is
    /// positive and publishes the remainder as dropped axioms.
    pub uncarried_data_assertions: u64,
    /// Source axioms the clause set does not represent and whose omission is
    /// not entailment-neutral, by functional-syntax head. The orchestrator
    /// publishes their total as dropped axioms of a consistent answer.
    pub dropped_source_axioms: std::collections::BTreeMap<String, u64>,
    /// Constructs this clause stream represents only approximately for the
    /// mechanism of an explicitly selected route, by kind (`Nominal`, or an
    /// ABox assertion kind that only a native HT bridge reads). Empty under
    /// automatic routing. The orchestrator ignores it unless the caller forced
    /// the route, so automatic answers and their `DROPPED` count never depend
    /// on it; on a forced route any entry makes the answer approximate.
    pub route_approximations: std::collections::BTreeMap<String, u64>,
    /// KM_HT_CARD: first-class qualified number restrictions (`define`'s `≥n`/`≤n`
    /// markers). Empty unless the frontend `KM_HT_CARD` flag is set.
    pub cardinalities: Vec<crate::json_io::CardMeta>,
    /// Fresh-concept structural provenance used by the triggered HT absorber.
    pub definers: Vec<crate::json_io::DefinerMeta>,
    /// Normalized source TBox used by pre-clausal triggered absorption.
    pub source_axioms: Vec<crate::json_io::SourceAxiomMeta>,
    /// True iff `source_axioms` captured the complete normalized `ontology.tbox()`
    /// partition (even when legitimately empty).
    pub source_axioms_complete: bool,
    /// Number of unique IEEE-754 facet intervals rewritten by `ieee_thresholds`
    /// in this frontend pass (`0` when monotone threshold rewriting did not run).
    pub ieee_thresholds_intervals: usize,
    /// `KM_CBALG_FRONT`: the ontology as `normalise` receives it
    /// (`cbalg_source::export`), for the per-run frontend check.
    pub cbalg_source: Option<serde_json::Value>,
    /// KM_HT_RULES: parsed SWRL DL-safe rules, carried to `cb_to_ht`. Empty unless
    /// the frontend `KM_HT_RULES` flag is set (so the default output is unchanged).
    pub rules: Vec<crate::json_io::JRule>,
    /// Konclude-compatible expressivity plus source/clause statistics. Carried
    /// only in the split meta channel, never in the reasoner clause input.
    pub profile: profile::OntologyProfile,
    /// Procedure selected from the source profile and, for an ELC proposal,
    /// refined by the exact normalized-clause fragment gate (`manual` for a
    /// standalone frontend invocation).
    pub route: String,
    /// Source data properties used by the clause set, when the source also
    /// has individuals or nominals; empty otherwise. Converted HT inputs carry
    /// them as `TInput::data_roles` (docs/NOMINALS-CB.md, m2197).
    pub data_roles: Vec<String>,
    /// A forced route reads a one-sorted clause stream on an input with a
    /// TBox nominal where the sort encoding would apply: it may publish no
    /// verdict at all
    /// (docs/ROUTING.md, "Forced routes"); under automatic routing the
    /// rule-consistency checker does not publish an inconsistency found on
    /// such a stream.
    pub one_sorted_data_successors: bool,
    pub separable_abox_export: Option<SeparableAboxExport>,
    /// Exact synthetic entities introduced by KM in THIS run (full IRIs),
    /// combining `frontend::synthetic::current()` with any `universal_role`
    /// entities introduced during this frontend invocation.
    pub synthetic: synthetic::SyntheticEntities,
    /// Short names of synthetic classes introduced by KM in THIS run.
    pub synthetic_classes: Vec<String>,
    /// Short names of `ground_rule_source` private classes introduced in THIS run.
    pub ground_private_classes: Vec<String>,
    /// Short names of synthetic individuals introduced by KM in THIS run
    /// (e.g. `universal_role` hub individual or `lenient` Skolem anonymous
    /// individuals). Empty when KM synthesized none.
    pub synthetic_individuals: Vec<String>,
    /// Short names of synthetic roles introduced by KM in THIS run
    /// (e.g. `universal_role` hub link/all roles). Empty when KM synthesized none.
    pub synthetic_roles: Vec<String>,
}

/// Preserve every parsed object ABox assertion together with the exact nominal
/// proxies and class markers allocated by normalization.  This is deliberately
/// redundant: source expressions make the payload auditable, while normalized
/// marker names let the fast hypertableau seed the same class expressions
/// without reverse-engineering generated symbols.  Any mismatch fails closed.
fn collect_nominal_abox(
    ontology: &syntax::Ontology,
    abox: &[DLClause],
    hooks: &normalise::GroundHooks,
    source: &profile::SourceStatistics,
    reg: &IriRegistry,
) -> crate::json_io::NominalAboxMeta {
    use crate::json_io::{NominalAboxMeta, NominalIndividualMeta, NominalRoleAssertionMeta};
    use syntax::Axiom;

    if source.abox_axioms == 0
        && hooks.nominal_to_individual.is_empty()
        && hooks.abox_nominal_to_individual.is_empty()
    {
        return NominalAboxMeta::default();
    }

    // Individuals in ascending name order (the order the former BTreeMap
    // emitted), with a hash index for the per-axiom lookups below.
    let mut index_of: crate::fxhash::FxHashMap<&str, usize> = Default::default();
    let mut individuals: Vec<NominalIndividualMeta> = Vec::new();
    for (proxy, individual) in hooks
        .nominal_to_individual
        .iter()
        .chain(hooks.abox_nominal_to_individual.iter())
    {
        let slot = *index_of.entry(individual.as_str()).or_insert_with(|| {
            individuals.push(NominalIndividualMeta {
                individual: individual.clone(),
                ..NominalIndividualMeta::default()
            });
            individuals.len() - 1
        });
        individuals[slot].proxies.push(proxy.clone());
    }
    for entry in &mut individuals {
        entry.proxies.sort();
        entry.proxies.dedup();
    }
    individuals.sort_unstable_by(|left, right| left.individual.cmp(&right.individual));
    let by_individual: crate::fxhash::FxHashMap<String, usize> = individuals
        .iter()
        .enumerate()
        .map(|(slot, entry)| (entry.individual.clone(), slot))
        .collect();
    drop(index_of);

    // Normalization emits exactly one ground concept fact per source
    // ClassAssertion.  Keep its generated marker in per-individual source order.
    // Only per-individual order matters; the leftover report below feeds an
    // ordered set, so the map itself need not be ordered.
    let mut marker_queue: crate::fxhash::FxHashMap<&str, VecDeque<&str>> = Default::default();
    for clause in abox {
        if !clause.body.is_empty() || clause.head.len() != 1 {
            continue;
        }
        if let Atom::Concept(marker, Term::Ind(individual)) = &clause.head[0] {
            marker_queue
                .entry(individual.as_str())
                .or_default()
                .push_back(marker.as_str());
        }
    }

    // Collected unordered, then sorted and deduplicated once: the same
    // contents and order as the former ordered sets.
    let mut different: Vec<(String, String)> = Vec::new();
    let mut same: Vec<(String, String)> = Vec::new();
    let mut role_assertions: Vec<NominalRoleAssertionMeta> = Vec::new();
    let mut negative_role_assertions: Vec<NominalRoleAssertionMeta> = Vec::new();
    let mut unsupported = BTreeSet::new();
    let mut parsed_class = 0u64;
    let mut parsed_role = 0u64;
    let mut parsed_negative_role = 0u64;
    let mut parsed_different_pairs = 0u64;
    let mut parsed_same_pairs = 0u64;

    fn require_individual(
        by_individual: &crate::fxhash::FxHashMap<String, usize>,
        unsupported: &mut BTreeSet<String>,
        individual: &str,
        context: &str,
    ) -> bool {
        if by_individual.contains_key(individual) {
            true
        } else {
            unsupported.insert(format!(
                "{context} individual {individual} has no normalizer nominal proxy"
            ));
            false
        }
    }

    for axiom in ontology.abox() {
        match axiom {
            Axiom::ConceptAssertion(concept, individual) => {
                parsed_class += 1;
                if !require_individual(
                    &by_individual,
                    &mut unsupported,
                    individual,
                    "ClassAssertion",
                ) {
                    continue;
                }
                let marker = marker_queue
                    .get_mut(individual.as_str())
                    .and_then(VecDeque::pop_front);
                match marker {
                    Some(marker) => {
                        let entry = &mut individuals[by_individual[individual.as_str()]];
                        entry.assertions.push(normalise::nnf(concept));
                        entry.assertion_markers.push(marker.to_string());
                    }
                    None => {
                        unsupported.insert(format!(
                            "ClassAssertion({individual}) has no normalized marker"
                        ));
                    }
                }
            }
            Axiom::RoleAssertion(role, source, target) => {
                parsed_role += 1;
                if iri::is_builtin_object_property_iri(&reg.full_iri(role)) {
                    unsupported.insert(format!("ObjectPropertyAssertion uses builtin role {role}"));
                    continue;
                }
                let covered = require_individual(
                    &by_individual,
                    &mut unsupported,
                    source,
                    "ObjectPropertyAssertion",
                ) & require_individual(
                    &by_individual,
                    &mut unsupported,
                    target,
                    "ObjectPropertyAssertion",
                );
                if covered {
                    role_assertions.push(NominalRoleAssertionMeta {
                        role: role.clone(),
                        source: source.clone(),
                        target: target.clone(),
                    });
                }
            }
            Axiom::NegativeRoleAssertion(role, source, target) => {
                parsed_negative_role += 1;
                let full_role = reg.full_iri(role);
                if full_role == iri::OWL_BOTTOM_OBJECT_PROPERTY_IRI {
                    // `¬owl:bottomObjectProperty(a, b)` is a tautology in every
                    // OWL 2 interpretation (`(a, b) ∉ ∅`).
                    continue;
                }
                if iri::is_builtin_object_property_iri(&full_role) {
                    unsupported.insert(format!(
                        "NegativeObjectPropertyAssertion uses builtin role {role}"
                    ));
                    continue;
                }
                let covered = require_individual(
                    &by_individual,
                    &mut unsupported,
                    source,
                    "NegativeObjectPropertyAssertion",
                ) & require_individual(
                    &by_individual,
                    &mut unsupported,
                    target,
                    "NegativeObjectPropertyAssertion",
                );
                if covered {
                    negative_role_assertions.push(NominalRoleAssertionMeta {
                        role: role.clone(),
                        source: source.clone(),
                        target: target.clone(),
                    });
                }
            }
            Axiom::DifferentIndividuals(left, right) => {
                parsed_different_pairs += 1;
                let covered = require_individual(
                    &by_individual,
                    &mut unsupported,
                    left,
                    "DifferentIndividuals",
                ) & require_individual(
                    &by_individual,
                    &mut unsupported,
                    right,
                    "DifferentIndividuals",
                );
                if covered {
                    let pair = if left <= right {
                        (left.clone(), right.clone())
                    } else {
                        (right.clone(), left.clone())
                    };
                    different.push(pair);
                }
            }
            Axiom::SameIndividual(left, right) => {
                parsed_same_pairs += 1;
                let covered =
                    require_individual(&by_individual, &mut unsupported, left, "SameIndividual")
                        & require_individual(
                            &by_individual,
                            &mut unsupported,
                            right,
                            "SameIndividual",
                        );
                if covered {
                    let pair = if left <= right {
                        (left.clone(), right.clone())
                    } else {
                        (right.clone(), left.clone())
                    };
                    same.push(pair);
                }
            }
            _ => {
                unsupported.insert("unsupported parsed ABox axiom".to_string());
            }
        }
    }
    for (individual, markers) in marker_queue {
        if !markers.is_empty() {
            unsupported.insert(format!(
                "{individual} has {} unmatched normalized ClassAssertion marker(s)",
                markers.len()
            ));
        }
    }

    // A repeated source axiom is one parsed axiom (`Ontology::add` keeps a
    // set); count its repetitions as covered.
    parsed_class += ontology.duplicate_abox_axioms("ClassAssertion");
    parsed_role += ontology.duplicate_abox_axioms("ObjectPropertyAssertion");
    parsed_negative_role += ontology.duplicate_abox_axioms("NegativeObjectPropertyAssertion");
    parsed_same_pairs += ontology.duplicate_abox_axioms("SameIndividual");
    parsed_different_pairs += ontology.duplicate_abox_axioms("DifferentIndividuals");
    let source_count = |kind: &str| source.axiom_types.get(kind).copied().unwrap_or(0);
    let source_object_role = source_count("ObjectPropertyAssertion");
    let source_negative_object_role = source_count("NegativeObjectPropertyAssertion");
    let source_data_role =
        source_count("DataPropertyAssertion") + source_count("NegativeDataPropertyAssertion");
    let source_same = source_count("SameIndividual");
    let source_different = source_count("DifferentIndividuals");
    let recognized_source_abox = source_count("ClassAssertion")
        + source_object_role
        + source_negative_object_role
        + source_data_role
        + source_same
        + source_different;

    // Converted data assertions arrive as parsed class assertions; match each
    // side against its own source count.
    // The literal-profile abstraction can map several source assertions to
    // one class assertion: match parsed class assertions against the class
    // assertions the conversion added, and source data assertions against
    // the source assertions it carried.
    let converted_data = ontology.data_assertions_as_class();
    let converted_class = ontology.data_assertion_class_axioms();
    if parsed_class != source.class_assertions + converted_class {
        unsupported.insert(format!(
            "source/parsed ClassAssertion mismatch ({}+{converted_class}/{parsed_class})",
            source.class_assertions
        ));
    }
    if parsed_role != source_object_role {
        unsupported.insert(format!(
            "source/parsed ObjectPropertyAssertion mismatch ({source_object_role}/{parsed_role})"
        ));
    }
    if parsed_negative_role != source_negative_object_role {
        unsupported.insert(format!(
            "source/parsed NegativeObjectPropertyAssertion mismatch ({source_negative_object_role}/{parsed_negative_role})"
        ));
    }
    // Every positive data assertion converted to its class assertion is
    // covered; anything else (negative or unconverted ones) is not.
    if source_data_role != converted_data {
        unsupported.insert(format!("{source_data_role}{DATA_ASSERTIONS_UNSUPPORTED_SUFFIX}"));
    }
    if (source_same == 0) != (parsed_same_pairs == 0) || parsed_same_pairs < source_same {
        unsupported.insert(format!(
            "source/parsed SameIndividual mismatch ({source_same}/{parsed_same_pairs})"
        ));
    }
    // The parser expands n-ary DifferentIndividuals into every semantic pair.
    // Every well-formed source axiom contributes at least one pair.
    if (source_different == 0) != (parsed_different_pairs == 0)
        || parsed_different_pairs < source_different
    {
        unsupported.insert(format!(
            "source/parsed DifferentIndividuals mismatch ({source_different}/{parsed_different_pairs})"
        ));
    }
    if recognized_source_abox != source.abox_axioms {
        unsupported.insert(format!(
            "{} source ABox axiom(s) have an unsupported constructor",
            source.abox_axioms.saturating_sub(recognized_source_abox)
        ));
    }
    if source.rule_axioms != 0 {
        unsupported.insert(format!(
            "{}{RULES_ABOX_UNSUPPORTED_SUFFIX}",
            source.rule_axioms
        ));
    }
    for entry in &individuals {
        if entry.proxies.is_empty() || entry.assertions.len() != entry.assertion_markers.len() {
            unsupported.insert(format!(
                "individual {} has incomplete proxy/assertion-marker coverage",
                entry.individual
            ));
        }
    }

    let unsupported: Vec<String> = unsupported.into_iter().collect();
    NominalAboxMeta {
        complete: unsupported.is_empty(),
        individuals,
        same: sorted_unique(same),
        different: sorted_unique(different),
        role_assertions: sorted_unique(role_assertions),
        negative_role_assertions: sorted_unique(negative_role_assertions),
        unsupported,
        rule_domain_individuals: Vec::new(),
    }
}

/// Ascending, duplicate-free: exactly the iteration order of a `BTreeSet`
/// built from the same items.
fn sorted_unique<T: Ord>(mut items: Vec<T>) -> Vec<T> {
    items.sort_unstable();
    items.dedup();
    items
}

/// Borrowed concept names appearing in a list of JSON clauses. Declaration
/// seeding needs membership only; owning a second copy of every name made this
/// temporary set both allocation-heavy and needlessly ordered.
fn concept_names_in(clauses: &[crate::json_io::JClause]) -> crate::fxhash::FxHashSet<&str> {
    use crate::json_io::JAtom;
    let mut names = crate::fxhash::FxHashSet::default();
    for c in clauses {
        for atom in c.body.iter().chain(c.head.iter()) {
            if let JAtom::Concept { concept, .. } = atom {
                names.insert(concept.as_str());
            }
        }
    }
    names
}

fn seed_missing_declarations(clauses: &mut Vec<crate::json_io::JClause>, declared: &[String]) {
    let mut present = concept_names_in(clauses);
    let mut missing = Vec::new();
    for (index, name) in declared.iter().enumerate() {
        if present.insert(name.as_str()) {
            missing.push(index);
        }
    }
    // `present` borrows the clause vector. Release it before appending the
    // missing declaration tautologies, in source declaration order.
    drop(present);
    for index in missing {
        let name = &declared[index];
        let atom = Atom::Concept(name.clone(), Term::Var("x".to_string()));
        let self_cl: DLClause = clause([atom.clone()], [atom]);
        clauses.push(clause_into_json(self_cl));
    }
}

/// Per-stage wall timing, written to stderr when `KM_OFN_TIMING` is set. Cheap
/// (one `Instant::now()` per stage) and off by default, so the normal path is
/// unaffected.
struct StageTimer {
    on: bool,
    last: std::time::Instant,
}
impl StageTimer {
    fn new() -> Self {
        StageTimer {
            on: std::env::var_os("KM_OFN_TIMING").is_some(),
            last: std::time::Instant::now(),
        }
    }
    fn lap(&mut self, label: &str) {
        if self.on {
            let now = std::time::Instant::now();
            eprintln!(
                "[ofn-timing] {:<22} {:>8.3}s  rss={}MB hwm={}MB",
                label,
                (now - self.last).as_secs_f64(),
                read_status_mb("VmRSS:"),
                read_status_mb("VmHWM:")
            );
            self.last = now;
        }
    }
}

/// Read a `/proc/self/status` field in MB (0 if unavailable, e.g. non-Linux).
fn read_status_mb(field: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines().find(|l| l.starts_with(field)).and_then(|l| {
                l.split_whitespace()
                    .nth(1)
                    .and_then(|v| v.parse::<u64>().ok())
            })
        })
        .map(|kb| kb / 1024)
        .unwrap_or(0)
}

pub(crate) const CLASSIFIER_EXTENDED_ATOMIC_ABOX_ENV: &str = "KM_CLASSIFIER_EXTENDED_ATOMIC_ABOX";

/// Port of `frontend.ofn_to_clauses` + the `iri_map`/`named`/`declared` outputs.
pub fn ofn_to_clauses(text: &str) -> Result<FrontendResult, parse::OutOfFragment> {
    let requested = std::env::var("KM_ROUTE")
        .unwrap_or_else(|_| "manual".to_string())
        .parse::<crate::routing::Route>()
        .map_err(|error| parse::OutOfFragment(format!("configuration: {error}")))?;
    ofn_to_clauses_requested(text, requested)
}

/// Classifier-owned frontend entry point that enables extended object-fragment
/// atomic ABox projection under automatic routing while keeping the public
/// standalone `ofn` contract byte-identical.
pub(crate) fn ofn_to_clauses_for_classifier(text: &str) -> Result<FrontendResult, parse::OutOfFragment> {
    ofn_to_clauses_for_classifier_pass(text, false)
}

pub(crate) fn ofn_to_clauses_for_classifier_pass(
    text: &str,
    abort_on_uncarried_data_assertions: bool,
) -> Result<FrontendResult, parse::OutOfFragment> {
    let requested = std::env::var("KM_ROUTE")
        .unwrap_or_else(|_| "manual".to_string())
        .parse::<crate::routing::Route>()
        .map_err(|error| parse::OutOfFragment(format!("configuration: {error}")))?;
    ofn_to_clauses_representation_with(
        text,
        requested,
        false,
        true,
        abort_on_uncarried_data_assertions,
    )
}

/// Symbolic bounds require a native consumer; this wrapper deliberately does
/// not expose an owned ordinary frontend result for CB/EL publication.
pub struct SymbolicFrontendResult(FrontendResult);

impl SymbolicFrontendResult {
    pub fn evidence(&self) -> &FrontendResult { &self.0 }

    /// Build the checked source-mode native payload. This entry point does
    /// not publish answers or transfer active rules to a rule-free worker.
    pub fn source_bridge_input(&self) -> Result<crate::orchestrate::cb_to_ht::TInput, String> {
        let evidence = &self.0;
        if !evidence.rules.is_empty() || evidence.profile.source.unsupported_rule_axioms != 0 {
            return Err("symbolic source bridge cannot transfer active or unsupported rules".into());
        }
        if !evidence.dropped_source_axioms.is_empty() {
            return Err(format!(
                "symbolic source bridge cannot ignore unrepresented source axioms ({:?})",
                evidence.dropped_source_axioms
            ));
        }
        if evidence.uncarried_data_assertions > 0 {
            return Err(format!(
                "symbolic source bridge cannot ignore {} uncarried data-property assertion(s)",
                evidence.uncarried_data_assertions
            ));
        }
        if !evidence.nominal_abox.unsupported.is_empty() {
            return Err(format!(
                "symbolic source bridge cannot ignore unsupported ABox axioms ({})",
                evidence.nominal_abox.unsupported.join("; ")
            ));
        }
        let hooks = normalise::GroundHooks {
            cardinalities: evidence.cardinalities.clone(),
            definers: evidence.definers.clone(),
            source_axioms: evidence.source_axioms.clone(),
            source_axioms_complete: evidence.source_axioms_complete,
            ..Default::default()
        };
        let mut input = crate::orchestrate::cb_to_ht::convert_symbolic_source(
            &evidence.clauses, Some(&evidence.rbox),
            &evidence.named.iter().cloned().collect(), &hooks, &evidence.nominal_abox)?;
        crate::orchestrate::cb_to_ht::attach_data_roles(&mut input, &evidence.data_roles);
        Ok(input)
    }
}

/// Full frontend preprocessing with checked symbolic number provenance.
/// Worker admission and publication certificates remain separate obligations.
pub fn ofn_to_symbolic_frontend(text: &str) -> Result<SymbolicFrontendResult, parse::OutOfFragment> {
    ofn_to_clauses_representation(text, crate::routing::Route::Manual, true, false)
        .map(SymbolicFrontendResult)
}

#[cfg(test)]
mod symbolic_frontend_tests {
    #[test]
    fn full_symbolic_frontend_retains_data_and_large_bound_evidence() {
        let _test_env = crate::test_env::write();
        let mut result = super::ofn_to_symbolic_frontend(r#"Prefix(:=<http://x#>)
            Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
            Ontology(
                Declaration(Class(:A)) Declaration(Class(:F))
                Declaration(ObjectProperty(:r)) Declaration(DataProperty(:value))
                FunctionalDataProperty(:value)
                DataPropertyRange(:value xsd:float)
                SubClassOf(:A ObjectIntersectionOf(
                    ObjectMinCardinality(1000000 :r :F)
                    DataHasValue(:value "1.0"^^xsd:float))))"#).unwrap();
        let evidence = result.evidence();
        assert!(evidence.clauses.len() < 100);
        assert!(evidence.cardinalities.iter().any(|bound| bound.min && bound.n == 1_000_000));
        assert!(!evidence.source_axioms.is_empty());
        assert!(evidence.clauses.iter().any(|clause| clause.head.iter().any(|atom|
            matches!(atom, crate::json_io::JAtom::Eq { .. }))));
        assert!(evidence.clauses.iter().any(|clause| clause.body.iter().chain(&clause.head).any(|atom|
            matches!(atom, crate::json_io::JAtom::Concept { concept, .. }
                if concept == "__dt__float"))));
        assert!(result.source_bridge_input().is_ok());
        result.0.profile.source.unsupported_rule_axioms = 1;
        assert!(result.source_bridge_input().is_err());
    }
}

/// Cheap performance-only screen for the optimistic ABox parse. Every source
/// node is still fed to the complete profile builder, and a failed profile
/// reparses the full ontology. These exclusions merely avoid a second parse on
/// source shapes that the final certificate necessarily rejects.
fn likely_separable_positive_abox(text: &str) -> bool {
    const REJECT_SUBSTRINGS: &[&str] = &[
        "owl:Nothing",
        "owl#Nothing",
        "owl:topObjectProperty",
        "owl#topObjectProperty",
    ];
    const REJECT_KEYWORDS: &[&str] = &[
        "DisjointClasses",
        "DisjointUnion",
        "ObjectComplementOf",
        "ObjectMinCardinality",
        "ObjectMaxCardinality",
        "ObjectExactCardinality",
        "DataMinCardinality",
        "DataMaxCardinality",
        "DataExactCardinality",
        "DataPropertyRange",
        "FunctionalDataProperty",
        "ObjectOneOf",
        "ObjectHasValue",
        "DataHasValue",
        "HasKey",
        "DLSafeRule",
        "Import",
    ];
    sexpr::has_any_keyword_call(
        text,
        &[
            "ClassAssertion",
            "ObjectPropertyAssertion",
            "DataPropertyAssertion",
        ],
    ) && !REJECT_SUBSTRINGS.iter().any(|token| text.contains(token))
        && !sexpr::has_any_keyword_call(text, REJECT_KEYWORDS)
}

/// Cheap admission screen for speculative omission of a large atomic-class
/// ABox. This is deliberately not a semantic certificate: the streaming
/// profile and compact ABox observer later prove that every omitted source
/// axiom is an atomic class assertion in the exact positive-EL fragment. If
/// that proof fails, the recovery pass appends every omitted ABox axiom before
/// normalization. The screen only avoids constructing a giant syntax AST in
/// the common annotation-reification shape.
fn likely_atomic_class_only_abox(text: &str) -> bool {
    const REJECT_SUBSTRINGS: &[&str] = &[
        "owl:topObjectProperty",
        "owl:bottomObjectProperty",
    ];
    const REJECT_KEYWORDS: &[&str] = &[
        "ObjectPropertyAssertion",
        "NegativeObjectPropertyAssertion",
        "DataPropertyAssertion",
        "NegativeDataPropertyAssertion",
        "SameIndividual",
        "DifferentIndividuals",
        "ObjectUnionOf",
        "ObjectComplementOf",
        "ObjectAllValuesFrom",
        "ObjectMinCardinality",
        "ObjectMaxCardinality",
        "ObjectExactCardinality",
        "FunctionalObjectProperty",
        "InverseFunctionalObjectProperty",
        "InverseObjectProperties",
        "SymmetricObjectProperty",
        "AsymmetricObjectProperty",
        "IrreflexiveObjectProperty",
        "DisjointObjectProperties",
        "ObjectPropertyRange",
        "ObjectOneOf",
        "ObjectHasValue",
        "ObjectHasSelf",
        "DataSomeValuesFrom",
        "DataAllValuesFrom",
        "DataMinCardinality",
        "DataMaxCardinality",
        "DataExactCardinality",
        "DataHasValue",
        "DatatypeRestriction",
        "DataOneOf",
        "HasKey",
        "DLSafeRule",
        "Import",
    ];
    sexpr::has_keyword_call(text, "ClassAssertion")
        && !REJECT_SUBSTRINGS.iter().any(|token| text.contains(token))
        && !sexpr::has_any_keyword_call(text, REJECT_KEYWORDS)
}

/// Prove that a role-free collection of existential ABox assertions can be
/// checked through the ordinary TBox classification.
///
/// Each assertion must be `a : exists R.C`, for one named role R and a named
/// filler C. R may not occur in a TBox concept or in a constraining RBox axiom;
/// the sole admitted RBox occurrence is `R o S <= R`. R may have no domain or
/// range either: a named one is not an `Axiom` but a retained source node, and
/// `has_domain_or_range` looks there. If every C is satisfiable,
/// take one pointed model per assertion, add a fresh root for each individual,
/// connect that root to the assertion's witness by R, and close R under the
/// admitted chains. R is otherwise semantically unread, so this construction
/// preserves every component model and satisfies all assertions. The existing
/// disjoint-union certificate then proves that projecting the ABox preserves
/// the public named-class taxonomy.
fn existential_witness_abox_projection(
    ontology: &syntax::Ontology,
    profile: &profile::OntologyProfile,
    has_domain_or_range: impl Fn(&str) -> bool,
) -> Option<BTreeSet<String>> {
    use syntax::{Axiom, Concept, Role};

    if !profile.disjoint_union_abox_candidate
        || profile.source.bottom_role_occurrences != 0
        || profile.source.abox_axioms == 0
        || profile.source.abox_axioms != profile.source.class_assertions
    {
        return None;
    }

    let mut assertion_role: Option<&str> = None;
    let mut fillers = BTreeSet::new();
    let mut parsed_assertions = 0u64;
    for axiom in ontology.abox() {
        let Axiom::ConceptAssertion(Concept::Exists(Role::Name(role), filler), _) = axiom else {
            return None;
        };
        let Concept::Name(filler) = filler.as_ref() else {
            return None;
        };
        if assertion_role.is_some_and(|established| established != role) {
            return None;
        }
        assertion_role = Some(role);
        fillers.insert(filler.clone());
        parsed_assertions += 1;
    }
    // The streaming and parsed views must account for exactly the same ABox.
    // Any unsupported or newly introduced assertion shape fails closed here.
    if parsed_assertions == 0 || parsed_assertions != profile.source.class_assertions {
        return None;
    }
    let role = assertion_role?;
    if has_domain_or_range(role) {
        return None;
    }

    fn concept_mentions_role(concept: &Concept, sought: &str) -> bool {
        let role_matches = |role: &Role| match role {
            Role::Name(name) | Role::Inverse(name) => name == sought,
            Role::Universal => false,
        };
        match concept {
            Concept::Not(operand) => concept_mentions_role(operand, sought),
            Concept::And(operands) | Concept::Or(operands) => operands
                .iter()
                .any(|operand| concept_mentions_role(operand, sought)),
            Concept::Exists(role, filler)
            | Concept::Forall(role, filler)
            | Concept::AtLeast(_, role, filler)
            | Concept::AtMost(_, role, filler) => {
                role_matches(role) || concept_mentions_role(filler, sought)
            }
            Concept::HasSelf(role) => role_matches(role),
            Concept::Name(_) | Concept::Top | Concept::Bottom | Concept::Nominal(_) => false,
        }
    }

    for axiom in ontology.tbox() {
        let touches = match axiom {
            Axiom::SubClassOf(left, right)
            | Axiom::EquivalentClasses(left, right)
            | Axiom::DisjointClasses(left, right) => {
                concept_mentions_role(left, role) || concept_mentions_role(right, role)
            }
            _ => unreachable!("Ontology::tbox returned a non-TBox axiom"),
        };
        if touches {
            return None;
        }
    }

    for axiom in ontology.rbox() {
        let admitted_chain = matches!(axiom,
            Axiom::RoleChain(chain, head)
                if head == role
                    && chain.first().is_some_and(|first| first == role)
                    && chain.iter().skip(1).all(|member| member != role));
        let mentions = match axiom {
            Axiom::RoleInclusion(sub, sup)
            | Axiom::InverseRoles(sub, sup)
            | Axiom::DisjointRoles(sub, sup) => sub == role || sup == role,
            Axiom::RoleChain(chain, head) => {
                head == role || chain.iter().any(|member| member == role)
            }
            Axiom::TransitiveRole(member)
            | Axiom::SymmetricRole(member)
            | Axiom::AsymmetricRole(member)
            | Axiom::ReflexiveRole(member)
            | Axiom::IrreflexiveRole(member)
            | Axiom::FunctionalRole(member)
            | Axiom::InverseFunctionalRole(member) => member == role,
            _ => unreachable!("Ontology::rbox returned a non-RBox axiom"),
        };
        if mentions && !admitted_chain {
            return None;
        }
    }

    Some(fillers)
}

/// Replace a positive, equality-free, inert-role ABox by one fresh internal
/// satisfiability probe per individual (`__km_abox_probe_N`) when the ground
/// role graph is semantically unread by the terminology and unconstrained by
/// the RBox.
///
/// # Exact Precondition
///
/// Let `O = (T, R, A)` be the parsed OWL 2 DL ontology (after `builtin_aliases`,
/// `datatype_defs`, `has_key`, `universal_role`, `bottom_role`, and vacuous
/// `top_role` elision). `inert_role_abox_probes` admits `O` if and only if ALL
/// of the following clauses hold:
///
/// 1. **Automatic, non-rewritten invocation**: `requested == Route::Auto`,
///    neither `KM_NO_SEPARABLE_ABOX_ELISION` nor `KM_NO_INERT_ROLE_ABOX_PROBES`
///    is set (the latter is set inside every `idle_rules` probe, making a40's
///    `HasKey -> idle_rules -> idle_object_properties -> inert_role_abox_probes`
///    pipeline impossible by construction), no universal-role hub was
///    synthesized, no Lean certification mode (HT, CB, CBAlg, EL-front, or
///    `KM_LEAN_CHECKERS`) is active, and `O` is not already handled by
///    `positive_abox_tbox_separable` or `positive_el_abox_materializable`.
/// 2. **No dropped axioms, imports, rules, keys, datatypes, or data properties**:
///    `ontology.dropped_source_axioms().is_empty()`, `imports == 0`,
///    `rule_axioms == 0`, `unsupported_rule_axioms == 0`, `HasKey == 0`,
///    `ontology.rules()` and `ontology.datatype_rules()` are empty,
///    `declared_data_properties == 0`, `distinct_data_properties == 0`,
///    `datatype_constructors == 0`, `!expressivity.datatype`,
///    `data_assertions_as_class == 0`, and `!expressivity.grounding`.
///    This excludes every DL-safe rule, every `HasKey` (both raw and lowered to
///    `DLSafeRule`), every datatype restriction/definition, and every data
///    property / data assertion / `FunctionalDataProperty` axiom.
/// 3. **Whitelisted top-level axiom kinds**: every top-level axiom in
///    `source.axiom_types` is either non-logical (`Declaration`, `Annotation*`),
///    a TBox axiom (`SubClassOf`, `EquivalentClasses`, `DisjointClasses`,
///    `DisjointUnion`), a positive RBox axiom (`SubObjectPropertyOf`,
///    `EquivalentObjectProperties`, `InverseObjectProperties`,
///    `TransitiveObjectProperty`, `SymmetricObjectProperty`,
///    `ReflexiveObjectProperty`), or an admitted ABox axiom (`ClassAssertion`,
///    `ObjectPropertyAssertion`, `DifferentIndividuals`; `NegativeObjectPropertyAssertion`
///    reaches the ABox AST check only to log its specific decline reason and is
///    unconditionally rejected there and by count). Every domain, range,
///    functional, inverse-functional, asymmetric, irreflexive, disjoint-role,
///    data-property, key, rule, `SameIndividual`, or unknown axiom is rejected.
/// 4. **No nominals, self, cardinalities, or top/bottom properties**:
///    `nominals == 0`, `object_nominal_concepts == 0`, `top_nominal_covers == 0`,
///    `has_values == 0`, `has_self == 0`, `min/max/exact_cardinalities == 0`,
///    `!expressivity.cardinality`, `!expressivity.qualified_cardinality`,
///    `!expressivity.functionality`, `functional_role_axioms == 0`,
///    `inverse_functional_role_axioms == 0`, `domain_axioms == 0`,
///    `range_axioms == 0`, `bottom_role_occurrences == 0`, and either
///    `!expressivity.universal_role` or `universal_role_elided` (every
///    occurrence of `owl:topObjectProperty` was a vacuous super-property and
///    has been removed). No TBox, RBox, or ABox role resolves to a built-in
///    top/bottom property.
/// 5. **TBox concept whitelist**: every TBox axiom mentions only `Name`
///    (non-`__dt__`, non-`__km_abox_probe_`), `Top`, `Bottom`, `Not`, `And`,
///    `Or`, and `Exists`/`Forall` over named or inverted non-builtin object
///    roles. Every role `r` occurring inside `Exists`/`Forall` (ignoring
///    polarity and inversion) is recorded in `read_roles`.
/// 6. **ABox shape and exact source coverage**: `abox_axioms > 0`,
///    `class_assertions > 0`, `ObjectPropertyAssertion > 0`, and every parsed
///    ABox axiom is one of:
///    - `ConceptAssertion(Name(C), a)` (non-builtin named class `C`; `owl:Thing`
///      and `owl:Nothing` parse as `Top`/`Bottom` and are rejected),
///    - `RoleAssertion(r, a, b)` (non-builtin object role `r`; `ObjectInverseOf`
///      assertions were already flipped by `parse.rs` to `RoleAssertion(r, b, a)`),
///    - `DifferentIndividuals(a, b)` with `a != b`.
///    `SameIndividual`, `NegativeRoleAssertion`, and complex `ConceptAssertion`
///    are rejected. Parsed + deduplicated counts must match the source profile
///    counts exactly, and `memberships` and `active_roles` must be non-empty.
/// 7. **Positive RBox and sound touch-closure**: every RBox axiom is one of
///    `RoleInclusion`, `RoleChain`, `InverseRoles`, `TransitiveRole`,
///    `SymmetricRole`, `ReflexiveRole` over non-builtin object roles. Let
///    `touched_roles` be the least superset of `active_roles` closed under:
///    - `RoleInclusion(sub, sup)`: `sub in touched => sup in touched`,
///    - `InverseRoles(l, r)`: `l in touched || r in touched => l, r in touched`
///      (this also tracks `__inv__r` proxies synthesized by `parse.rs` for
///      `ObjectInverseOf` inside inclusions and chains),
///    - `RoleChain(parts, head)`: `parts.iter().any(|p| p in touched) => head in touched`
///      (any single touched body role can compose with body roles already
///      populated in component models by `ReflexiveObjectProperty`, TBox
///      existentials, or negated universals; fixes a40 OLDER-2).
///    Then `touched_roles` must contain no built-in property and must be
///    disjoint from `read_roles`.
/// 8. **Punning and probe freshness**: `IriRegistry` escapes every user IRI
///    starting with `__` to `km_src_...`, so `__km_abox_probe_N` never aliases
///    any user class, role, or individual. Under OWL 2 Direct Semantics, class,
///    object-property, and individual interpretations of a punned IRI are
///    independent, and `read_roles`, `touched_roles`, and `memberships` keep
///    them in separate maps.
///
/// # Soundness and Completeness Argument
///
/// Let `O' = (T union { P_a <= C | a in dom(C), C in C(a) }, R, empty)` where
/// `P_a = __km_abox_probe_i` is fresh for each individual `a` with asserted
/// named classes `C(a) != empty`.
///
/// - `(=>)` Any model `I |= O` extends to `I' |= O'` by setting
///   `P_a^{I'} = { a^I } != empty` (for anonymous individuals, using the
///   witness assignment of `I`). Hence if `O` is consistent, `O'` is consistent
///   and every `P_a` is satisfiable in `O'`; and every public subsumption
///   `O' |= A <= B` holds in `I`, so `O |= A <= B`.
/// - `(<=)` Suppose `O'` is consistent and every `P_a` is satisfiable in `O'`.
///   Let `I_0 |= O'` be any model of `O'` (e.g. a countermodel witnessing
///   `O' |/= A <= B`). For each `a in dom(C)`, choose a model `I_a |= O'` and
///   witness `w_a in P_a^{I_a}` (so `w_a in C^{I_a}` for all `C in C(a)`). For
///   each remaining individual `a`, take a fresh copy `I_a` of `I_0` and any
///   `w_a in Delta^{I_a}` (non-empty). Form the disjoint union
///   `U = I_0 uplus biguplus_a I_a` with `a^U = w_a`. Because `O` has no
///   nominals, no universal role, no rules/keys, and no data properties, every
///   TBox and RBox axiom evaluates locally per connected component, so
///   `U |= T` and `U |= R`; moreover distinct individuals lie in disjoint
///   components, so `U |= DifferentIndividuals`.
///   Now obtain `J` from `U` by keeping `Delta^J = Delta^U` and all class
///   interpretations `A^J = A^U`, adding `E_0 = {(a^U, b^U) | r(a,b) in A}`
///   to `r`, and taking the least fixpoint closure under the positive RBox `R`.
///   By induction on the fixpoint steps: for every role `q notin touched_roles`,
///   no base assertion targets `q`, and every RBox rule with head `q`
///   (`RoleInclusion`, `InverseRoles`, `RoleChain`, `SymmetricRole`,
///   `TransitiveRole`, `ReflexiveRole`) reads only roles outside `touched_roles`
///   (for `RoleChain`, if any body role were in `touched_roles`, closure would
///   put `q in touched_roles`), whose extensions equal those in `U`; since
///   `U |= R`, no new edge is ever added to `q`. Therefore `q^J = q^U` for
///   every `q notin touched_roles`.
///   Because `touched_roles intersect read_roles = empty`, every role occurring
///   in `T` has identical extension in `J` and `U`, so `C^J = C^U` for every
///   TBox concept `C`, giving `J |= T`. By construction `J |= R` (all RBox
///   axioms are positive) and `J |= A` (class assertions hold at `w_a`,
///   positive role assertions are in `E_0`, and distinct individuals remain
///   distinct). Since `I_0` embeds into `J` with unchanged class extensions,
///   `J` witnesses both consistency of `O` and `O |/= A <= B`.
///
/// Every engine arm that can publish a result for `O'` classifies all `P_a`
/// probes and the orchestrator enforces a fail-closed probe coverage guard.
fn inert_role_abox_probes(
    ontology: &syntax::Ontology,
    profile: &profile::OntologyProfile,
    reg: &IriRegistry,
    universal_role_elided: bool,
) -> Option<Vec<(String, String, Vec<String>)>> {
    use syntax::{Axiom, Concept, Role};

    let debug = std::env::var_os("KM_DEBUG_INERT_ABOX").is_some();

    // Positive-separable and positive-EL ABoxes already have a direct probe-free
    // theorem (`Route::Elc`). Keep the two certificates mutually exclusive.
    if profile.positive_abox_tbox_separable || profile.positive_el_abox_materializable {
        if debug {
            eprintln!("KM_DEBUG_INERT_ABOX decline=positive-separable");
        }
        return None;
    }

    let source = &profile.source;
    let source_count = |name: &str| source.axiom_types.get(name).copied().unwrap_or(0);
    let axiom_kind_allowed = |kind: &str| {
        matches!(
            kind,
            "Declaration"
                | "Annotation"
                | "AnnotationAssertion"
                | "SubAnnotationPropertyOf"
                | "AnnotationPropertyDomain"
                | "AnnotationPropertyRange"
                | "SubClassOf"
                | "EquivalentClasses"
                | "DisjointClasses"
                | "DisjointUnion"
                | "SubObjectPropertyOf"
                | "EquivalentObjectProperties"
                | "InverseObjectProperties"
                | "TransitiveObjectProperty"
                | "SymmetricObjectProperty"
                | "ReflexiveObjectProperty"
                | "ClassAssertion"
                | "ObjectPropertyAssertion"
                | "DifferentIndividuals"
                // Rejected unconditionally in the AST check below (and by count
                // after it), preserving the `decline=abox axiom=NegativeRoleAssertion`
                // diagnostic.
                | "NegativeObjectPropertyAssertion"
        )
    };
    if source.abox_axioms == 0
        || source.class_assertions == 0
        || source.role_assertions == 0
        || !ontology.dropped_source_axioms().is_empty()
        || !source.axiom_types.keys().all(|k| axiom_kind_allowed(k))
        || source.imports != 0
        || source.rule_axioms != 0
        || source.unsupported_rule_axioms != 0
        || source_count("HasKey") != 0
        || ontology.rules().next().is_some()
        || ontology.datatype_rules().next().is_some()
        || source.declared_data_properties != 0
        || source.distinct_data_properties != 0
        || source.datatype_constructors != 0
        || ontology.data_assertions_as_class() != 0
        || source.nominals != 0
        || source.object_nominal_concepts != 0
        || source.top_nominal_covers != 0
        || source.has_values != 0
        || source.has_self != 0
        || source.min_cardinalities != 0
        || source.max_cardinalities != 0
        || source.exact_cardinalities != 0
        || profile.expressivity.cardinality
        || profile.expressivity.qualified_cardinality
        || profile.expressivity.functionality
        || source.functional_role_axioms != 0
        || source.inverse_functional_role_axioms != 0
        // A domain or range is precisely a reader of an asserted ground role
        // edge. These source constructs are retained as RBox side data rather
        // than syntax::Axiom values, so reject them explicitly here.
        || source.domain_axioms != 0
        || source.range_axioms != 0
        || source.bottom_role_occurrences != 0
        || (profile.expressivity.universal_role && !universal_role_elided)
        || profile.expressivity.datatype
        || profile.expressivity.grounding
        // Parsed DifferentIndividuals is expanded pairwise, so parsed and
        // source axiom counts need not agree. Prove source coverage by
        // constructor instead: these are exactly the variants inspected below.
        || source.abox_axioms
            != source
                .class_assertions
                .saturating_add(source.role_assertions)
                .saturating_add(source_count("DifferentIndividuals"))
    {
        if debug {
            eprintln!("KM_DEBUG_INERT_ABOX decline=source-profile");
        }
        return None;
    }

    let is_builtin_role = |role: &str| iri::is_builtin_property_iri(&reg.full_iri(role));

    // Record every object-role label whose extension a concept can inspect.
    // Number restrictions, self, nominals, datatypes, and the universal role
    // were already rejected above; the recursive walk is polarity-independent
    // so Boolean nesting cannot hide a reader.
    fn collect_read_roles(
        concept: &Concept,
        roles: &mut HashSet<String>,
        is_builtin_role: &impl Fn(&str) -> bool,
    ) -> bool {
        match concept {
            Concept::Name(name) => {
                !name.starts_with("__dt__") && !crate::calc::is_abox_probe_concept(name)
            }
            Concept::Top | Concept::Bottom => true,
            Concept::Nominal(_) => false,
            Concept::Not(inner) => collect_read_roles(inner, roles, is_builtin_role),
            Concept::And(parts) | Concept::Or(parts) => parts
                .iter()
                .all(|part| collect_read_roles(part, roles, is_builtin_role)),
            Concept::Exists(role, filler) | Concept::Forall(role, filler) => {
                let role = match role {
                    Role::Name(role) | Role::Inverse(role) => role,
                    Role::Universal => return false,
                };
                if is_builtin_role(role) {
                    return false;
                }
                roles.insert(role.clone());
                collect_read_roles(filler, roles, is_builtin_role)
            }
            Concept::AtLeast(..) | Concept::AtMost(..) | Concept::HasSelf(..) => false,
        }
    }

    let mut read_roles = HashSet::new();
    for axiom in ontology.tbox() {
        let safe = match axiom {
            Axiom::SubClassOf(left, right)
            | Axiom::EquivalentClasses(left, right)
            | Axiom::DisjointClasses(left, right) => {
                collect_read_roles(left, &mut read_roles, &is_builtin_role)
                    && collect_read_roles(right, &mut read_roles, &is_builtin_role)
            }
            _ => unreachable!("Ontology::tbox returned a non-TBox axiom"),
        };
        if !safe {
            if debug {
                eprintln!("KM_DEBUG_INERT_ABOX decline=tbox axiom={axiom:?}");
            }
            return None;
        }
    }

    let mut memberships: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut touched_roles = HashSet::new();
    let mut parsed_class_assertions = 0u64;
    let mut parsed_role_assertions = 0u64;
    for axiom in ontology.abox() {
        match axiom {
            Axiom::ConceptAssertion(Concept::Name(class), individual) => {
                if class.starts_with("__dt__") || crate::calc::is_abox_probe_concept(class) {
                    if debug {
                        eprintln!("KM_DEBUG_INERT_ABOX decline=abox axiom={axiom:?}");
                    }
                    return None;
                }
                memberships
                    .entry(individual.clone())
                    .or_default()
                    .insert(class.clone());
                parsed_class_assertions += 1;
            }
            Axiom::RoleAssertion(role, ..) => {
                if is_builtin_role(role) {
                    if debug {
                        eprintln!("KM_DEBUG_INERT_ABOX decline=builtin-object-property role={role}");
                    }
                    return None;
                }
                touched_roles.insert(role.clone());
                parsed_role_assertions += 1;
            }
            Axiom::DifferentIndividuals(left, right) => {
                if left == right {
                    if debug {
                        eprintln!("KM_DEBUG_INERT_ABOX decline=abox axiom={axiom:?}");
                    }
                    return None;
                }
            }
            Axiom::ConceptAssertion(..)
            | Axiom::NegativeRoleAssertion(..)
            | Axiom::SameIndividual(..) => {
                if debug {
                    eprintln!("KM_DEBUG_INERT_ABOX decline=abox axiom={axiom:?}");
                }
                return None;
            }
            _ => unreachable!("Ontology::abox returned a non-ABox axiom"),
        }
    }
    if memberships.is_empty()
        || touched_roles.is_empty()
        || source_count("NegativeObjectPropertyAssertion") != 0
        || source_count("DataPropertyAssertion") != 0
        || source_count("NegativeDataPropertyAssertion") != 0
        || parsed_class_assertions.saturating_add(ontology.duplicate_abox_axioms("ClassAssertion"))
            != source.class_assertions
        || parsed_role_assertions
            .saturating_add(ontology.duplicate_abox_axioms("ObjectPropertyAssertion"))
            != source_count("ObjectPropertyAssertion")
    {
        if debug {
            eprintln!("KM_DEBUG_INERT_ABOX decline=abox-coverage");
        }
        return None;
    }

    let rbox: Vec<&Axiom> = ontology.rbox().collect();
    for axiom in &rbox {
        let rbox_ok = match *axiom {
            Axiom::RoleInclusion(sub, sup) => !is_builtin_role(sub) && !is_builtin_role(sup),
            Axiom::RoleChain(parts, head) => {
                !is_builtin_role(head) && parts.iter().all(|part| !is_builtin_role(part))
            }
            Axiom::InverseRoles(left, right) => !is_builtin_role(left) && !is_builtin_role(right),
            Axiom::TransitiveRole(role)
            | Axiom::SymmetricRole(role)
            | Axiom::ReflexiveRole(role) => !is_builtin_role(role),
            Axiom::AsymmetricRole(_)
            | Axiom::IrreflexiveRole(_)
            | Axiom::FunctionalRole(_)
            | Axiom::InverseFunctionalRole(_)
            | Axiom::DisjointRoles(..) => false,
            _ => unreachable!("Ontology::rbox returned a non-RBox axiom"),
        };
        if !rbox_ok {
            if debug {
                eprintln!("KM_DEBUG_INERT_ABOX decline=rbox axiom={axiom:?}");
            }
            return None;
        }
    }

    // Close `touched_roles` under every positive RBox operation that can
    // propagate a ground edge to another role label:
    // - `RoleInclusion(sub, sup)`: edge in `sub` implies edge in `sup`.
    // - `InverseRoles(l, r)`: edge in either implies reversed edge in the other
    //   (also handles `__inv__r` proxies from `ObjectInverseOf`).
    // - `RoleChain(parts, head)`: ANY touched body role can compose with body
    //   roles already populated in component models (by `ReflexiveObjectProperty`,
    //   TBox existentials, negated universals, etc.) to produce a new `head`
    //   edge; therefore `parts.iter().any(|r| touched_roles.contains(r))` marks
    //   `head` touched (fixing a40 OLDER-2).
    // - `TransitiveRole`, `SymmetricRole`, `ReflexiveRole` never write to a
    //   different role label (and reflexivity already holds in every component
    //   model `I_i`), so they preserve `q^J = q^U` for all `q notin touched_roles`.
    loop {
        let mut changed = false;
        for axiom in &rbox {
            match *axiom {
                Axiom::RoleInclusion(sub, sup) if touched_roles.contains(sub) => {
                    changed |= touched_roles.insert(sup.clone());
                }
                Axiom::RoleChain(parts, head)
                    if parts.iter().any(|role| touched_roles.contains(role)) =>
                {
                    changed |= touched_roles.insert(head.clone());
                }
                Axiom::InverseRoles(left, right)
                    if touched_roles.contains(left) || touched_roles.contains(right) =>
                {
                    changed |= touched_roles.insert(left.clone());
                    changed |= touched_roles.insert(right.clone());
                }
                Axiom::TransitiveRole(_)
                | Axiom::SymmetricRole(_)
                | Axiom::ReflexiveRole(_) => {}
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    if touched_roles.iter().any(|r| is_builtin_role(r)) {
        if debug {
            eprintln!("KM_DEBUG_INERT_ABOX decline=builtin-object-property");
        }
        return None;
    }

    let mut observable: Vec<String> = touched_roles.intersection(&read_roles).cloned().collect();
    observable.sort();
    if !observable.is_empty() {
        if debug {
            eprintln!("KM_DEBUG_INERT_ABOX decline=observable-ground-role roles={observable:?}");
        }
        return None;
    }
    if debug {
        eprintln!(
            "KM_DEBUG_INERT_ABOX accept probes={} source_abox={}",
            memberships.len(),
            source.abox_axioms
        );
    }
    Some(
        memberships
            .into_iter()
            .enumerate()
            .map(|(index, (individual, classes))| {
                (
                    individual,
                    format!("__km_abox_probe_{index}"),
                    classes.into_iter().collect(),
                )
            })
            .collect(),
    )
}

/// Route-explicit frontend core. Production selects `requested` from KM_ROUTE;
/// tests use the wrapper below so they can exercise automatic routing without
/// relying on a pre-existing KM_ROUTE value.
fn ofn_to_clauses_requested(
    text: &str,
    requested: crate::routing::Route,
) -> Result<FrontendResult, parse::OutOfFragment> {
    ofn_to_clauses_representation(text, requested, false, false)
}

thread_local! {
    static TRUSTED_REWRITE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` with source re-validation disabled for the frontend calls it makes
/// on this thread. Only the orchestrator calls this, and only for a document
/// it registered as its own rewrite of an already-validated source
/// (`orchestrate::TrustedRewrite`): the explicit proof, never content.
pub fn with_trusted_rewrite<R>(f: impl FnOnce() -> R) -> R {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            TRUSTED_REWRITE.with(|flag| flag.set(self.0));
        }
    }
    let _reset = Reset(TRUSTED_REWRITE.with(|flag| flag.replace(true)));
    f()
}

fn ofn_to_clauses_representation(
    text: &str,
    requested: crate::routing::Route,
    symbolic: bool,
    enable_extended_atomic: bool,
) -> Result<FrontendResult, parse::OutOfFragment> {
    ofn_to_clauses_representation_with(text, requested, symbolic, enable_extended_atomic, false)
}

fn ofn_to_clauses_representation_with(
    text: &str,
    requested: crate::routing::Route,
    symbolic: bool,
    enable_extended_atomic: bool,
    abort_on_uncarried_data_assertions: bool,
) -> Result<FrontendResult, parse::OutOfFragment> {
    if !TRUSTED_REWRITE.with(|flag| flag.get()) {
        conformance::check_source(text).map_err(parse::OutOfFragment)?;
    }
    // Validation applies to the original bytes. Only exact resolved OWL
    // constants are rewritten; ordinary source spelling/identity is retained.
    let builtin_source = builtin_aliases::canonicalize(text).map_err(parse::OutOfFragment)?;
    let text = builtin_source.as_ref();
    // Expand `DatatypeDefinition(D R)` in every data-range position before
    // downstream source rewrites, observers, and parsing see the ontology.
    let dtdef_source = datatype_defs::encode(text).map_err(parse::OutOfFragment)?;
    let text = dtdef_source.as_ref();
    // Universal-role restrictions become an exact nominal-hub encoding, a
    // conservative extension with the same taxonomy (see `universal_role`).
    // The calculi have no universal-role object, so `∃U.C` / `∀U.C` were
    // ordinary role restrictions: incomplete, and expensive. Rewriting the
    // source before the streaming parse lets the profile, the router, every
    // clause consumer and the incremental sessions see one ontology.
    // `KM_NO_UNIVERSAL_ROLE_HUB` keeps the source for differential tests.
    // OWL 2 keys become the DL-safe rules they denote (see `has_key`), so the
    // rule certificates, the router and the rule consumers handle, refuse or
    // count a key exactly as that rule. Keys go first so that a key on
    // `owl:topObjectProperty` reaches the universal-role rewrite as rule atoms,
    // which it encodes exactly.
    let key_source = has_key::encode(text).map_err(parse::OutOfFragment)?;
    let text = key_source.as_ref();
    let universal_source = if std::env::var_os("KM_NO_UNIVERSAL_ROLE_HUB").is_none() {
        universal_role::encode_tracked(text).map_err(parse::OutOfFragment)?
    } else {
        universal_role::EncodedUniversalRole {
            text: std::borrow::Cow::Borrowed(text),
            hub_individual: None,
            hub_roles: Vec::new(),
        }
    };
    let text = universal_source.text.as_ref();
    let bottom_source = bottom_role::encode(text).map_err(parse::OutOfFragment)?;
    let text = bottom_source.as_ref();
    let mut t = StageTimer::new();
    let mut reg = IriRegistry::from_source(text);
    // Pass 1: stream the document into SROIQ axioms. No token vector and no
    // document AST is ever materialised (both used to be O(document) with a
    // heap string per token, and the AST was additionally deep-cloned for the
    // rbox/declared scans — together the 20 GB peak on 500 MB ontologies).
    let mut profile_builder = profile::SourceProfileBuilder::new();
    let mut rule_certificate_scan = rule_certificate::RuleCertificateScan::default();
    let mut top_role_scan = top_role::TopRoleScan::with_prefixes(reg.prefixes().clone());
    // Side-channel observers retain only borrowed tokens, compact derived data,
    // and the RBox axiom subtrees that must be replayed after normalization.
    // None touches `reg`, so first-use internal-name assignment remains exactly
    // the primary parser's sequence.
    let mut raw_rbox = rbox::RawRbox::default();
    let mut declared_raw: Vec<&str> = Vec::new();
    let mut data_ranges = data_range::DataRanges::default();
    let mut data_abox = data_abox::DataAbox::default();
    let mut unary_rule_scan = unary_rules::Scan::default();
    let mut integer_rule_scan = data_rules::IntegerRuleScan::default();
    let mut finite_rule_scan = (std::env::var_os("KM_NO_FINITE_DATA_RULE_NORMALIZE").is_none()
        && text.contains("DLSafeRule")).then(|| finite_data_rules::Scan::new(text));
    // Scan only rule-bearing sources. The extension certificate preserves
    // taxonomy and consistency; source rule counts remain in the profile.
    let mut isolated_rule_scan = (std::env::var_os("KM_NO_ISOLATED_RULE_NORMALIZE").is_none()
        && text.contains("DLSafeRule"))
        .then(|| isolated_rules::Scan::new(text));
    let integer_rules_enabled = std::env::var_os("KM_NO_UNARY_DATA_RULE_NORMALIZE").is_none()
        && text.contains("DLSafeRule");
    let constant_rules_enabled = std::env::var_os("KM_CONSTANT_DATA_RULE_NORMALIZE").is_some();
    let speculative_abox_omission = requested == crate::routing::Route::Auto
        && std::env::var_os("KM_NO_FAST_SEPARABLE_ABOX_PARSE").is_none()
        && text.len() >= (8 << 20)
        && (likely_separable_positive_abox(text) || likely_atomic_class_only_abox(text));
    let has_dl_safe_rule = text.contains("DLSafeRule");
    let mut ontology = parse::parse_axioms_observed_filtered(&mut reg, text, |node| {
        profile_builder.observe(node);
        if has_dl_safe_rule {
            rule_certificate_scan.observe(node);
        }
        unary_rule_scan.observe(node);
        if integer_rules_enabled || constant_rules_enabled || finite_rule_scan.is_some() { integer_rule_scan.observe(node); }
        if let Some(scan) = &mut finite_rule_scan { scan.observe(node); }
        if let Some(scan) = &mut isolated_rule_scan { scan.observe(node); }
        top_role_scan.observe(node);
        raw_rbox.observe(node);
        data_ranges.observe(node);
        data_abox.observe(node);
        if let Some(name) = parse::declared_class_node(node) {
            declared_raw.push(name);
        }
        !speculative_abox_omission || !parse::is_abox_axiom_node(node)
    })?;
    // `R ⊑ owl:topObjectProperty` is a tautology. When it is the ontology's only
    // mention of the builtin, removing it keeps every entailment and every CB
    // derivation (nothing ever reads the write-only role) while letting the
    // procedures that fail closed on a universal role — the konclude_ht bridge
    // among them — see the terminology they can actually classify.
    // `KM_NO_TOP_ROLE_ELISION` restores the pre-elision clause and RBox output
    // for differential testing; it is not a routing switch.
    let elide_top_role =
        top_role_scan.eliminable() && std::env::var_os("KM_NO_TOP_ROLE_ELISION").is_none();
    if elide_top_role {
        let removed = top_role::elide_vacuous_inclusions(&mut ontology, &reg);
        if std::env::var_os("KM_DEBUG_TOP_ROLE").is_some() {
            eprintln!("KM_DEBUG_TOP_ROLE elided {removed} vacuous top-role inclusion(s)");
        }
        // The retained ontology has no universal role at all. Let the source
        // profile describe that ontology, so the disjoint-union and positive
        // separation certificates and the universal-role fences of the
        // automatic router are evaluated for the terminology KM classifies
        // rather than for a tautology it has already removed.
        profile_builder.elide_vacuous_universal_role();
    }
    let mut ontology = ontology;
    // Source features are now complete and their borrowed distinct-entity sets
    // can be freed before clausification. The learned router also makes its
    // pre-normalisation choice at this exact boundary.
    let mut active_synthetic = synthetic::current();
    if let Some(hub) = &universal_source.hub_individual {
        active_synthetic.individuals.insert(hub.clone());
    }
    for role in &universal_source.hub_roles {
        active_synthetic.roles.insert(role.clone());
    }
    let active_skolems = &active_synthetic.skolem_individuals;
    let synthetic_ind_full = &active_synthetic.individuals;
    let synthetic_role_full = &active_synthetic.roles;
    let resolve_raw = |raw: &str| -> String { reg.resolve(raw).into_owned() };
    let export_active = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
    let export_all_individuals = if export_active {
        profile_builder
            .all_individual_names()
            .into_iter()
            .filter(|raw| synthetic_ind_full.is_empty() || !synthetic_ind_full.contains(&resolve_raw(raw)))
            .collect()
    } else {
        Vec::new()
    };
    let export_object_properties = if export_active {
        profile_builder
            .object_property_names()
            .into_iter()
            .filter(|raw| synthetic_role_full.is_empty() || !synthetic_role_full.contains(&resolve_raw(raw)))
            .collect()
    } else {
        Vec::new()
    };
    let rule_individual_names =
        profile_builder.rule_individual_names_excluding(synthetic_ind_full, &resolve_raw);
    let data_property_raw = profile_builder.data_property_names();
    let class_raw = profile_builder.class_names();
    let (mut profile, source_class_raw) =
        profile_builder.finish_with_separable_class_names(text.len() as u64);
    // A contradiction entailed by ordinary source axioms remains a
    // contradiction under every additional rule. This precheck uses no RBox
    // augmentation, rule evaluation, or concrete literal interpretation.
    // Keep unsupported-rule counts intact: this is inconsistency evidence,
    // never evidence that a missing rule implementation is complete.
    let rule_independent_abox_inconsistent = profile.source.rule_axioms > 0
        && (abox_consistency::collect(&ontology)
            .is_some_and(|data| data.is_inconsistent(&[]))
            || data_abox.is_inconsistent_with_prefixes(reg.prefixes()));
    if profile.source.imports == 0 {
        profile.vacuous_named_domain_rules = data_rules::empty_named_domain_rules(
            &ontology, &rule_individual_names, profile.source.rule_axioms
                .saturating_sub(rule_certificate_scan.query_only_rules()),
        );
        if profile.vacuous_named_domain_rules > 0 {
            ontology.retain_axioms(|axiom| !matches!(axiom,
                syntax::Axiom::Rule(..) | syntax::Axiom::DataRule(..)));
        }
    }
    if profile.source.imports == 0 && isolated_rule_scan.as_ref().is_some_and(|scan|
        scan.candidate(&ontology, profile.source.rule_axioms, rule_certificate_scan.query_only_rules()))
    {
        profile.isolated_named_domain_rules = profile.source.rule_axioms
            .saturating_sub(rule_certificate_scan.query_only_rules());
        ontology.retain_axioms(|axiom| !matches!(axiom,
            syntax::Axiom::Rule(..) | syntax::Axiom::DataRule(..)));
    }
    profile.normalized_unary_rules = unary_rule_scan.lower(
        &mut ontology, &mut reg, &rule_individual_names, profile.source.rule_axioms,
    );
    if profile.normalized_unary_rules == 0 && profile.source.imports == 0
        && integer_rules_enabled
    {
        profile.normalized_unary_rules = integer_rule_scan.lower(
            &mut ontology, &mut reg, &rule_individual_names, profile.source.rule_axioms,
            rule_certificate_scan.query_only_rules(),
        );
    }
    if profile.normalized_unary_rules > 0 {
        // Complete raw/parsed coverage has certified every source rule.
        // Recognized observer conjuncts no longer obstruct nominal routing.
        profile.source.unsupported_rule_axioms = 0;
    }
    if profile.source.imports == 0 {
        if let Some(scan) = &finite_rule_scan {
            let started = std::time::Instant::now();
            profile.normalized_constant_data_rules = integer_rule_scan.lower_finite_rules(
                &mut ontology, &mut reg, scan, profile.source.rule_axioms,
                rule_certificate_scan.query_only_rules(),
            );
            if std::env::var_os("KM_TIMING").is_some() && profile.normalized_constant_data_rules > 0 {
                eprintln!("KM_TIMING frontend finite-rule grounding {:.2}s", started.elapsed().as_secs_f64());
            }
            profile.normalized_finite_data_rules = profile.normalized_constant_data_rules;
            if profile.normalized_finite_data_rules > 0 {
                profile.finite_rule_class_projection = scan.class_projection();
                profile.finite_rule_object_abox = scan.object_abox_source();
                profile.finite_rule_object_properties = scan.object_property_source();
                profile.finite_rule_data_axioms = scan.data_source();
                profile.finite_rule_source_rules = scan.rule_source();
                profile.finite_rule_property_kinds = scan.property_kinds().map(|kinds|
                    profile::RulePropertyKinds {
                        object: kinds.object.iter().cloned().collect(),
                        data: kinds.data.iter().cloned().collect(),
                    });
            }
            if profile.normalized_constant_data_rules > 0 { profile.source.unsupported_rule_axioms = 0; }
        }
    }
    if profile.source.imports == 0 && constant_rules_enabled && profile.normalized_constant_data_rules == 0 {
        profile.normalized_constant_data_rules = integer_rule_scan.lower_constant_rules(
            &mut ontology, &mut reg, profile.source.rule_axioms,
            rule_certificate_scan.query_only_rules(),
        );
        if profile.normalized_constant_data_rules > 0 {
            profile.source.unsupported_rule_axioms = 0;
        }
    }
    if profile.normalized_constant_data_rules > 0 || std::env::var_os("KM_RULE_ASSERTION_CLOSURE").is_some() {
        let started = std::time::Instant::now();
        rule_assertions::materialize(&mut ontology);
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!("KM_TIMING frontend rule-assertion closure {:.2}s (memo hits {})",
                started.elapsed().as_secs_f64(), pass_cache::stats().closure_hits);
        }
    }
    let inert_role_probes = if requested == crate::routing::Route::Auto
        && std::env::var_os("KM_NO_SEPARABLE_ABOX_ELISION").is_none()
        && std::env::var_os("KM_NO_INERT_ROLE_ABOX_PROBES").is_none()
        && universal_source.hub_individual.is_none()
        && !crate::tableau::ht_lean_certification_requested()
        && !cbalg_source::enabled()
        && !el_front::enabled()
        && std::env::var_os("KM_CB_LEAN_REQUIRED").is_none()
        && std::env::var_os("KM_CB_CERT_BUNDLE").is_none()
        && !crate::lean_checkers::active()
    {
        inert_role_abox_probes(&ontology, &profile, &reg, elide_top_role).unwrap_or_default()
    } else {
        Vec::new()
    };
    profile.inert_role_abox_probe_candidate = !inert_role_probes.is_empty();
    let inert_role_asserted: BTreeSet<String> = inert_role_probes
        .iter()
        .map(|(_, probe, _)| probe.clone())
        .collect();
    for (_, probe, classes) in &inert_role_probes {
        for class in classes {
            ontology.add(syntax::Axiom::SubClassOf(
                syntax::Concept::Name(probe.clone()),
                syntax::Concept::Name(class.clone()),
            ));
        }
    }
    if !symbolic {
        ontology.simplify_global_cardinality_bounds(true);
    }
    // Object guard for the native bridge (`object_guard`): an exact rewrite
    // that makes every class axiom hold at a blank data node. Built only on
    // the orchestrator's guarded bridge attempt; every other pass records
    // whether it would apply.
    let mut guard_moved_assertions = 0u64;
    {
        let guard_data_roles: BTreeSet<String> = data_property_raw
            .iter()
            .filter_map(|raw| reg.assigned(raw).map(str::to_string))
            .collect();
        if object_guard::requested() {
            // Every class of the signature needs `A ⊑ G`, also one that is
            // only declared or only named in an RBox domain or range record
            // (seed 2003: `⊤ ⊑ A` guarded, `B` only declared, `B ⊑ A` lost).
            let declared_classes: Vec<String> = declared_raw
                .iter()
                .chain(class_raw.iter())
                .filter_map(|raw| {
                    if object_guard::builtin_vocabulary(&reg.resolve(raw)) {
                        return None;
                    }
                    let name = reg.short(raw);
                    (name != "owl:Thing" && name != "owl:Nothing").then_some(name)
                })
                .collect();
            let guarded = object_guard::encode(&mut ontology, &guard_data_roles, &declared_classes, |name| {
                reg.is_named_iri(name) && !name.starts_with("__")
            });
            profile.object_guard_candidate = guarded.rewritten > 0;
            guard_moved_assertions = guarded.moved_assertions;
            if std::env::var_os("KM_TIMING").is_some() {
                eprintln!(
                    "KM_TIMING frontend object guard: {} rewritten axiom(s), {} class assertion(s) moved to the TBox",
                    guarded.rewritten, guarded.moved_assertions
                );
            }
        } else {
            profile.object_guard_candidate =
                object_guard::applies(&ontology, &guard_data_roles);
        }
    }
    // An atomic ABox with at most one distinct class per individual has a
    // compact certificate: it is consistent iff every asserted class is
    // satisfiable in the TBox. The
    // source profile admits either the existing positive EL fragment or the
    // screened nominal-free object fragment closed under disjoint unions;
    // this independent observer still proves complete atomic coverage.
    let atomic_extended_active = enable_extended_atomic
        && requested == crate::routing::Route::Auto;
    let atomic_source_admissible = if atomic_extended_active {
        profile::atomic_class_abox_source_admissible(&profile)
    } else {
        profile.positive_el_abox_materializable
    };
    let atomic_class_abox_raw = if atomic_source_admissible
        && profile.source.abox_axioms == profile.source.class_assertions
    {
        data_abox.atomic_class_assertion_classes(
            profile.source.class_assertions,
            atomic_extended_active,
        )
    } else {
        None
    };
    profile.atomic_class_abox_candidate = atomic_class_abox_raw.is_some();
    let atomic_class_asserted: BTreeSet<String> = atomic_class_abox_raw
        .unwrap_or_default()
        .into_iter()
        .map(|class| reg.short(class))
        .collect();
    if speculative_abox_omission
        && !profile.positive_abox_tbox_separable
        && !profile.atomic_class_abox_candidate
        && !profile.inert_role_abox_probe_candidate
    {
        // The source observer could not prove that dropping the ABox preserves
        // consistency and every named TBox consequence. The first pass already
        // materialised the complete TBox/RBox/rule partition, so append only
        // the omitted ABox instead of reconstructing that retained partition.
        // Parsing uses the same registry and Ontology::add de-duplication as a
        // complete recovery pass, preserving names and normalized output.
        parse::parse_axioms_filtered_into(&mut reg, text, &mut ontology, |node| {
            parse::is_abox_axiom_node(node)
        })?;
    }
    // OWL 2 datatype definitions `DatatypeDefinition(D R)` fix the value space
    // of the user datatype D to that of R (acyclic, D not a builtin). Most
    // inputs are already expanded at the source level by `datatype_defs::encode`;
    // keep the AST pass fail-closed for any caller that builds an `Ontology`
    // directly.
    ontology
        .inline_datatype_definitions()
        .map_err(parse::OutOfFragment)?;
    // A certified rule/ABox clash makes the full ontology inconsistent before
    // worker selection. In that case unsupported source rules cannot restore
    // consistency, so it is safe to admit every independently certified
    // redundant rule and return the clash. Otherwise redundancy remains an
    // explicit opt-in until its downstream route meets the production budget.
    let rule_abox_inconsistent = profile.normalized_unary_rules == 0
        && rule_certificate_scan.certified_inconsistent();
    let available_rule_certificates = rule_certificate_scan.certified_unsupported_rules();
    let certified_unsupported_rules = rule_certificate_scan.query_only_rules() + (
        if rule_abox_inconsistent || std::env::var_os("KM_RULE_REDUNDANCY_CERT").is_some() {
            available_rule_certificates
        } else {
            0
        }).max(profile.vacuous_named_domain_rules).max(profile.isolated_named_domain_rules);
    if std::env::var_os("KM_DEBUG_RULES").is_some() {
        eprintln!(
            "KM_DEBUG_RULES: {available_rule_certificates} redundancy certificate(s) available, {certified_unsupported_rules} enabled"
        );
    }
    profile.source.unsupported_rule_axioms = profile
        .source
        .unsupported_rule_axioms
        .saturating_sub(certified_unsupported_rules);
    // The witness certificate is consumed as "the ABox HAS BEEN replaced by
    // its fillers": the router then selects the clause portfolio, whose CB arm
    // never reads an assertion, and the orchestrator decides consistency from
    // the recorded fillers alone. It may therefore be issued only where the
    // replacement below (`omit_separable_abox`) is certain to run: on the
    // automatic route or a requested ELC leaf, and not when the caller keeps
    // the ABox (`KM_NO_SEPARABLE_ABOX_ELISION`: retained sessions, model
    // export, realization). Otherwise the retained ABox reached the portfolio
    // with an empty filler record, and `a : ∃r.E` over an empty `E` beside an
    // inverse-role axiom was answered "consistent" (cert5 seed 142500137).
    // Without the certificate the input is routed like any other ABox.
    let existential_witness_projection_runs = (requested == crate::routing::Route::Auto
        || requested == crate::routing::Route::Elc)
        && std::env::var_os("KM_NO_SEPARABLE_ABOX_ELISION").is_none();
    let existential_witness_fillers = if existential_witness_projection_runs {
        existential_witness_abox_projection(&ontology, &profile, |role| {
            raw_rbox.source_nodes().any(|node| match node {
                sexpr::Node::List("ObjectPropertyDomain" | "ObjectPropertyRange", args) => {
                    // Annotations come first; the property is the last but one.
                    args.len() >= 2
                        && args[args.len() - 2]
                            .as_atom()
                            .is_some_and(|name| reg.assigned(name) == Some(role))
                }
                _ => false,
            })
        })
        .unwrap_or_default()
    } else {
        BTreeSet::new()
    };
    profile.existential_witness_abox_candidate = !existential_witness_fillers.is_empty();
    let automatic = requested == crate::routing::Route::Auto;
    let mut route = if automatic {
        crate::routing::select(&profile)
    } else {
        requested
    };
    // Named bundles control clausification as well as the later worker. This
    // call occurs before normalisation and before any reasoner thread starts.
    route.apply_environment();
    if profile.normalized_unary_rules > 0 || profile.normalized_constant_data_rules > 0 {
        std::env::set_var("KM_NOMINALS", "1");
    }
    // DL-safe rules beside a nominal or the universal role: the rule worker
    // classifies its input (orchestrate `rules_reach_class_queries`), which
    // is exact only on the sorted stream of nominal clausification (a
    // one-sorted stream lets `⊤ ⊑ {a}` capture data successors, m2197).
    // Automatic routing only; a forced route keeps its own clausification.
    if automatic
        && route == crate::routing::Route::HtRules
        && profile.source.rule_axioms > 0
        && (profile.source.object_nominal_concepts > 0 || profile.expressivity.universal_role)
    {
        std::env::set_var("KM_NOMINALS", "1");
    }
    // The source-profile gate proves that this is the narrow, datatype-free,
    // inverse-free native SHOQ fragment whose first-class cardinality payload
    // is complete. Avoid materialising the quadratic clausal pigeonhole only
    // for that automatically selected leaf. Explicit/manual routes retain the
    // ordinary complete clause representation and therefore fail closed.
    let native_cardinality_only = automatic
        && route == crate::routing::Route::HtShoq
        && crate::routing::high_unqualified_cardinality_shoq_candidate(&profile);
    if native_cardinality_only {
        std::env::set_var("KM_NATIVE_CARDINALITY_ONLY", "1");
    }
    // The source-profile certificate proves that this positive ABox is
    // consistent and cannot alter any public TBox subsumption. Remove the
    // certified-irrelevant ABox before normalization so its AST storage no
    // longer overlaps the often much larger TBox clause set. The theorem is
    // route-independent: automatic classification and an explicitly requested
    // ELC leaf may both use it. The profile and IRI registry were completed
    // before this point and remain authoritative.
    let disjoint_union_consistent = automatic
        && profile.disjoint_union_abox_candidate
        && std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_some();
    // The bounded consistency probe needs the complete typed ABox, but not the
    // duplicate nominal clauses used by the CB fallback. Build the TBox-only
    // clause view on its first pass while retaining `nominal_abox`. If the
    // exact probe declines, the orchestrator recursively rebuilds the ordinary
    // v1 view with `KM_DISJOINT_UNION_ABOX_DECLINED` set.
    let disjoint_union_precheck = automatic
        && profile.disjoint_union_abox_candidate
        && profile.source.abox_axioms >= 8
        && std::env::var_os("KM_ABOX_DISJOINT_UNION_CHECK").is_some()
        && std::env::var_os("KM_DISJOINT_UNION_ABOX_CONSISTENT").is_none()
        && std::env::var_os("KM_DISJOINT_UNION_ABOX_DECLINED").is_none();
    let omit_separable_abox = (automatic || route == crate::routing::Route::Elc)
        && profile.source.abox_axioms > 0
        && std::env::var_os("KM_NO_SEPARABLE_ABOX_ELISION").is_none()
        && (profile.positive_abox_tbox_separable
            || profile.atomic_class_abox_candidate
            || profile.inert_role_abox_probe_candidate
            || profile.existential_witness_abox_candidate
            || (!export_active && disjoint_union_consistent));
    let mut raw_atomic_ind_classes: Vec<(&str, &str)> = Vec::new();
    let mut raw_sames: Vec<(&str, &str)> = Vec::new();
    let mut raw_top_identity_separable = false;
    let mut raw_existential_assertions: Vec<(String, String, String)> = Vec::new();
    let mut raw_inert_probes: Vec<(String, String)> = Vec::new();
    let mut raw_inert_role_assertions: Vec<(String, String, String)> = Vec::new();
    let mut raw_inert_extra_individuals: Vec<String> = Vec::new();
    if omit_separable_abox && export_active {
        if profile.atomic_class_abox_candidate {
            for &(class_raw_tok, ind_raw_tok) in &data_abox.cassert {
                raw_atomic_ind_classes.push((ind_raw_tok, class_raw_tok));
            }
        } else if profile.positive_abox_tbox_separable {
            raw_sames = data_abox.sames.clone();
            raw_top_identity_separable = profile.source.role_assertions == 0
                && data_abox.cassert.len() as u64 == profile.source.class_assertions
                && data_abox.cassert.iter().all(|&(c, _)| {
                    iri::is_top_class_iri(&reg.resolve(c))
                });
        } else if profile.existential_witness_abox_candidate {
            for axiom in ontology.abox() {
                if let syntax::Axiom::ConceptAssertion(
                    syntax::Concept::Exists(syntax::Role::Name(role), filler),
                    ind,
                ) = axiom
                {
                    if let syntax::Concept::Name(filler_name) = filler.as_ref() {
                        raw_existential_assertions.push((
                            ind.clone(),
                            role.clone(),
                            filler_name.clone(),
                        ));
                    }
                }
            }
        } else if profile.inert_role_abox_probe_candidate {
            let mut probed_inds: BTreeSet<String> = BTreeSet::new();
            for (ind, probe, _) in &inert_role_probes {
                raw_inert_probes.push((ind.clone(), probe.clone()));
                probed_inds.insert(ind.clone());
            }
            let mut all_inert_inds: BTreeSet<String> = probed_inds.clone();
            for axiom in ontology.abox() {
                match axiom {
                    syntax::Axiom::ConceptAssertion(syntax::Concept::Name(_), ind) => {
                        all_inert_inds.insert(ind.clone());
                    }
                    syntax::Axiom::RoleAssertion(role, s, t) => {
                        raw_inert_role_assertions.push((role.clone(), s.clone(), t.clone()));
                        all_inert_inds.insert(s.clone());
                        all_inert_inds.insert(t.clone());
                    }
                    syntax::Axiom::DifferentIndividuals(left, right) => {
                        all_inert_inds.insert(left.clone());
                        all_inert_inds.insert(right.clone());
                    }
                    _ => {}
                }
            }
            for ind in all_inert_inds {
                if !probed_inds.contains(&ind) {
                    raw_inert_extra_individuals.push(ind);
                }
            }
        }
    }
    if omit_separable_abox {
        ontology.retain_axioms(|axiom| !axiom.is_abox());
        data_abox = data_abox::DataAbox::default();
        // The retained payload no longer contains a typed ABox for the
        // positive-EL materialization consumer. Consistency is supplied either
        // by `positive_abox_tbox_separable` or by the exact full-ontology
        // verdict carried in `KM_DISJOINT_UNION_ABOX_CONSISTENT`; an atomic
        // projection instead retains its asserted class set for the complete
        // taxonomy consistency check. Source counts and signature remain
        // authoritative.
        profile.positive_el_abox_materializable = false;
    }
    if abort_on_uncarried_data_assertions
        && !symbolic
        && !omit_separable_abox
    {
        let uncarried = if ontology.data_assertions_as_class() == 0
            && !data_abox.positive_assertions_redundant()
            && data_abox.functional_string_projection().is_none()
        {
            let source_count =
                |kind: &str| profile.source.axiom_types.get(kind).copied().unwrap_or(0);
            source_count("DataPropertyAssertion") + source_count("NegativeDataPropertyAssertion")
        } else {
            0
        };
        let bounded_bridge_short_circuit = automatic
            && !profile.atomic_class_abox_candidate
            && profile.normalized_finite_data_rules == 0
            && profile.finite_rule_class_projection.is_none()
            && std::env::var("KM_REFERENCE_FORCE").as_deref() != Ok("1")
            && std::env::var_os("KM_ABOX_QUOTIENT_ACTIVE").is_none()
            && std::env::var_os("KM_GROUND_RULE_COMPILED").is_none()
            && std::env::var_os("KM_PUBLIC_SUBJECT_IRIS_FILE").is_none()
            && std::env::var_os("KM_NO_BOUNDED_BRIDGE_SHORT_CIRCUIT").is_none()
            && crate::routing::bounded_bridge_first_candidate(route, &profile);
        if uncarried > 0 || bounded_bridge_short_circuit {
            if !rule_independent_abox_inconsistent && std::env::var_os("KM_NO_HT_RULES").is_none() {
                let _ = collect_rules(
                    &ontology,
                    if profile.normalized_finite_data_rules > 0 {
                        ontology.rules().count() as u64
                    } else {
                        profile.source.rule_axioms
                    },
                    if profile.normalized_finite_data_rules > 0 {
                        0
                    } else if profile.normalized_unary_rules > 0 {
                        profile.normalized_unary_rules
                    } else {
                        certified_unsupported_rules
                    },
                )?;
            }
            return Ok(FrontendResult {
                clauses: Vec::new(),
                rbox: Vec::new(),
                iri_map: BTreeMap::new(),
                named: Vec::new(),
                declared: Vec::new(),
                el_rbox_safe: false,
                abox_inconsistent: false,
                asserted_classes: Vec::new(),
                nominal_abox: crate::json_io::NominalAboxMeta::default(),
                cardinalities: Vec::new(),
                definers: Vec::new(),
                source_axioms: Vec::new(),
                source_axioms_complete: false,
                ieee_thresholds_intervals: 0,
                cbalg_source: None,
                rules: Vec::new(),
                profile,
                route: route.as_str().to_string(),
                uncarried_data_assertions: uncarried,
                dropped_source_axioms: BTreeMap::new(),
                route_approximations: BTreeMap::new(),
                data_roles: Vec::new(),
                one_sorted_data_successors: false,
                separable_abox_export: None,
                synthetic: active_synthetic,
                synthetic_classes: Vec::new(),
                ground_private_classes: Vec::new(),
                synthetic_individuals: Vec::new(),
                synthetic_roles: Vec::new(),
            });
        }
    }
    // ELC computes bottom propagation as part of its own complete fixpoint.
    // Building the general SROIQ bottom certificate is therefore redundant on
    // an ELC-only route and can be quadratic on giant flat taxonomies with
    // many paths to owl:Nothing. Other routes retain the prepass unchanged.
    let mut bottom_prepass = if (!omit_separable_abox || profile.existential_witness_abox_candidate)
        && route_needs_bottom_prepass(route)
        && std::env::var_os("KM_NO_BOTTOM_PREPASS").is_none()
    {
        Some(bottom_prepass::BottomPrepass::from_ontology(&ontology))
    } else {
        None
    };
    // Bottom-role constraints are a subset of the retained RBox source nodes.
    // Derive them only for routes that use the prepass, matching the prior
    // conditional observer without reparsing the document.
    let mut bottom_role_constraints = bottom_prepass::RawRoleConstraints::default();
    if bottom_prepass.is_some() {
        for node in raw_rbox.source_nodes() {
            bottom_role_constraints.observe(node);
        }
    }
    t.lap("parse+axioms");
    cbalg_source::abox_as_nominals(&mut ontology);
    let cbalg_source = cbalg_source::enabled().then(|| {
        let count = |kind: &str| profile.source.axiom_types.get(kind).copied().unwrap_or(0);
        cbalg_source::export(
            &ontology,
            count("DataPropertyAssertion") + count("NegativeDataPropertyAssertion"),
        )
    });
    let pure_cb_route = matches!(
        route,
        crate::routing::Route::CbPlain16
            | crate::routing::Route::CbPlain8
            | crate::routing::Route::CbPlain1
            | crate::routing::Route::CbAbsorb16
            | crate::routing::Route::CbAbsorb8
            | crate::routing::Route::CbAbsorb1
            | crate::routing::Route::CbTrigger16
            | crate::routing::Route::CbTrigger8
            | crate::routing::Route::CbTrigger1
            | crate::routing::Route::CbAbsorbPortfolio16
            | crate::routing::Route::CbPortfolio16
            | crate::routing::Route::Nominals
            | crate::routing::Route::SeqOn
            | crate::routing::Route::SeqOff
    );
    let ieee_thresholds_intervals =
        if pure_cb_route && std::env::var_os("KM_FORCE_IEEE_THRESHOLDS").is_none() {
            datatypes::ieee_thresholds::rewrite_ontology_with_min_intervals(
                &mut ontology,
                datatypes::ieee_thresholds::CB_BASE_MAX_INTERVALS + 1,
            )
        } else {
            datatypes::ieee_thresholds::rewrite_ontology(&mut ontology)
        };
    let (tbox, abox, mut hooks) = if symbolic {
        normalise::normalise_symbolic_cardinality(&ontology)
            .map_err(parse::OutOfFragment)?
    } else {
        normalise::try_normalise_with_native_cardinality_for(
            &ontology,
            native_cardinality_only,
            enable_extended_atomic,
        )
        .map_err(parse::OutOfFragment)?
    };
    let mut nominal_abox = if omit_separable_abox {
        crate::json_io::NominalAboxMeta::default()
    } else {
        // A class assertion the object guard moved to the TBox is carried as
        // its nominal inclusion `{a} ⊑ C`, no longer as an ABox axiom.
        let mut source = profile.source.clone();
        source.class_assertions -= guard_moved_assertions.min(source.class_assertions);
        collect_nominal_abox(&ontology, &abox, &hooks, &source, &reg)
    };
    // Project the named-class ABox-consistency data before the AST is dropped
    // (cheap: `None` unless the ontology has named-class disjointness). The
    // clash check is finished after the RBox domain/range records are built.
    let (abox_data, nominal_enumeration_inconsistent, asserted_direct, asserted_roles) =
        if omit_separable_abox {
            (
                None,
                false,
                if profile.atomic_class_abox_candidate {
                    atomic_class_asserted.clone()
                } else if profile.inert_role_abox_probe_candidate {
                    inert_role_asserted.clone()
                } else {
                    existential_witness_fillers.clone()
                },
                HashSet::new(),
            )
        } else {
            let (asserted_direct, asserted_roles) = abox_consistency::asserted_profile(&ontology);
            (
                abox_consistency::collect(&ontology),
                abox_consistency::nominal_enumeration_inconsistent(&ontology),
                asserted_direct,
                asserted_roles,
            )
        };
    if std::env::var_os("KM_DEBUG_RULES").is_some() {
        eprintln!(
            "KM_DEBUG_RULES: parsed {} DL-safe SWRL rule(s)",
            ontology.rules().count()
        );
    }
    // SWRL DL-safe rule support (Stage 2): carry the parsed DL-safe rules to
    // cb_to_ht and (when any rule is present) keep the ground ABox in the clause
    // set so cb_to_ht can seed it as named-individual nominal nodes. Default ON,
    // opt out with KM_NO_HT_RULES. `collect_rules` returns EMPTY on a rule-free
    // ontology, so `ht_rules` stays false there and the output is byte-identical
    // to before. An active rule route rejects any rule shape it cannot encode;
    // silently dropping one would make a supposedly complete policy leaf
    // incomplete.
    let rules: Vec<crate::json_io::JRule> = if !rule_independent_abox_inconsistent
        && std::env::var_os("KM_NO_HT_RULES").is_none() {
        collect_rules(
            &ontology,
            if profile.normalized_finite_data_rules > 0 {
                // Raw/parsed coverage was checked atomically before expansion.
                // Source counts remain in the profile; validate every emitted rule.
                ontology.rules().count() as u64
            } else { profile.source.rule_axioms },
            if profile.normalized_finite_data_rules > 0 { 0 }
            else if profile.normalized_unary_rules > 0 {
                profile.normalized_unary_rules
            } else {
                certified_unsupported_rules
            },
        )?
    } else {
        Vec::new()
    };
    // Even an empty finite grounding still needs the original named ABox
    // and role axioms for independent source-model verification.
    let ht_rules = !rules.is_empty() || profile.normalized_finite_data_rules > 0;
    let converted_data_assertions = ontology.data_assertions_as_class();
    // Source axioms no consumer of this clause stream represents, by head
    // (`Ontology::dropped_source_axioms`). DL-safe rules that the selected
    // mechanism does not read (`KM_NO_HT_RULES`) and that no exact lowering
    // replaced are counted too.
    let mut dropped_source_axioms = ontology.dropped_source_axioms().clone();
    if rules.is_empty() && !rule_independent_abox_inconsistent {
        let unread = (ontology.rules().count() + ontology.datatype_rules().count()) as u64;
        if unread > 0 && profile.normalized_finite_data_rules == 0 {
            *dropped_source_axioms.entry("DLSafeRule".to_string()).or_default() += unread;
        }
    }
    // Value singleton clauses are needed only when some construct can force
    // two data successors of one element apart (or a key or rule compares
    // values across elements); see `datatypes::datatype_relation_clauses_with`.
    // The elision theorem (docs/DATATYPES.md, "Value singletons";
    // DataValueSingletonElision.lean) does not depend on data assertions, so
    // it applies to TBox values too. The CB clause reader drops a kept
    // singleton as unguarded (reasoner.rs `guarded_neighbours`), so eliding
    // here keeps TBox-only data inputs on the CB route.
    // Source rules over data values that were lowered to clauses or ground
    // object rules (`normalized_*_rules`) still compare values across
    // elements: `orchestrate::rules_consistency` checks them on a finite
    // model in which equal values are one node
    // (`tableau::finite_datatype_values`), which only the singleton clauses
    // guarantee. The remaining rules of such an ontology look like pure
    // object rules here, so they must not license the elision (2.1.1 kept
    // the singletons for every source with rules).
    let lowered_data_rules = profile.normalized_unary_rules > 0
        || profile.normalized_constant_data_rules > 0
        || profile.normalized_finite_data_rules > 0;
    let elide_value_singletons = !profile.source.axiom_types.contains_key("HasKey")
        && !lowered_data_rules
        && ontology.datatype_rules().next().is_none()
        && !ontology.dropped_source_axioms().contains_key("DLSafeRule")
        && !literal_profiles::distinct_data_successors_forced(
            &ontology.axioms_iter().collect::<Vec<_>>(),
        );
    // When the singleton is needed (some construct forces two data
    // successors apart) but no key and no remaining DL-safe rule compares
    // values across elements, a fully decided value also gets its guarded
    // local singletons (`datatypes::SingletonMode::Local`), which the CB
    // reader uses in place of the unguarded singleton clause
    // (docs/CB-ALGORITHM-PROOF.md section 4.51, `DataSingLocal.lean`).
    // A DL-safe rule stays out of the CB clause stream (it goes to the rule
    // worker, which reads the singleton clause), so it does not block this.
    let local_value_singletons = !profile.source.axiom_types.contains_key("HasKey");
    let data_count_bound = literal_profiles::data_count_bound(&ontology.axioms_iter().collect::<Vec<_>>());
    let projected_data_assertions = ontology.take_projected_data_assertions();
    let mut el_front_source = el_front::enabled()
        .then(|| el_front::source(&ontology, &hooks.el_front_definers));
    drop(ontology); // the syntax AST is dead once clausified
    t.lap("normalise");
    // Under KM_NOMINALS the ground ABox + nominal defining clauses enter the
    // clause set (docs/NOMINALS-CB.md Phase 0); those are not EL, so fence the
    // ontology off the elc path up front.
    let nominals_mode = std::env::var_os("KM_NOMINALS").is_some() && !disjoint_union_precheck;
    let has_individuals = !abox.is_empty() || !hooks.nominal_to_individual.is_empty();
    let augment_abox: &[DLClause] = if disjoint_union_precheck { &[] } else { &abox };
    // The rule-consistency worker consumes this clause stream without the
    // RBox side channel. Preserve original role axioms even if automatic
    // routing has disabled nominal clausification for the CB class queries.
    let (mut tbox, chain_info) = preprocess::augment_with_chains_retaining_role_axioms(
        tbox, augment_abox, &hooks, ht_rules,
    );
    // Inverse-role bridge clauses (swapped-orientation role heads) are not EL;
    // elc's screen rejects them, but route past it up front. The rbox-record
    // check below misses bare `ObjectInverseOf` in concepts (no rbox record),
    // so this flag is the authoritative one.
    let role_inverses = std::mem::take(&mut hooks.role_inverses);
    let symmetric_roles = std::mem::take(&mut hooks.symmetric_roles);
    let cardinalities = std::mem::take(&mut hooks.cardinalities);
    let definers = std::mem::take(&mut hooks.definers);
    let source_axioms = std::mem::take(&mut hooks.source_axioms);
    let source_axioms_complete = hooks.source_axioms_complete;
    // KM_HT_RULES: keep the ground ABox in the clause set so cb_to_ht can seed the
    // named individuals as nominal nodes (the rules + ABox consistency check runs
    // over that graph). Finite-grounded source rules also require this graph
    // when no executable ground rule remains; ordinary rule-free inputs do not.
    if ht_rules {
        tbox.extend(abox.iter().cloned());
    }
    // Outside nominal clausification the ground ABox enters the clause set
    // only through nominal proxies (`preprocess::nominal_clauses`): a concept
    // assertion on an individual with a proxy and a role assertion between
    // two such individuals. Every other assertion (on an individual without
    // a proxy, and every equality, inequality or negative role assertion) is
    // not represented, so it is counted. A certified ABox omission empties
    // `abox` before this point and counts nothing.
    // An ABox with the source-only certificate that it is consistent and
    // changes no TBox subsumption is entailment-neutral for classification.
    // The other ABox certificates need an orchestrator-side check that only
    // the automatic route schedules, and the automatic router sends every
    // uncertified ABox to a nominal or typed-ABox mechanism; so the count
    // applies to explicitly selected routes.
    let abox_certified = profile.positive_abox_tbox_separable;
    let mut abox_unrepresented: BTreeMap<String, u64> = BTreeMap::new();
    let nominal_proxies = hooks.nominal_to_individual.len() as u64;
    if !automatic && !nominals_mode && !ht_rules && !abox_certified && !abox.is_empty() {
        let proxied: HashSet<&str> =
            hooks.nominal_to_individual.values().map(String::as_str).collect();
        fn individual(t: &Term) -> Option<&str> {
            match t {
                Term::Ind(name) => Some(name.as_str()),
                _ => None,
            }
        }
        for c in &abox {
            let kind = match (c.body.as_slice(), c.head.as_slice()) {
                // `a : owl:Thing` constrains nothing.
                ([], [Atom::Concept(c, _)]) if matches!(c.as_str(), "owl:Thing" | "Thing") => None,
                ([], [Atom::Concept(_, t)]) => {
                    (!individual(t).is_some_and(|a| proxied.contains(a))).then_some("ClassAssertion")
                }
                ([], [Atom::Role(_, s, t)]) => (!(individual(s).is_some_and(|a| proxied.contains(a))
                    && individual(t).is_some_and(|a| proxied.contains(a))))
                    .then_some("ObjectPropertyAssertion"),
                ([], [Atom::Eq(..)]) => Some("SameIndividual"),
                ([Atom::Eq(..)], []) => Some("DifferentIndividuals"),
                ([Atom::Role(..)], []) => Some("NegativeObjectPropertyAssertion"),
                _ => Some("ABox assertion"),
            };
            if let Some(kind) = kind {
                *abox_unrepresented.entry(kind.to_string()).or_default() += 1;
            }
        }
    }
    drop(abox);
    drop(hooks);
    t.lap("augment");

    // Replay only retained RBox nodes after all primary axiom names have been
    // registered. This keeps every `reg.short` call in the same order as the
    // former full Pass 2, then declarations are resolved below as before.
    let mut rbox = raw_rbox.resolve(&mut reg);
    // The RBox is re-extracted from the source text, so it still carries the
    // rows of the inclusions elided above. They are what puts the builtin into
    // the TInput role table.
    if elide_top_role {
        top_role::elide_vacuous_rbox_rows(&mut rbox, &reg);
    }
    if let Some(source) = el_front_source.take() {
        el_front::finish(source, &rbox);
    }
    // asserted-ABox inconsistency: named-disjointness clash (abox_consistency)
    // or datatype range/functionality clash (data_abox); both sound prechecks.
    let abox_inconsistent = abox_data.map(|d| d.is_inconsistent(&rbox)).unwrap_or(false)
        || rule_independent_abox_inconsistent
        || nominal_enumeration_inconsistent
        || data_abox.is_inconsistent_with_prefixes(reg.prefixes())
        || rule_abox_inconsistent;
    // Functional string values can be projected only together with their
    // entailed owner inequalities. Keep those inequalities in both the typed
    // payload and the exact nominal clause view, so later object-side merges
    // cannot erase a datatype clash.
    let functional_data_projected = if !abox_inconsistent {
        data_abox.functional_string_projection().and_then(|pairs| {
            let mut normalized = Vec::new();
            for (left, right) in pairs {
                let lookup = |raw: &str| {
                    let full = reg.resolve(raw);
                    nominal_abox
                        .individuals
                        .iter()
                        .find(|entry| reg.full_iri(&entry.individual) == full.as_ref())
                        .map(|entry| entry.individual.clone())
                };
                normalized.push((lookup(left)?, lookup(right)?));
            }
            Some(normalized)
        })
    } else {
        None
    };
    if let Some(pairs) = &functional_data_projected {
        for (left, right) in pairs {
            if nominals_mode {
                tbox.push(clause(
                    [Atom::Eq(Term::Ind(left.clone()), Term::Ind(right.clone()))],
                    [],
                ));
            }
            nominal_abox.different.push((left.clone(), right.clone()));
        }
        nominal_abox.different.sort();
        nominal_abox.different.dedup();
    }
    if !abox_inconsistent
        && (data_abox.positive_assertions_redundant() || functional_data_projected.is_some())
    {
        let source_data_assertions = profile
            .source
            .axiom_types
            .get("DataPropertyAssertion")
            .copied()
            .unwrap_or(0);
        let diagnostic =
            format!("{source_data_assertions} data-property assertion axiom(s) are unsupported");
        nominal_abox
            .unsupported
            .retain(|reason| reason != &diagnostic);
        nominal_abox.complete = nominal_abox.unsupported.is_empty();
    }
    // Data-property assertions the clause set does not carry: the source
    // count of positive and negative assertions less the positive ones
    // converted to `DataHasValue` class assertions, unless the drop was
    // certified harmless just above (the diagnostic is then gone). The
    // orchestrator re-runs the frontend with the conversion when this is
    // positive and publishes any remainder as dropped axioms, so a clause
    // worker never publishes a complete-looking taxonomy over a silently
    // dropped assertion.
    // A complete typed nominal ABox is read directly by the native bridge
    // routes (they set `KM_TRIGGER_ABSORB`), so its assertions are carried
    // there; elsewhere the unrepresented ABox is counted.
    let mechanism = std::env::var("KM_MECHANISM").unwrap_or_default();
    let native_payload_present =
        nominal_abox.complete && std::env::var_os("KM_TRIGGER_ABSORB").is_some();
    // Only an HT mechanism reads that payload (the Konclude bridge of
    // `ht_bridge` and `ht_full`). A CB bundle that merely sets
    // `KM_TRIGGER_ABSORB` (`cb_trigger*`) never reads it, and the `portfolio`
    // bundles (`production_all*`) race a CB arm over this clause stream,
    // which lacks the ABox outside `KM_NOMINALS`, so a forced run can publish
    // the CB answer.
    let reads_native_payload = native_payload_present && mechanism == "ht";
    let mut route_approximations: BTreeMap<String, u64> = BTreeMap::new();
    if !native_payload_present {
        for (kind, n) in abox_unrepresented {
            *dropped_source_axioms.entry(kind).or_default() += n;
        }
    } else if !reads_native_payload {
        for (kind, n) in abox_unrepresented {
            *route_approximations.entry(kind).or_default() += n;
        }
    }
    // Outside nominal clausification a nominal is an ordinary proxy class
    // (`preprocess::nominal_clauses`): the clauses hold for `{a}` but omit the
    // singleton and existence clauses (`preprocess::nominal_defining_clauses`),
    // so the clause stream over-approximates the nominal, and every assertion
    // on a proxied individual with it. A CB or EL worker reasons over that
    // approximation directly. The clause-reading HT workers do not recover
    // it either: forced `ht_general` answered a contradictory ABox whose
    // DL-safe rule the frontend lowers over nominal proxies as consistent,
    // with nothing counted. Only the native bridge payload and `KM_NOMINALS`
    // carry the nominal exactly. The
    // automatic router never sends a nominal input to a mechanism that loses
    // it, so this is recorded for explicitly selected routes only.
    if !automatic && !nominals_mode && !reads_native_payload && nominal_proxies > 0 {
        *route_approximations.entry("Nominal".to_string()).or_default() += nominal_proxies;
    }
    let uncarried_data_assertions = if nominal_abox
        .unsupported
        .iter()
        .any(|reason| reason.ends_with(DATA_ASSERTIONS_UNSUPPORTED_SUFFIX))
    {
        let source_count = |kind: &str| profile.source.axiom_types.get(kind).copied().unwrap_or(0);
        (source_count("DataPropertyAssertion") + source_count("NegativeDataPropertyAssertion"))
            .saturating_sub(converted_data_assertions)
    } else {
        0
    };
    // Source routing initially keeps these ontologies on the exact nominal CB
    // calculus because data assertions are not known to be representable until
    // the parsed-AST certificate above has run. Once the complete typed payload
    // is proved, add the complete-answer-or-defer SHOIQ competitor while
    // retaining that same CB fallback.
    // Under the general policy this specialist is not scheduled: its only
    // protection against the inconsistent Wine-family edit was an exact
    // source-count fence, which is not admissible routing evidence.
    if automatic
        && crate::routing::routing_policy() == crate::routing::RoutingPolicy::V153
        && route == crate::routing::Route::Nominals
        && nominal_abox.complete
        && crate::routing::nominal_ni_abox_candidate(&profile)
        && !crate::routing::nominal_ni_tbox_near_family(&profile)
    {
        route = crate::routing::Route::NominalNiAbox;
        route.apply_environment();
        bottom_prepass = None;
    }
    // named classes with a provable asserted member: direct assertions plus
    // domain/range typing of asserted roles (`R(a,b)` + `Domain(R,C)` => `a:C`).
    let mut asserted_classes: BTreeSet<String> = asserted_direct;
    for r in &rbox {
        match r {
            rbox::RboxRecord::Domain(p, d) if asserted_roles.contains(p) => {
                asserted_classes.insert(d.clone());
            }
            rbox::RboxRecord::Range(p, c) if asserted_roles.contains(p) => {
                asserted_classes.insert(c.clone());
            }
            _ => {}
        }
    }
    let domain_range = preprocess::domain_range_clauses(&rbox);
    // Chain / transitivity recognition for pure-domain consumers of chain
    // targets (e.g. `R∘S⊑T, domain(T)=D`): these consumers only exist now, so
    // `augment`'s pass-1 chain/transitivity encodings missed them. Additive
    // and sound (fresh recognition clauses only); required for completeness
    // (ore_ont_11745's unsat detection). DEFAULT ON since the full-corpus
    // validation sweep (5976: 0 unsound, 0 incomplete vs gold modulo the
    // datatype gap); KM_NO_CHAIN_DOMAIN restores the prior output for A/B
    // debugging. Cost: chain-heavy ontologies (2313, 8737) can run past the
    // benchmark budget — honest resource limits, never silent approximation.
    // Run before extending so the recognitions see the same `domain_range` set.
    if std::env::var_os("KM_NO_CHAIN_DOMAIN").is_none() {
        tbox.extend(preprocess::domain_consumer_chain_clauses(
            &chain_info,
            &domain_range,
        ));
    }
    // Ranges and domains of roles whose language contains a chain word:
    // the one-level recognitions above cover only a pure domain of a direct
    // chain target over simple roles.
    let (range_chain_consumers, unencoded) = preprocess::chain_consumer_automaton_clauses(
        &domain_range,
        &chain_info,
        preprocess::ChainConsumerPass::DomainRange,
    );
    tbox.extend(range_chain_consumers);
    let unencoded = unencoded + chain_info.unencoded_chain_consumers;
    if unencoded > 0 {
        // Fail closed: a consumer of a chain-derived role outside the
        // encodable shape would otherwise be read without its chain edges.
        *dropped_source_axioms.entry("RoleChainConsumer".to_string()).or_default() += unencoded;
    }
    tbox.extend(domain_range);
    // All consumers are in place (augment encodings + domain/range), so dead
    // inverse bridges can be identified and dropped. When DL-safe rules are
    // active (`ht_rules`), rule bodies live outside `tbox`, so role-relevance
    // pruning over `tbox` alone cannot see roles consumed by rules (such as
    // inverse or symmetric bridges feeding a self-loop chain) and must not drop
    // any reverse-edge bridge.
    let no_prune = ht_rules || std::env::var_os("KM_NO_PRUNE").is_some();
    if !no_prune {
        preprocess::prune_dead_inverse_bridges(&mut tbox, &role_inverses);
    }
    // Decide EL routing on the full clause set. An ontology fenced out of the EL
    // fast path only by symmetric / inverse roles is still EL-routable when
    // those roles are inert -- not in the backward slice of roles that can reach
    // a named-class subsumption, equality, or unsat (`concept_relevant_roles`).
    // Prune the inert reverse-edge clauses and relax the routing predicate; roles
    // in the slice keep the ontology on the CB engine.
    // The backward relevance slice exists only to decide whether reverse-edge
    // clauses introduced for inverse or symmetric roles are inert. Ordinary EL
    // ontologies have neither kind of bridge, so computing the slice cannot
    // affect pruning or routing. Avoid its full clause/index pass and retain
    // the established strict RBox screen below.
    let has_reverse_role_bridges = !role_inverses.is_empty() || !symmetric_roles.is_empty();
    let relevant = if has_reverse_role_bridges && !ht_rules {
        preprocess::concept_relevant_roles(&tbox)
    } else {
        Default::default()
    };
    if !no_prune {
        preprocess::prune_inert_role_bridges(
            &mut tbox,
            &symmetric_roles,
            &role_inverses,
            &relevant,
        );
    }
    let inverses_inert = !ht_rules
        && role_inverses
            .iter()
            .all(|(r, s)| !relevant.contains(r) && !relevant.contains(s));
    let rbox_safe = if ht_rules {
        false
    } else if has_reverse_role_bridges {
        rbox::el_rbox_safe_relaxed(&rbox, &relevant)
    } else {
        rbox::el_rbox_safe(&rbox)
    };
    let el_rbox_safe = rbox_safe && inverses_inert && !(nominals_mode && has_individuals);
    t.lap("relevance+prune");
    let mut declared = Vec::new();
    for name in declared_raw {
        let s = reg.short(name);
        if s != "owl:Thing" && s != "owl:Nothing" {
            declared.push(s);
        }
    }
    if omit_separable_abox || disjoint_union_precheck {
        // A class mentioned only in the omitted ABox remains part of the
        // ontology's query signature. Give it an empty starting context so
        // completion applies global TBox consequences to it. Sorting the raw
        // names above makes fresh internal-name allocation deterministic.
        declared.extend(source_class_raw.into_iter().filter_map(|name| {
            let short = reg.short(name);
            (short != "owl:Thing" && short != "owl:Nothing").then_some(short)
        }));
        declared.sort_unstable();
        declared.dedup();
    }
    if ht_rules && !rule_individual_names.is_empty() {
        nominal_abox.rule_domain_individuals = sorted_unique(
            rule_individual_names
                .iter()
                .map(|raw| reg.short(raw))
                .collect(),
        );
        if nominal_abox.unsupported.is_empty() && profile.source.rule_axioms != 0 {
            nominal_abox.unsupported.push(format!(
                "{}{RULES_ABOX_UNSUPPORTED_SUFFIX}",
                profile.source.rule_axioms
            ));
            nominal_abox.complete = false;
        }
        // DL-safe rules quantify over every named individual in the ontology,
        // including declared-only (`Declaration(NamedIndividual(a))`) and
        // nominal-only individuals that carry no ABox assertion. Emit a
        // tautological `owl:Thing(a)` ground fact for each individual not
        // already present in `tbox` (after RBox and declaration names have
        // claimed their established short names) so `cb_to_ht` seeds its
        // nominal / `__O__` root in the rule tableau.
        let mut present_inds: HashSet<String> = HashSet::new();
        for c in &tbox {
            for atom in c.body.iter().chain(c.head.iter()) {
                match atom {
                    Atom::Concept(_, Term::Ind(i)) => {
                        present_inds.insert(i.clone());
                    }
                    Atom::Role(_, s, t) | Atom::Eq(s, t) => {
                        if let Term::Ind(i) = s {
                            present_inds.insert(i.clone());
                        }
                        if let Term::Ind(i) = t {
                            present_inds.insert(i.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        for raw in &rule_individual_names {
            let short = reg.short(raw);
            if present_inds.insert(short.clone()) {
                tbox.push(clauses::fact([Atom::Concept(
                    "owl:Thing".to_string(),
                    Term::Ind(short),
                )]));
            }
        }
    }
    // Resolve complex role constraints only after declarations have claimed
    // their established internal names. The prepass then materializes proven
    // bottom classes as ordinary constraints; no calculus rule changes.
    if let Some(prepass) = bottom_prepass {
        let role_constraints = bottom_role_constraints.resolve(&mut reg);
        let certified_bottom = prepass.certify(&role_constraints);
        tbox.extend(bottom_prepass::constraints(&certified_bottom));
        if std::env::var_os("KM_BOTTOM_PREPASS_STATS").is_some() {
            eprintln!(
                "BOTTOM-PREPASS seeds={} subclass={} exists={} contextual={} total={} forced={} markers={} incompatible={}",
                certified_bottom.seeds,
                certified_bottom.via_subclass,
                certified_bottom.via_existential,
                certified_bottom.contextual_roots,
                certified_bottom.classes.len(),
                certified_bottom.forced_subclasses.len(),
                certified_bottom.value_markers.len(),
                certified_bottom.incompatible_pairs.len(),
            );
        }
    }
    // A data property whose `DataPropertyRange` axioms intersect to the empty
    // set can carry no value: emit `P(x,y) -> ⊥` so any class requiring a
    // P-value is unsatisfiable (ore_ont_7901's structureFormat). Resolved last,
    // after declared names, to leave the internal-name order unchanged for
    // ontologies with no empty range.
    tbox.extend(data_ranges.empty_range_constraints(&mut reg));
    // Datatype (concrete-domain) relations between the `__dt__` abstraction
    // concepts occurring in the clause set: membership, value (in)equality,
    // range subsumption/disjointness, and finite covers, decided per the
    // OWL 2 datatype map and emitted as ordinary clauses (unknown relations
    // emit nothing, so unsupported corners keep the old sound abstraction).
    // KM_NO_DATATYPES restores the bare abstraction for A/B debugging.
    if std::env::var_os("KM_NO_DATATYPES").is_none() {
        let mut dt_names: BTreeSet<String> = BTreeSet::new();
        for c in &tbox {
            for a in c.body.iter().chain(c.head.iter()) {
                if let Atom::Concept(name, _) = a {
                    if name.starts_with("__dt__") {
                        dt_names.insert(name.clone());
                    }
                }
            }
        }
        if !dt_names.is_empty() {
            // Role inclusions, inverses and chains ride the RBox records, not
            // the clause stream: connect their roles as well.
            let mut linked_roles: Vec<Vec<String>> = Vec::new();
            for record in &rbox {
                match record {
                    rbox::RboxRecord::Subrole(a, b) | rbox::RboxRecord::Inverse(a, b) =>
                        linked_roles.push(vec![a.clone(), b.clone()]),
                    rbox::RboxRecord::Chain(a, b, c) =>
                        linked_roles.push(vec![a.clone(), b.clone(), c.clone()]),
                    rbox::RboxRecord::ChainN(chain, head) => {
                        let mut roles = chain.clone();
                        roles.push(head.clone());
                        linked_roles.push(roles);
                    }
                    _ => {}
                }
            }
            let groups = datatypes::datatype_role_groups_linked(&tbox, &linked_roles);
            // A finite range of at most as many values as one element can be
            // forced to have needs its exact cover, so counting over it
            // clashes (`≥ 10 u.integer[1,9]`). Covers are enumerated up to
            // that bound; a range the bound can exhaust but no cover
            // reaches is published as not represented.
            // The exact vocabulary: Boolean operands, ordered cells, and the
            // names outside the decided fragment, which are published as not
            // represented (docs/DATATYPES.md, "Boolean data ranges and
            // ordered cells"). Exhaustion and counting are decided on the
            // atomic names and cells; a Boolean name is equivalent to the
            // combination of its operands.
            let vocabulary = datatypes::vocabulary::expand(&dt_names, Some(&groups));
            let (mut integral_covers, integral_undecided) =
                datatypes::integral_cells_for_vocabulary(&vocabulary);
            let has_disjoint_data = profile.source.axiom_types.contains_key("DisjointDataProperties");
            let has_probe_value = vocabulary
                .names
                .iter()
                .any(|n| datatypes::is_data_property_probe_value(n));
            let (ieee_gap_covers, ieee_gap_beyond) =
                datatypes::ieee_thresholds::chain_gap_covers(
                    &vocabulary,
                    data_count_bound,
                    has_disjoint_data,
                    has_probe_value,
                    MAX_COUNTED_COVER,
                );
            integral_covers.extend(ieee_gap_covers);
            for (reason, name) in vocabulary.undecided.iter().chain(&integral_undecided) {
                if std::env::var_os("KM_DT_AUDIT").is_some() {
                    eprintln!("KM_DT_AUDIT undecided: {reason}: {name}");
                }
                *dropped_source_axioms.entry(format!("data range outside the decided datatype fragment: {reason}"))
                    .or_default() += 1;
            }
            let mut atomic_names: BTreeSet<String> = vocabulary.names.iter()
                .filter(|name| !vocabulary.boolean.contains(*name))
                .cloned()
                .collect();
            for (_, heads) in &integral_covers {
                for head in heads {
                    if !datatypes::synthesized_name_valid(head) {
                        *dropped_source_axioms
                            .entry("data range outside the decided datatype fragment: a synthesized integral cell outside the decided fragment".to_string())
                            .or_default() += 1;
                    }
                    atomic_names.insert(head.clone());
                }
            }
            let mut cover_cap = (data_count_bound.min(MAX_COUNTED_COVER as u64) as usize).max(8);
            let mut beyond = datatypes::ranges_beyond_cover(&atomic_names, cover_cap, data_count_bound);
            for name in ieee_gap_beyond {
                if !beyond.contains(&name) {
                    beyond.push(name);
                }
            }
            // A finite range the vocabulary's values plus the count bound
            // can exhaust also needs its cover (`exhaustible_ranges`); one
            // too large to enumerate is published as not represented.
            let exhaustible = datatypes::exhaustible_ranges(&atomic_names, data_count_bound);
            for (_, size) in &exhaustible {
                if *size <= MAX_COUNTED_COVER as u128 {
                    cover_cap = cover_cap.max(*size as usize);
                }
            }
            let covered_bodies: BTreeSet<&str> =
                integral_covers.iter().map(|(body, _)| body.as_str()).collect();
            for (name, _) in exhaustible {
                if !covered_bodies.contains(name.as_str())
                    && !datatypes::range_has_cover(&name, cover_cap)
                    && !beyond.contains(&name)
                {
                    beyond.push(name);
                }
            }
            if !beyond.is_empty() {
                *dropped_source_axioms
                    .entry("data cardinality over a range without an exact cover".to_string())
                    .or_default() += beyond.len() as u64;
            }
            // The data roles of the clause set, for the local singletons.
            let local_roles: Vec<String> = if local_value_singletons {
                let data: BTreeSet<&str> =
                    data_property_raw.iter().filter_map(|raw| reg.assigned(raw)).collect();
                let mut used: BTreeSet<String> = BTreeSet::new();
                for c in &tbox {
                    for atom in c.body.iter().chain(c.head.iter()) {
                        if let Atom::Role(name, ..) = atom {
                            if data.contains(name.as_str()) {
                                used.insert(name.clone());
                            }
                        }
                    }
                }
                used.into_iter().collect()
            } else {
                Vec::new()
            };
            let mode = if elide_value_singletons {
                datatypes::SingletonMode::Elide(&local_roles)
            } else if local_value_singletons {
                datatypes::SingletonMode::Local(&local_roles)
            } else {
                datatypes::SingletonMode::Keep
            };
            tbox.extend(datatypes::datatype_relation_clauses_prepared(
                &vocabulary, &integral_covers, cover_cap, mode,
            ));
        }
    }
    // Two-sorted domain encoding (docs/NOMINALS-CB.md, "Object and data
    // sorts"): under nominal clausification, when the clause set carries data
    // values, data ranges or data-property atoms next to nominals or
    // individuals, make `Δ_I ∩ Δ_D = ∅` explicit so that no `⊤ ⊑ C` fact
    // forces object structure on a data element. Outside that gate (in
    // particular on every input without data properties) the clause output
    // is unchanged.
    // Only names the primary parse has already registered resolve; an
    // unused declared data property has no clauses to sort.
    let data_roles: BTreeSet<String> = if has_individuals {
        data_property_raw
            .iter()
            .filter_map(|raw| reg.assigned(raw).map(str::to_string))
            .collect()
    } else {
        BTreeSet::new()
    };
    // The data properties a converted HT input must know about: those the
    // clause set or retained symbolic source axioms use. The native bridge
    // reads them to run its datatype admission gate even when no `__dt__`
    // concept occurs (m2197) or when a high data cardinality is kept only in
    // `source_axioms`.
    let used_data_roles: Vec<String> = if data_roles.is_empty() {
        Vec::new()
    } else {
        fn collect_source_data_roles<'a>(
            concept: &'a syntax::Concept,
            data_roles: &BTreeSet<String>,
            used: &mut BTreeSet<&'a str>,
        ) {
            match concept {
                syntax::Concept::Not(inner) => collect_source_data_roles(inner, data_roles, used),
                syntax::Concept::And(items) | syntax::Concept::Or(items) => {
                    for item in items {
                        collect_source_data_roles(item, data_roles, used);
                    }
                }
                syntax::Concept::Exists(role, filler)
                | syntax::Concept::Forall(role, filler)
                | syntax::Concept::AtLeast(_, role, filler)
                | syntax::Concept::AtMost(_, role, filler) => {
                    if let syntax::Role::Name(name) = role {
                        if data_roles.contains(name) {
                            used.insert(name.as_str());
                        }
                    }
                    collect_source_data_roles(filler, data_roles, used);
                }
                _ => {}
            }
        }
        let mut used: BTreeSet<&str> = BTreeSet::new();
        for c in &tbox {
            for atom in c.body.iter().chain(c.head.iter()) {
                if let Atom::Role(name, ..) = atom {
                    if data_roles.contains(name) {
                        used.insert(name.as_str());
                    }
                }
            }
        }
        for axiom in &source_axioms {
            collect_source_data_roles(&axiom.left, &data_roles, &mut used);
            collect_source_data_roles(&axiom.right, &data_roles, &mut used);
        }
        for individual in &nominal_abox.individuals {
            for assertion in &individual.assertions {
                collect_source_data_roles(assertion, &data_roles, &mut used);
            }
        }
        used.into_iter().map(str::to_string).collect()
    };
    // Outside nominal clausification the clause stream stays one-sorted.
    // With a nominal in the TBox and the sort encoding applicable, that
    // reading is stronger than the ontology (data successors fall under
    // `⊤ ⊑ C` and can be forced onto a named individual, m2197), so a forced
    // route on such a stream may publish neither verdict. Without a TBox
    // nominal the one-sorted reading is not stronger: a data element can take
    // the labels of an unravelled copy of any object, and the copies are
    // anonymous, so nothing forces them onto a named element
    // (docs/NOMINALS-CB.md section 6). The bridge-exclusive worker
    // (`KM_HT_ONLY=bridge`) is exempt: it reads the typed source and its
    // datatype gate defers on these inputs itself. A forced route then
    // publishes no verdict; under automatic routing the rule-consistency
    // checker does not publish an inconsistency from such a stream.
    let bridge_only = std::env::var("KM_HT_ONLY").ok().as_deref() == Some("bridge");
    let one_sorted_stream = !nominals_mode
        && nominal_proxies > 0
        && !bridge_only
        && sorts::applies(&tbox, &data_roles);
    if one_sorted_stream && automatic && std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING frontend: one-sorted data successors under automatic route {}", route.as_str());
    }
    let one_sorted_data_successors = one_sorted_stream;
    if nominals_mode && has_individuals && sorts::applies(&tbox, &data_roles) {
        let proxies: BTreeMap<String, String> = nominal_abox
            .individuals
            .iter()
            .filter_map(|entry| {
                let [proxy] = entry.proxies.as_slice() else { return None };
                Some((entry.individual.clone(), proxy.clone()))
            })
            .collect();
        let count = sorts::encode_with_classes(&mut tbox, &data_roles, &declared, &proxies);
        if std::env::var_os("KM_OFN_TIMING").is_some() {
            eprintln!("ofn [sorts] {} clauses added or relativized", count);
        }
    }
    t.lap("rbox+domain+declared");

    // KM_EMELIM: complementary-definer excluded-middle elimination (B≡¬A) — the
    // CB analogue of the HT-path absorption. Removes the ⊤⊑A∨B disjunctive facts
    // that otherwise produce covering disjuncts on every individual. Gated;
    // default off ⇒ output byte-identical to the prior binary.
    let tbox = if std::env::var_os("KM_EMELIM").is_some() {
        let (t, n) = clauses::elim_complements(tbox);
        if std::env::var_os("KM_OFN_TIMING").is_some() {
            eprintln!("ofn [emelim] eliminated {} complementary pairs", n);
        }
        t
    } else {
        tbox
    };

    // KM_ABSORB_HOIST: common-disjunct hoisting (P3, Konclude
    // CCommonDisjunctConceptExtractionPreProcess). Adds the sound unit
    // consequence `⊤⊑X` for any X that subsumes every disjunct of a covering
    // disjunction `⊤⊑A₁∨…∨Aₙ`, letting subsumption prune disjunctive width
    // earlier. Pure clause ADDITION of an already-entailed fact ⇒ no re-cert,
    // and inert (adds nothing) on ontologies without covering disjunctions, so
    // default-off keeps output byte-identical to the prior binary.
    let tbox = if std::env::var_os("KM_ABSORB_HOIST").is_some() {
        let (t, n) = clauses::hoist_common_disjuncts(tbox);
        if std::env::var_os("KM_OFN_TIMING").is_some() {
            eprintln!("ofn [hoist] added {} common-disjunct unit facts", n);
        }
        t
    } else {
        tbox
    };

    // Consume `tbox` while converting, so the DLClause set is freed as the JSON
    // clause set is built (rather than holding both in full at once).
    let mut jclauses: Vec<crate::json_io::JClause> =
        tbox.into_iter().map(clause_into_json).collect();
    t.lap("clause_to_json");

    // ELC is the only learned leaf whose exact semantic domain is known only
    // after normalization. The source tree may propose it, but the worker is
    // authorized only when both the RBox relevance test and the cert-off ELC
    // normal-form screen pass. A rejection changes the route, not the result of
    // a speculative reasoner run: no race and no wasted classification worker.
    // ELC and plain CB use the same clausification-affecting settings (rules and
    // absorption off), so applying the final CB bundle here preserves exactly
    // the clauses just constructed while configuring the parent orchestrator's
    // one selected worker.
    let pure_el_shape = automatic
        && (omit_separable_abox || route == crate::routing::Route::Elc)
        && crate::elcomplete::is_pure_el_shape(&jclauses);
    // The source router may have rejected ELC solely because it observed rich
    // expressions inside an ABox that the separation certificate has now
    // removed. Admit the retained TBox only after the normalized clause and
    // RBox screens prove the exact ELC contract. A non-EL retained TBox keeps
    // its originally selected complete route.
    if automatic
        && omit_separable_abox
        && !profile.inert_role_abox_probe_candidate
        && el_rbox_safe
        && pure_el_shape
    {
        route = crate::routing::Route::Elc;
        route.apply_environment();
    }
    if automatic && route == crate::routing::Route::Elc && (!el_rbox_safe || !pure_el_shape) {
        // The general policy withdraws to the portfolio, which carries an
        // exact fallback; v1.5.3 withdrew to the isolated plain CB bundle.
        route = match crate::routing::routing_policy() {
            crate::routing::RoutingPolicy::General => crate::routing::Route::ProductionAll,
            crate::routing::RoutingPolicy::V153 => crate::routing::Route::CbPlain16,
        };
        route.apply_environment();
    }

    // Seed every declared class absent from the clause set with a tautological
    // self-clause A(x) → A(x) (port of the declared-classes loop).
    seed_missing_declarations(&mut jclauses, &declared);

    // iri_map / named: every internal name registered to a real IRI, EXCEPT
    // anonymous blank nodes (`_:genidN` — OWL structure nodes for complex
    // class expressions / restrictions). On ABox-heavy ontologies these
    // dominate the meta (ore_ont_10073: 457675 of 473278 entries, 21 MB → the
    // ofn serialisation + the orchestrator's meta parse both scale with it).
    // A blank node is never a queryable NAMED class and a `_:genidN` string in
    // the class-hierarchy output is meaningless, so excluding it from both the
    // query/output `named` set and the output `iri_map` is output-neutral (the
    // blank-node CONCEPT stays in the clause set — only its query/output
    // registration is dropped). Gated by KM_KEEP_BLANK_NAMES for A/B.
    let drop_blank = std::env::var_os("KM_KEEP_BLANK_NAMES").is_none();
    let keep_blank_in_iri_map = !drop_blank || export_active;
    let separable_abox_export = if omit_separable_abox && export_active {
        let mut exp = SeparableAboxExport::default();
        if profile.atomic_class_abox_candidate {
            for (ind_raw_tok, class_raw_tok) in raw_atomic_ind_classes {
                let ind_short = reg.short(ind_raw_tok);
                let class_short = reg.short(class_raw_tok);
                exp.atomic_individual_classes.push((ind_short, class_short));
            }
            exp.atomic_individual_classes.sort();
            exp.atomic_individual_classes.dedup();
        } else if profile.positive_abox_tbox_separable {
            exp.positive_separable = !raw_top_identity_separable;
            exp.top_identity_separable = raw_top_identity_separable;
            let mut ind_shorts: Vec<String> = export_all_individuals
                .iter()
                .map(|raw| reg.short(raw))
                .collect();
            ind_shorts.sort();
            ind_shorts.dedup();
            let ind_idx: BTreeMap<String, usize> = ind_shorts
                .iter()
                .enumerate()
                .map(|(i, s)| (s.clone(), i))
                .collect();
            let mut parent: Vec<usize> = (0..ind_shorts.len()).collect();
            let find = |parent: &mut [usize], mut x: usize| -> usize {
                while parent[x] != x {
                    parent[x] = parent[parent[x]];
                    x = parent[x];
                }
                x
            };
            for (a_raw, b_raw) in raw_sames {
                let a_s = reg.short(a_raw);
                let b_s = reg.short(b_raw);
                if let (Some(&ia), Some(&ib)) = (ind_idx.get(&a_s), ind_idx.get(&b_s)) {
                    let ra = find(&mut parent, ia);
                    let rb = find(&mut parent, ib);
                    if ra != rb {
                        parent[ra.max(rb)] = ra.min(rb);
                    }
                }
            }
            if exp.top_identity_separable || profile.source.axiom_types.contains_key("DifferentIndividuals") {
                let mut by_root: BTreeMap<usize, Vec<String>> = BTreeMap::new();
                for (i, s) in ind_shorts.into_iter().enumerate() {
                    let r = find(&mut parent, i);
                    by_root.entry(r).or_default().push(s);
                }
                exp.ind_components = by_root.into_values().collect();
            } else if !ind_shorts.is_empty() {
                exp.ind_components = vec![ind_shorts];
            }
            if exp.positive_separable {
                for role_raw in export_object_properties {
                    let r_short = reg.short(role_raw);
                    if !matches!(
                        r_short.as_str(),
                        "owl:topObjectProperty"
                            | "http://www.w3.org/2002/07/owl#topObjectProperty"
                            | "owl:bottomObjectProperty"
                            | "http://www.w3.org/2002/07/owl#bottomObjectProperty"
                    ) {
                        exp.object_roles.push(r_short);
                    }
                }
                exp.object_roles.sort();
                exp.object_roles.dedup();
            }
        } else if profile.existential_witness_abox_candidate {
            exp.existential_assertions = raw_existential_assertions;
        } else if profile.inert_role_abox_probe_candidate {
            let covered: HashSet<String> = raw_inert_probes
                .iter()
                .map(|(ind, _)| ind.clone())
                .chain(raw_inert_extra_individuals.iter().cloned())
                .collect();
            let mut extra_inds = raw_inert_extra_individuals;
            for raw in &export_all_individuals {
                let ind = reg.short(raw);
                if !covered.contains(&ind) {
                    extra_inds.push(ind);
                }
            }
            extra_inds.sort();
            extra_inds.dedup();
            exp.inert_probes = raw_inert_probes;
            exp.inert_role_assertions = raw_inert_role_assertions;
            exp.inert_extra_individuals = extra_inds;
        }
        exp.projected_data_assertions = projected_data_assertions;
        Some(exp)
    } else if export_active && !projected_data_assertions.is_empty() {
        Some(SeparableAboxExport {
            projected_data_assertions,
            ..SeparableAboxExport::default()
        })
    } else {
        None
    };
    let synthetic_classes: Vec<String> = active_synthetic
        .classes
        .iter()
        .filter_map(|iri| reg.assigned(iri).map(str::to_string))
        .collect();
    let ground_private_classes: Vec<String> = active_synthetic
        .ground_private_classes
        .iter()
        .filter_map(|iri| reg.assigned(iri).map(str::to_string))
        .collect();
    let synthetic_individuals: Vec<String> = active_synthetic
        .individuals
        .iter()
        .filter_map(|iri| reg.assigned(iri).map(str::to_string))
        .collect();
    let synthetic_roles: Vec<String> = active_synthetic
        .roles
        .iter()
        .filter_map(|iri| reg.assigned(iri).map(str::to_string))
        .collect();
    let mut iri_entries: Vec<(String, String)> = reg
        .owned_entries()
        .filter(|(_, iri)| {
            (keep_blank_in_iri_map || !iri.starts_with("_:")) && !active_skolems.contains(*iri)
        })
        .map(|(internal, iri)| (internal.to_string(), iri.to_string()))
        .collect();
    iri_entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    let named = iri_entries
        .iter()
        .filter(|(_, iri)| !drop_blank || !iri.starts_with("_:"))
        .map(|(internal, _)| internal.clone())
        .collect::<Vec<_>>();
    // The disjoint-union theorem preserves the requested public taxonomy
    // concepts, not native-ABox singleton proxies or assertion markers. The
    // IRI registry normally keeps those generated symbols private; make that
    // source-to-theorem boundary executable and fail closed if a future
    // normalizer ever exposes one as a named query concept.
    if profile.disjoint_union_abox_candidate {
        let private_abox_concepts = nominal_abox
            .individuals
            .iter()
            .flat_map(|individual| individual.proxies.iter())
            .collect::<HashSet<_>>();
        if named
            .iter()
            .any(|concept| private_abox_concepts.contains(concept))
        {
            profile.disjoint_union_abox_candidate = false;
            profile.existential_witness_abox_candidate = false;
        }
    }
    // The iterator is already in key order. `BTreeMap` can bulk-extend its
    // right edge instead of performing a second independent ordering pass.
    let iri_map = iri_entries.into_iter().collect();
    t.lap("declared_seed+iri_map");

    // The deployable tree uses source/expressivity features because it must
    // choose before normalisation. A second full scan of multi-million-clause
    // giants would add classification time without influencing that choice.
    // `km profile` requests this detailed channel explicitly; ordinary
    // classification carries zeroed clause statistics in its meta.
    if std::env::var_os("KM_PROFILE_CLAUSES").is_some() {
        profile.clauses = profile::clause_statistics(&jclauses);
    }

    let rbox = rbox.iter().map(rbox::to_row).collect();
    Ok(FrontendResult {
        clauses: jclauses,
        rbox,
        iri_map,
        named,
        declared,
        el_rbox_safe,
        abox_inconsistent,
        asserted_classes: asserted_classes.into_iter().collect(),
        nominal_abox,
        cardinalities,
        definers,
        source_axioms,
        source_axioms_complete,
        ieee_thresholds_intervals,
        cbalg_source,
        rules,
        profile,
        route: route.as_str().to_string(),
        uncarried_data_assertions,
        dropped_source_axioms,
        route_approximations,
        data_roles: used_data_roles,
        one_sorted_data_successors,
        separable_abox_export,
        synthetic: active_synthetic,
        synthetic_classes,
        ground_private_classes,
        synthetic_individuals,
        synthetic_roles,
    })
}

fn route_needs_bottom_prepass(route: crate::routing::Route) -> bool {
    !matches!(
        route,
        crate::routing::Route::Elc | crate::routing::Route::ElcCert
    )
}

#[cfg(test)]
mod separable_abox_elision_tests {
    use super::{
        likely_atomic_class_only_abox, likely_separable_positive_abox,
        with_ofn_to_clauses_for_classifier_route, with_ofn_to_clauses_requested_route,
    };
    use crate::routing::Route;


    pub(super) fn lock_environment() -> crate::test_env::EnvGuard {
        crate::test_env::write()
    }

    #[test]
    fn optimistic_parse_screen_admits_only_likely_positive_abox_sources() {
        let _test_env = crate::test_env::write();
        assert!(likely_separable_positive_abox(
            "Ontology(SubClassOf(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:a>))"
        ));
        for unsafe_source in [
            "Ontology(SubClassOf(<urn:A> owl:Nothing) ClassAssertion(<urn:A> <urn:a>))",
            "Ontology(DisjointClasses(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:a>))",
            "Ontology(ObjectMaxCardinality(1 <urn:r>) ClassAssertion(<urn:A> <urn:a>))",
            "Ontology(DataPropertyRange(<urn:p> xsd:integer) DataPropertyAssertion(<urn:p> <urn:a> 1))",
            "Ontology(ObjectOneOf(<urn:a>) ClassAssertion(<urn:A> <urn:a>))",
            "Ontology(HasKey(<urn:A> (<urn:r>)) ClassAssertion(<urn:A> <urn:a>))",
        ] {
            assert!(!likely_separable_positive_abox(unsafe_source));
        }
    }

    #[test]
    fn atomic_parse_screen_rejects_every_other_abox_constructor() {
        let _test_env = crate::test_env::write();
        assert!(likely_atomic_class_only_abox(
            "Ontology(DisjointClasses(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:a>))"
        ));
        for source in [
            "Ontology(ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))",
            "Ontology(ClassAssertion(<urn:A> <urn:a>) NegativeObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))",
            "Ontology(ClassAssertion(<urn:A> <urn:a>) DataPropertyAssertion(<urn:p> <urn:a> 1))",
            "Ontology(ClassAssertion(<urn:A> <urn:a>) SameIndividual(<urn:a> <urn:b>))",
            "Ontology(ClassAssertion(<urn:A> <urn:a>) DifferentIndividuals(<urn:a> <urn:b>))",
            "Ontology(SubClassOf(<urn:A> ObjectMaxCardinality(1 <urn:r>)) ClassAssertion(<urn:A> <urn:a>))",
        ] {
            assert!(!likely_atomic_class_only_abox(source), "{source}");
        }
    }

    #[test]
    fn inert_role_abox_is_replaced_by_internal_type_probes() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(\
               SubClassOf(<urn:A> ObjectComplementOf(<urn:B>)) \
               SubClassOf(<urn:C> ObjectSomeValuesFrom(<urn:r> <urn:D>)) \
               InverseObjectProperties(<urn:r> <urn:s>) \
               SubObjectPropertyOf(<urn:q> owl:topObjectProperty) \
               ClassAssertion(<urn:A> <urn:a>) \
               ClassAssertion(<urn:C> <urn:a>) \
               ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>) \
               DifferentIndividuals(<urn:a> <urn:b> <urn:c>))",
            Route::Auto,
            |result| result,
        )
        .expect("inert role ABox source");
        assert!(result.profile.inert_role_abox_probe_candidate);
        assert_eq!(result.route, Route::ProductionAll.as_str());
        assert!(result.nominal_abox.is_empty());
        assert_eq!(result.asserted_classes, vec!["__km_abox_probe_0"]);
        let rendered = serde_json::to_string(&result.clauses).expect("render clauses");
        assert!(rendered.contains("__km_abox_probe_0"));
    }

    #[test]
    fn role_readers_and_equality_generators_reject_inert_projection() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        for source in [
            "Ontology(ObjectPropertyDomain(<urn:q> <urn:A>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(SubClassOf(ObjectSomeValuesFrom(<urn:q> owl:Thing) <urn:A>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(SubObjectPropertyOf(<urn:q> <urn:r>) SubClassOf(ObjectSomeValuesFrom(<urn:r> owl:Thing) <urn:A>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(InverseObjectProperties(<urn:q> <urn:r>) SubClassOf(ObjectSomeValuesFrom(<urn:r> owl:Thing) <urn:A>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(FunctionalObjectProperty(<urn:q>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(DisjointObjectProperties(<urn:q> <urn:r>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(SameIndividual(<urn:a> <urn:b>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
            "Ontology(EquivalentClasses(<urn:A> ObjectOneOf(<urn:a>)) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:q> <urn:a> <urn:b>))",
        ] {
            let result = with_ofn_to_clauses_requested_route(source, Route::Auto, |result| result)
                .expect("supported source");
            assert!(!result.profile.inert_role_abox_probe_candidate, "{source}");
        }
    }

    #[test]
    fn inert_role_abox_precondition_clauses_accept_and_reject_precisely() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let nonpos = "SubClassOf(<urn:X> ObjectComplementOf(<urn:Y>))";
        // Legitimate admissions: unread super-property above a TBox-read sub-property,
        // transitive/symmetric/reflexive unread roles, punned IRIs, inverse assertion.
        for accepted in [
            format!(
                "Ontology({nonpos} SubObjectPropertyOf(<urn:p> <urn:r>) \
                 SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:p> <urn:B>)) \
                 TransitiveObjectProperty(<urn:r>) SymmetricObjectProperty(<urn:r>) \
                 ReflexiveObjectProperty(<urn:r>) \
                 ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>) \
                 DifferentIndividuals(<urn:a> <urn:b>))"
            ),
            format!(
                "Ontology({nonpos} SubObjectPropertyOf(<urn:p> <urn:r>) \
                 SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:p> <urn:B>)) \
                 ClassAssertion(<urn:A> <urn:A>) ObjectPropertyAssertion(ObjectInverseOf(<urn:r>) <urn:A> <urn:r>) \
                 DifferentIndividuals(<urn:A> <urn:r>))"
            ),
        ] {
            let result = with_ofn_to_clauses_requested_route(&accepted, Route::Auto, |r| r)
                .expect("accepted inert-role source");
            assert!(result.profile.inert_role_abox_probe_candidate, "{accepted}");
        }
        // Forced non-Auto route and KM_NO_INERT_ROLE_ABOX_PROBES must never admit.
        let base_ok = format!(
            "Ontology({nonpos} SubObjectPropertyOf(<urn:p> <urn:r>) \
             SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:p> <urn:B>)) \
             ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>) \
             DifferentIndividuals(<urn:a> <urn:b>))"
        );
        let manual = with_ofn_to_clauses_requested_route(&base_ok, Route::CbPlain1, |r| r)
            .expect("manual route");
        assert!(!manual.profile.inert_role_abox_probe_candidate);
        {
            let _guard = crate::test_env::EnvVar::set("KM_NO_INERT_ROLE_ABOX_PROBES", "1");
            let disabled = with_ofn_to_clauses_requested_route(&base_ok, Route::Auto, |r| r)
                .expect("disabled inert probe");
            assert!(!disabled.profile.inert_role_abox_probe_candidate);
        }
        // Rejections: every clause of the precondition must fail closed.
        for rejected in [
            // Positive-separable ABox (handled directly by Route::Elc)
            "Ontology(SubClassOf(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))".to_string(),
            // Role chain with reflexive second body role (OLDER-2)
            format!(
                "Ontology({nonpos} ReflexiveObjectProperty(<urn:s>) \
                 SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:t>) \
                 SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:B>) <urn:C>) \
                 ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"
            ),
            // Role chain with TBox-existential second body role (OLDER-2)
            format!(
                "Ontology({nonpos} SubClassOf(owl:Thing ObjectSomeValuesFrom(<urn:s> <urn:B>)) \
                 SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:t>) \
                 SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:B>) <urn:C>) \
                 ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"
            ),
            // Inverse inside subproperty reaching a read role
            format!(
                "Ontology({nonpos} SubObjectPropertyOf(ObjectInverseOf(<urn:r>) <urn:t>) \
                 SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:B>) <urn:C>) \
                 ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"
            ),
            // Inverse inside chain reaching a read role
            format!(
                "Ontology({nonpos} SubObjectPropertyOf(ObjectPropertyChain(<urn:s> ObjectInverseOf(<urn:r>)) <urn:t>) \
                 SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:B>) <urn:C>) \
                 ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"
            ),
            // Asymmetric / Irreflexive / InverseFunctional / Cardinality / HasSelf / HasKey / Rule
            format!("Ontology({nonpos} AsymmetricObjectProperty(<urn:r>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} IrreflexiveObjectProperty(<urn:r>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} InverseFunctionalObjectProperty(<urn:r>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} SubClassOf(<urn:A> ObjectMaxCardinality(1 <urn:p>)) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} SubClassOf(<urn:A> ObjectMinCardinality(2 <urn:p>)) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} SubClassOf(<urn:A> ObjectHasSelf(<urn:p>)) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} HasKey(<urn:A> (<urn:r>) ()) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} DLSafeRule(Body(ClassAtom(<urn:A> Variable(<urn:x>))) Head(ClassAtom(<urn:B> Variable(<urn:x>)))) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            // Nominals / ObjectHasValue / top & bottom property
            format!("Ontology({nonpos} SubClassOf(<urn:A> ObjectHasValue(<urn:p> <urn:a>)) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} SubObjectPropertyOf(owl:topObjectProperty <urn:p>) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} SubObjectPropertyOf(<urn:r> owl:bottomObjectProperty) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            // Negative assertion, data assertion + functional data property, complex class assertion
            format!("Ontology({nonpos} ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>) NegativeObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} FunctionalDataProperty(<urn:dp>) DataPropertyAssertion(<urn:dp> <urn:a> \"1\"^^xsd:integer) ClassAssertion(<urn:A> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            format!("Ontology({nonpos} ClassAssertion(ObjectComplementOf(<urn:A>) <urn:a>) ClassAssertion(<urn:B> <urn:a>) ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))"),
            // Zero role assertions (DifferentIndividuals alone)
            format!("Ontology({nonpos} ClassAssertion(<urn:A> <urn:a>) DifferentIndividuals(<urn:a> <urn:b>))"),
        ] {
            let result = with_ofn_to_clauses_requested_route(&rejected, Route::Auto, |r| r)
                .expect("rejected inert-role source");
            assert!(!result.profile.inert_role_abox_probe_candidate, "{rejected}");
        }
    }

    #[test]
    fn extended_atomic_abox_admits_non_el_object_tboxes() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        for axiom in [
            "SubClassOf(<urn:A> ObjectUnionOf(<urn:B> <urn:C>))",
            "SubClassOf(<urn:A> ObjectAllValuesFrom(<urn:r> <urn:B>))",
            "SubClassOf(<urn:A> ObjectSomeValuesFrom(ObjectInverseOf(<urn:r>) <urn:B>)) InverseObjectProperties(<urn:r> <urn:s>)",
            "ObjectPropertyDomain(<urn:r> ObjectUnionOf(<urn:A> <urn:B>)) ObjectPropertyRange(ObjectInverseOf(<urn:r>) ObjectAllValuesFrom(<urn:s> <urn:B>))",
        ] {
            let source = format!("Ontology({axiom} DisjointClasses(<urn:D> <urn:E>) ClassAssertion(<urn:A> <urn:a>) ClassAssertion(<urn:B> _:genid1))");
            let default_result = with_ofn_to_clauses_requested_route(&source, Route::Auto, |r| r).expect("default non-EL object source");
            assert!(!default_result.profile.atomic_class_abox_candidate, "{axiom}");
            let result = with_ofn_to_clauses_for_classifier_route(&source, Route::Auto, |r| r).expect("supported non-EL object source");
            assert!(!result.profile.positive_el_abox_materializable, "{axiom}");
            assert!(result.profile.disjoint_union_abox_candidate, "{axiom}");
            assert!(result.profile.atomic_class_abox_candidate, "{axiom}");
            assert_eq!(result.asserted_classes, vec!["A", "B"]);
            assert!(result.nominal_abox.individuals.is_empty());
        }
    }

    #[test]
    fn extended_atomic_abox_rejects_non_el_source_constraints() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        for extra in [
            "SubClassOf(<urn:B> ObjectOneOf(<urn:a>))",
            "SubClassOf(<urn:B> ObjectSomeValuesFrom(owl:topObjectProperty <urn:C>))",
            "HasKey(<urn:A> (<urn:r>) ())",
            "SubClassOf(<urn:B> DataSomeValuesFrom(<urn:p> xsd:integer))",
            "DataPropertyAssertion(<urn:p> <urn:a> \"x\")",
            "ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>)",
            "NegativeObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>)",
            "SameIndividual(<urn:a> <urn:b>)",
            "DifferentIndividuals(<urn:a> <urn:b>)",
            "DisjointObjectProperties(<urn:r> <urn:s>)",
        ] {
            let source = format!("Ontology(SubClassOf(<urn:A> ObjectUnionOf(<urn:B> <urn:C>)) ClassAssertion(<urn:A> <urn:a>) {extra})");
            let result = with_ofn_to_clauses_for_classifier_route(&source, Route::Auto, |r| r).expect("valid non-EL rejected projection source");
            assert!(!result.profile.positive_el_abox_materializable, "{extra}");
            assert!(!result.profile.atomic_class_abox_candidate, "{extra}");
        }
    }

    #[test]
    fn extended_atomic_abox_observer_preserves_joint_membership_and_alias_rejection() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        for (second, accepted) in [("<http://example.org/a>", false), (":a", false), ("<http://example.org/b>", true), ("_:bnode1", true)] {
            let source = format!("Prefix(:=<http://example.org/>) Ontology(SubClassOf(<http://example.org/C> ObjectUnionOf(<http://example.org/D> <http://example.org/E>)) DisjointClasses(<http://example.org/A> <http://example.org/B>) ClassAssertion(<http://example.org/A> <http://example.org/a>) ClassAssertion(<http://example.org/B> {second}))");
            let result = with_ofn_to_clauses_for_classifier_route(&source, Route::Auto, |r| r).expect("non-EL atomic joint membership source");
            assert!(!result.profile.positive_el_abox_materializable);
            assert!(result.profile.disjoint_union_abox_candidate);
            assert_eq!(result.profile.atomic_class_abox_candidate, accepted, "{second}");
            if second == "<http://example.org/a>" { assert!(result.abox_inconsistent); }
        }
    }

    #[test]
    fn extended_atomic_abox_source_whitelist_fails_closed_and_retains_el_arm() {
        let _test_env = crate::test_env::write();
        use crate::frontend::profile::{atomic_class_abox_source_admissible, OntologyProfile};
        let mut profile = OntologyProfile::default();
        profile.disjoint_union_abox_candidate = true;
        profile.source.axiom_types.insert("ClassAssertion".into(), 1);
        profile.source.axiom_types.insert("SubClassOf".into(), 1);
        assert!(atomic_class_abox_source_admissible(&profile));
        for rejected in ["UnknownFutureAxiom", "DisjointObjectProperties", "DataPropertyDomain", "HasKey", "Import"] {
            profile.source.axiom_types.insert(rejected.into(), 1);
            assert!(!atomic_class_abox_source_admissible(&profile), "{rejected}");
            profile.source.axiom_types.remove(rejected);
        }
        for (closure, datatype, grounding) in [(false, false, false), (true, true, false), (true, false, true)] {
            profile.disjoint_union_abox_candidate = closure;
            profile.expressivity.datatype = datatype;
            profile.expressivity.grounding = grounding;
            assert!(!atomic_class_abox_source_admissible(&profile));
        }
        // Existing EL admission is retained as the identical first disjunct.
        profile.positive_el_abox_materializable = true;
        assert!(atomic_class_abox_source_admissible(&profile));
    }

    #[test]
    fn certified_positive_abox_is_removed_before_clausification() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(SubClassOf(<urn:A> <urn:B>) \
             ClassAssertion(ObjectIntersectionOf(<urn:A> <urn:C>) <urn:a>) \
             ObjectPropertyAssertion(<urn:r> <urn:a> <urn:b>))",
            Route::Elc,
            |result| result,
        )
        .expect("positive source");
        assert_eq!(result.route, Route::Elc.as_str());
        assert!(result.profile.positive_abox_tbox_separable);
        assert!(!result.profile.positive_el_abox_materializable);
        assert_eq!(result.profile.source.abox_axioms, 2);
        assert!(result.nominal_abox.individuals.is_empty());
        assert!(result.nominal_abox.role_assertions.is_empty());
        assert_eq!(
            result.clauses.len(),
            2,
            "A subclass B plus the ABox-only C query seed remain"
        );
    }

    #[test]
    fn atomic_class_abox_is_projected_but_retains_consistency_queries() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(\
               Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) \
               DisjointClasses(<urn:A> <urn:B>) \
               ClassAssertion(<urn:A> <urn:a>) ClassAssertion(<urn:A> <urn:b>))",
            Route::Auto,
            |result| result,
        )
        .expect("atomic ABox source");
        assert!(!result.profile.positive_abox_tbox_separable);
        assert!(result.profile.atomic_class_abox_candidate);
        assert!(!result.profile.positive_el_abox_materializable);
        assert_eq!(result.asserted_classes, vec!["A"]);
        assert!(result.nominal_abox.individuals.is_empty());
        assert!(result.clauses.iter().all(|clause| {
            clause
                .body
                .iter()
                .chain(&clause.head)
                .all(|atom| match atom {
                    crate::json_io::JAtom::Concept { term, .. } => {
                        !matches!(term, crate::json_io::JTerm::Ind { .. })
                    }
                    crate::json_io::JAtom::Role { source, target, .. } => {
                        !matches!(source, crate::json_io::JTerm::Ind { .. })
                            && !matches!(target, crate::json_io::JTerm::Ind { .. })
                    }
                    crate::json_io::JAtom::Eq { left, right } => {
                        !matches!(left, crate::json_io::JTerm::Ind { .. })
                            && !matches!(right, crate::json_io::JTerm::Ind { .. })
                    }
                })
        }));
    }

    #[test]
    fn atomic_abox_projection_preserves_joint_membership() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        for (second_individual, expect_projection, expect_clash) in [
            ("<http://example.org/a>", false, true),
            ("<http://example.org/b>", true, false),
            (":a", false, false),
        ] {
            let source = format!(
                "Prefix(:=<http://example.org/>) Ontology(\
                 DisjointClasses(<http://example.org/A> <http://example.org/B>) \
                 ClassAssertion(<http://example.org/A> <http://example.org/a>) \
                 ClassAssertion(<http://example.org/B> {second_individual}))"
            );
            let result = with_ofn_to_clauses_requested_route(&source, Route::Auto, |r| r)
                .expect("atomic ABox source");
            assert_eq!(
                result.profile.atomic_class_abox_candidate,
                expect_projection
            );
            // The alias case tests conservative admission only; prefix
            // normalization is outside this projection's contract.
            if second_individual != ":a" {
                assert_eq!(result.abox_inconsistent, expect_clash);
            }
        }
    }

    #[test]
    fn bottom_constrained_atomic_abox_is_projected_for_taxonomy_check() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(SubClassOf(<urn:A> owl:Nothing) ClassAssertion(<urn:A> <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("EL ABox source");
        assert!(!result.profile.positive_abox_tbox_separable);
        assert!(result.profile.atomic_class_abox_candidate);
        assert!(!result.profile.positive_el_abox_materializable);
        assert_eq!(result.asserted_classes, vec!["A"]);
        assert!(result.nominal_abox.individuals.is_empty());
    }

    #[test]
    fn direct_bottom_assertion_stays_on_full_abox_path() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(ClassAssertion(owl:Nothing <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("bottom assertion source");
        assert!(!result.profile.atomic_class_abox_candidate);
        assert!(result.profile.positive_el_abox_materializable);
        assert_eq!(result.nominal_abox.individuals.len(), 1);
    }

    #[test]
    fn complex_class_assertion_stays_on_full_abox_path() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(\
               DisjointClasses(<urn:A> <urn:B>) \
               ClassAssertion(ObjectIntersectionOf(<urn:A> <urn:B>) <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("complex assertion source");
        assert!(!result.profile.atomic_class_abox_candidate);
        assert!(result.profile.positive_el_abox_materializable);
        assert_eq!(result.nominal_abox.individuals.len(), 1);
        assert_eq!(result.nominal_abox.individuals[0].assertions.len(), 1);
    }

    #[test]
    fn exact_disjoint_union_consistency_verdict_authorizes_elision() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_DISJOINT_UNION_ABOX_CONSISTENT", "1");
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(DisjointClasses(<urn:A> <urn:B>) ClassAssertion(<urn:C> <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("disjoint-union source");
        assert!(!result.profile.positive_abox_tbox_separable);
        assert!(result.profile.disjoint_union_abox_candidate);
        assert!(result.nominal_abox.individuals.is_empty());
        assert_eq!(result.profile.source.abox_axioms, 1);
        assert!(
            result.declared.iter().any(|class| class == "C"),
            "an ABox-only query class must survive projection"
        );
    }

    #[test]
    fn isolated_existential_witness_abox_is_projected_to_production() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(\
               SubClassOf(<urn:X> owl:Nothing) \
               SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:r>) \
               ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>) \
               ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:D>) <urn:a>) \
               ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:b>))",
            Route::Auto,
            |result| result,
        )
        .expect("isolated existential ABox");
        assert!(!result.profile.positive_abox_tbox_separable);
        assert!(result.profile.existential_witness_abox_candidate);
        assert_eq!(
            result.route,
            Route::Elc.as_str(),
            "the projected synthetic TBox is exact EL; richer SRIQ inputs retain production_all"
        );
        assert!(result.nominal_abox.individuals.is_empty());
        assert_eq!(result.asserted_classes, vec!["C", "D"]);
        assert!(result
            .clauses
            .iter()
            .all(
                |clause| clause.body.iter().chain(&clause.head).all(|atom| !matches!(
                    atom,
                    crate::json_io::JAtom::Concept {
                        term: crate::json_io::JTerm::Ind { .. },
                        ..
                    } | crate::json_io::JAtom::Role {
                        source: crate::json_io::JTerm::Ind { .. },
                        ..
                    } | crate::json_io::JAtom::Role {
                        target: crate::json_io::JTerm::Ind { .. },
                        ..
                    }
                ))
            ));
    }

    #[test]
    fn existential_witness_projection_preserves_tbox_bottom_prepass() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let projected = with_ofn_to_clauses_requested_route(
            "Ontology(\
               Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) Declaration(Class(<urn:C>)) \
               Declaration(Class(<urn:U>)) Declaration(Class(<urn:V>)) Declaration(Class(<urn:W>)) \
               Declaration(ObjectProperty(<urn:p>)) Declaration(ObjectProperty(<urn:r>)) \
               Declaration(ObjectProperty(<urn:s>)) \
               SubClassOf(<urn:B> owl:Nothing) \
               SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:p> <urn:B>)) \
               EquivalentClasses(<urn:U> ObjectUnionOf(<urn:V> <urn:W>)) \
               SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:r>) \
               ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("projected source");
        let stripped = with_ofn_to_clauses_requested_route(
            "Ontology(\
               Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) Declaration(Class(<urn:C>)) \
               Declaration(Class(<urn:U>)) Declaration(Class(<urn:V>)) Declaration(Class(<urn:W>)) \
               Declaration(ObjectProperty(<urn:p>)) Declaration(ObjectProperty(<urn:r>)) \
               Declaration(ObjectProperty(<urn:s>)) \
               SubClassOf(<urn:B> owl:Nothing) \
               SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:p> <urn:B>)) \
               EquivalentClasses(<urn:U> ObjectUnionOf(<urn:V> <urn:W>)) \
               SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:r>))",
            Route::Auto,
            |result| result,
        )
        .expect("independently stripped source");

        assert!(projected.profile.existential_witness_abox_candidate);
        assert_eq!(projected.route, Route::ProductionAll.as_str());
        assert_eq!(stripped.route, Route::ProductionAll.as_str());
        assert_eq!(projected.clauses.len(), stripped.clauses.len());
        assert!(projected.clauses == stripped.clauses);
        assert_eq!(projected.rbox, stripped.rbox);
    }

    /// cert5 seed 142500137. The witness certificate tells the router and the
    /// orchestrator that the ABox was replaced by its fillers. A caller that
    /// keeps the ABox (`KM_NO_SEPARABLE_ABOX_ELISION`) or forces a route on
    /// which the replacement does not run must not receive it: the portfolio's
    /// CB arm never reads the kept assertion and no filler is recorded, so
    /// `b : ∃r.E` over an empty `E` was answered "consistent".
    #[test]
    fn existential_witness_certificate_is_issued_only_with_the_projection() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let source = "Ontology(\
               SubClassOf(<urn:E> owl:Nothing) \
               ObjectPropertyDomain(ObjectInverseOf(<urn:s>) <urn:A>) \
               ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:E>) <urn:b>))";
        let projected =
            with_ofn_to_clauses_requested_route(source, Route::Auto, |result| result)
                .expect("projected source");
        assert!(projected.profile.existential_witness_abox_candidate);
        assert!(projected.nominal_abox.individuals.is_empty());
        assert_eq!(projected.asserted_classes, vec!["E"]);

        let kept = {
            let _guard = crate::routing::EnvironmentGuard::capture();
            std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
            with_ofn_to_clauses_requested_route(source, Route::Auto, |result| result)
                .expect("kept source")
        };
        assert!(
            !kept.profile.existential_witness_abox_candidate,
            "a kept ABox must not carry the certificate of its projection"
        );
        assert_eq!(kept.nominal_abox.individuals.len(), 1, "the assertion is kept");

        // A forced route other than the ELC leaf keeps the ABox as well.
        let forced =
            with_ofn_to_clauses_requested_route(source, Route::ProductionAll, |result| result)
                .expect("forced source");
        assert!(!forced.profile.existential_witness_abox_candidate);

        // The invariant itself, on every admitted shape of the unit tests
        // above: certificate present <=> assertions gone and fillers recorded.
        for (keep, text) in [false, true].into_iter().flat_map(|keep| {
            [
                source,
                "Ontology(SubClassOf(<urn:X> owl:Nothing) \
                 SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:r>) \
                 ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>) \
                 ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:D>) <urn:a>))",
            ]
            .map(|text| (keep, text))
        }) {
            let _guard = crate::routing::EnvironmentGuard::capture();
            if keep {
                std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
            }
            let result = with_ofn_to_clauses_requested_route(text, Route::Auto, |result| result)
                .expect("well-formed source");
            assert_eq!(
                result.profile.existential_witness_abox_candidate, !keep,
                "keep={keep} {text}"
            );
            assert_eq!(
                result.nominal_abox.individuals.is_empty(),
                !keep,
                "keep={keep} {text}"
            );
        }
    }

    #[test]
    fn existential_witness_projection_rejects_every_role_coupling() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        for rejected in [
            "Ontology(SubClassOf(<urn:X> owl:Nothing) \
             SubClassOf(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:D>) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>))",
            "Ontology(ObjectPropertyRange(<urn:r> <urn:D>) \
             SubClassOf(<urn:C> ObjectComplementOf(<urn:D>)) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>))",
            "Prefix(u:=<urn:>) Ontology(ObjectPropertyDomain(Annotation(rdfs:label \"x\") u:r <urn:D>) \
             SubClassOf(<urn:C> ObjectComplementOf(<urn:D>)) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>))",
            "Ontology(SubClassOf(<urn:X> owl:Nothing) \
             SubObjectPropertyOf(ObjectPropertyChain(<urn:s> <urn:r>) <urn:r>) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>))",
            "Ontology(SubClassOf(<urn:X> owl:Nothing) \
             SubObjectPropertyOf(ObjectPropertyChain(<urn:r> <urn:s>) <urn:t>) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>))",
            "Ontology(SubClassOf(<urn:X> owl:Nothing) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:a>) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:s> <urn:C>) <urn:b>))",
            "Ontology(SubClassOf(<urn:X> owl:Nothing) \
             ClassAssertion(ObjectSomeValuesFrom(<urn:r> ObjectIntersectionOf(<urn:C> <urn:D>)) <urn:a>))",
        ] {
            let result = with_ofn_to_clauses_requested_route(rejected, Route::Auto, |result| {
                result.profile.existential_witness_abox_candidate
            })
            .expect("well-formed rejected source");
            assert!(!result, "unexpectedly admitted {rejected}");
        }
    }

    #[test]
    fn disjoint_union_public_signature_excludes_native_abox_private_concepts() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(DisjointClasses(<urn:A> <urn:B>) ClassAssertion(<urn:C> <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("disjoint-union source");
        let private = result
            .nominal_abox
            .individuals
            .iter()
            .flat_map(|individual| individual.proxies.iter())
            .collect::<std::collections::HashSet<_>>();
        let overlap = result
            .named
            .iter()
            .filter(|name| private.contains(*name))
            .cloned()
            .collect::<Vec<_>>();
        assert!(
            result.profile.disjoint_union_abox_candidate,
            "private/public overlap: {overlap:?}"
        );
        assert!(overlap.is_empty());
    }

    #[test]
    fn atomic_abox_supersedes_disjoint_union_precheck() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        use crate::json_io::{JAtom, JTerm};

        fn term_has_individual(term: &JTerm) -> bool {
            match term {
                JTerm::Ind { .. } => true,
                JTerm::Fun { arg, .. } => term_has_individual(arg),
                JTerm::Var { .. } | JTerm::Aux { .. } => false,
            }
        }
        fn atom_has_individual(atom: &JAtom) -> bool {
            match atom {
                JAtom::Concept { term, .. } => term_has_individual(term),
                JAtom::Role { source, target, .. } => {
                    term_has_individual(source) || term_has_individual(target)
                }
                JAtom::Eq { left, right } => {
                    term_has_individual(left) || term_has_individual(right)
                }
            }
        }

        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ABOX_DISJOINT_UNION_CHECK", "1");
        // The atomic shortcut needs independent witnesses for different
        // asserted classes. Same-individual conjunctions use the full path.
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(DisjointClasses(<urn:A> <urn:B>) \
             ClassAssertion(<urn:C> <http://example.org/a>) ClassAssertion(<urn:D> <http://example.org/b>) \
             ClassAssertion(<urn:E> <http://example.org/c>) ClassAssertion(<urn:F> <http://example.org/d>) \
             ClassAssertion(<urn:G> <http://example.org/e>) ClassAssertion(<urn:H> <http://example.org/f>) \
             ClassAssertion(<urn:I> <http://example.org/g>) ClassAssertion(<urn:J> <http://example.org/h>))",
            Route::Auto,
            |result| result,
        )
        .expect("disjoint-union precheck source");
        assert!(result.profile.disjoint_union_abox_candidate);
        assert!(result.profile.atomic_class_abox_candidate);
        assert!(result.nominal_abox.individuals.is_empty());
        assert!(result.el_rbox_safe);
        assert!(
            result.declared.iter().any(|class| class == "C"),
            "an ABox-only query class must be seeded in the precheck TBox view"
        );
        assert!(result
            .clauses
            .iter()
            .flat_map(|clause| clause.body.iter().chain(&clause.head))
            .all(|atom| !atom_has_individual(atom)));
    }

    #[test]
    fn subthreshold_atomic_abox_uses_exact_el_projection() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ABOX_DISJOINT_UNION_CHECK", "1");
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(DisjointClasses(<urn:A> <urn:B>) ClassAssertion(<urn:C> <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("subthreshold nominal source");
        assert_eq!(result.profile.source.abox_axioms, 1);
        assert!(result.profile.disjoint_union_abox_candidate);
        assert!(result.profile.atomic_class_abox_candidate);
        assert_eq!(result.route, Route::Elc.as_str());
        assert_eq!(result.asserted_classes, vec!["C"]);
        assert!(result.nominal_abox.individuals.is_empty());
    }

    #[test]
    fn automatic_route_omits_a_separable_abox_before_worker_selection() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(SubClassOf(<urn:A> <urn:B>) ClassAssertion(<urn:A> <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("positive source");
        assert!(result.profile.positive_abox_tbox_separable);
        assert!(!result.profile.positive_el_abox_materializable);
        assert_eq!(result.route, Route::Elc.as_str());
        assert!(result.nominal_abox.individuals.is_empty());
        assert_eq!(result.clauses.len(), 1, "only A subclass B remains");
    }

    #[test]
    fn omitted_abox_only_class_keeps_a_context_for_global_tbox_axioms() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            "Ontology(SubClassOf(owl:Thing <urn:D>) ClassAssertion(<urn:C> <urn:a>))",
            Route::Auto,
            |result| result,
        )
        .expect("positive source");
        assert!(result.profile.positive_abox_tbox_separable);
        assert_eq!(result.route, Route::Elc.as_str());
        assert!(result.nominal_abox.individuals.is_empty());
        assert_eq!(
            result.clauses.len(),
            2,
            "global axiom plus tautological C query seed"
        );
    }

    /// Miniature of the ORE 16303 feature shape: an inverse/complement
    /// terminology whose only universal-role occurrence is a tautological
    /// `r ⊑ owl:topObjectProperty`, plus a positive object ABox whose asserted
    /// role is read by a TBox existential. No projection certificate applies,
    /// so the exact typed bridge portfolio must be selected instead of eager
    /// nominal root-context materialisation.
    const VACUOUS_TOP_ROLE_OBJECT_ABOX: &str = "Ontology(\
           SubObjectPropertyOf(<urn:r> owl:topObjectProperty) \
           InverseObjectProperties(<urn:s> <urn:t>) \
           SubClassOf(<urn:A> ObjectComplementOf(<urn:B>)) \
           SubClassOf(<urn:C> ObjectSomeValuesFrom(<urn:s> <urn:A>)) \
           SubClassOf(ObjectSomeValuesFrom(<urn:r> owl:Thing) <urn:D>) \
           ClassAssertion(<urn:A> <urn:a>) \
           ClassAssertion(<urn:B> <urn:b>) \
           ObjectPropertyAssertion(<urn:s> <urn:a> <urn:b>) \
           DifferentIndividuals(<urn:a> <urn:b>))";

    #[test]
    fn vacuous_top_role_object_abox_selects_the_certified_typed_bridge() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        let result = with_ofn_to_clauses_requested_route(
            VACUOUS_TOP_ROLE_OBJECT_ABOX,
            Route::Auto,
            |result| result,
        )
        .expect("vacuous top-role object ABox source");
        assert!(
            !result.profile.expressivity.universal_role,
            "the retained ontology has no universal role"
        );
        assert!(result.profile.disjoint_union_abox_candidate);
        assert!(!result.profile.positive_abox_tbox_separable);
        assert!(
            !result.profile.inert_role_abox_probe_candidate,
            "the asserted role is read by a TBox existential"
        );
        assert!(!result.profile.existential_witness_abox_candidate);
        assert_eq!(result.route, Route::CertifiedNominals.as_str());
        assert!(result.nominal_abox.complete);
        assert!(result.nominal_abox.unsupported.is_empty());
        assert_eq!(result.nominal_abox.individuals.len(), 2);
        let mentions_top = |text: &str| text.contains("topObjectProperty");
        assert!(result
            .clauses
            .iter()
            .all(|clause| !mentions_top(&serde_json::to_string(clause).expect("clause json"))));
        assert!(result
            .rbox
            .iter()
            .all(|row| !row.iter().any(|cell| mentions_top(cell))));
    }

    #[test]
    fn a_read_universal_role_keeps_the_exact_nominal_fence() {
        let _test_env = crate::test_env::write();
        let _environment_lock = lock_environment();
        // The builtin now also occurs in a class expression, so nothing is
        // elided and the conservative occurrence flag stays authoritative.
        let text = VACUOUS_TOP_ROLE_OBJECT_ABOX.replace(
            "SubClassOf(ObjectSomeValuesFrom(<urn:r> owl:Thing) <urn:D>)",
            // U as a sub-role makes `s` universal; the universal-role rewrite
            // encodes it through the nominal hub (`S ∘ S⁻ ⊑ s`).
            "SubObjectPropertyOf(owl:topObjectProperty <urn:s>)",
        );
        let result = with_ofn_to_clauses_requested_route(&text, Route::Auto, |result| result)
            .expect("read universal-role source");
        assert!(!result.profile.expressivity.universal_role);
        assert!(result.profile.expressivity.nominal);
        assert!(!result.profile.disjoint_union_abox_candidate);
        // Both automatic policies keep the input on a nominal-aware route: the
        // general policy's default is the certified nominal portfolio, whose
        // exact arm is the nominal CB calculus.
        assert!(
            result.route == Route::Nominals.as_str()
                || result.route == Route::CertifiedNominals.as_str(),
            "{}",
            result.route
        );
    }
}

/// Serialize tests that select routes through process-wide environment flags.
#[cfg(test)]
pub(crate) fn lock_test_environment() -> crate::test_env::EnvGuard {
    separable_abox_elision_tests::lock_environment()
}

#[cfg(test)]
pub(crate) fn with_ofn_to_clauses_requested_route<T>(
    text: &str,
    requested: crate::routing::Route,
    consume: impl FnOnce(FrontendResult) -> T,
) -> Result<T, parse::OutOfFragment> {
    let _guard = crate::routing::EnvironmentGuard::capture();
    ofn_to_clauses_requested(text, requested).map(consume)
}

#[cfg(test)]
pub(crate) fn with_ofn_to_clauses_for_classifier_route<T>(
    text: &str,
    requested: crate::routing::Route,
    consume: impl FnOnce(FrontendResult) -> T,
) -> Result<T, parse::OutOfFragment> {
    let _guard = crate::routing::EnvironmentGuard::capture();
    ofn_to_clauses_representation(text, requested, false, true).map(consume)
}

#[cfg(test)]
mod bottom_prepass_route_tests {
    use super::{route_needs_bottom_prepass, seed_missing_declarations};
    use crate::frontend::iri::IriRegistry;
    use crate::frontend::{bottom_prepass, clauses, data_abox, data_range, parse, rbox};
    use crate::json_io::JAtom;
    use crate::routing::Route;

    #[derive(Debug, PartialEq, Eq)]
    struct SideBytes {
        rbox: Vec<u8>,
        declared: Vec<u8>,
        empty_ranges: Vec<u8>,
        bottom: bottom_prepass::BottomPrepassResult,
        data_inconsistent: bool,
        data_redundant: bool,
        registry: Vec<u8>,
    }

    fn finish_side_scan<'a>(
        mut registry: IriRegistry,
        rbox_records: Vec<rbox::RboxRecord>,
        declared_raw: Vec<&'a str>,
        data_ranges: data_range::DataRanges,
        data_abox: data_abox::DataAbox<'a>,
        raw_roles: bottom_prepass::RawRoleConstraints,
        bottom: bottom_prepass::BottomPrepass,
    ) -> SideBytes {
        let declared: Vec<_> = declared_raw
            .into_iter()
            .map(|name| registry.short(name))
            .filter(|name| name != "owl:Thing" && name != "owl:Nothing")
            .collect();
        let bottom = bottom.certify(&raw_roles.resolve(&mut registry));
        let empty_ranges: Vec<_> = data_ranges
            .empty_range_constraints(&mut registry)
            .iter()
            .map(clauses::clause_to_json)
            .collect();
        let mut registry_entries: Vec<_> = registry
            .owned_entries()
            .map(|(name, iri)| (name.to_string(), iri.to_string()))
            .collect();
        registry_entries.sort_unstable();
        SideBytes {
            rbox: serde_json::to_vec(&rbox_records.iter().map(rbox::to_row).collect::<Vec<_>>())
                .unwrap(),
            declared: serde_json::to_vec(&declared).unwrap(),
            empty_ranges: serde_json::to_vec(&empty_ranges).unwrap(),
            bottom,
            data_inconsistent: data_abox.is_inconsistent(),
            data_redundant: data_abox.positive_assertions_redundant(),
            registry: serde_json::to_vec(&registry_entries).unwrap(),
        }
    }

    #[test]
    fn el_completion_does_not_build_the_general_bottom_certificate() {
        let _test_env = crate::test_env::write();
        assert!(!route_needs_bottom_prepass(Route::Elc));
        assert!(!route_needs_bottom_prepass(Route::ElcCert));
        assert!(route_needs_bottom_prepass(Route::ProductionAll));
        assert!(route_needs_bottom_prepass(Route::CbPlain16));
    }

    #[test]
    fn absent_declarations_are_seeded_once_in_source_order() {
        let _test_env = crate::test_env::write();
        let mut clauses = Vec::new();
        let declared = vec!["Z".to_string(), "A".to_string(), "Z".to_string()];
        seed_missing_declarations(&mut clauses, &declared);
        let seeded: Vec<&str> = clauses
            .iter()
            .filter_map(|clause| match (&clause.body[..], &clause.head[..]) {
                (
                    [JAtom::Concept { concept: body, .. }],
                    [JAtom::Concept { concept: head, .. }],
                ) if body == head => Some(body.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(seeded, vec!["Z", "A"]);
    }

    #[test]
    fn retained_side_observers_match_v025_second_pass_bytes() {
        let _test_env = crate::test_env::write();
        let text = "Ontology(\
            Declaration(Class(<http://decl.example#A>)) \
            Declaration(Class(<http://other.example#A>)) \
            SubClassOf(<http://decl.example#A> owl:Nothing) \
            ObjectPropertyDomain(<http://role.example#r> <http://decl.example#A>) \
            ObjectPropertyRange(ObjectInverseOf(<http://role.example#s>) ObjectUnionOf(<http://decl.example#A> <http://other.example#A>)) \
            DataPropertyRange(<http://data.example#p> DataOneOf(\"a\"^^xsd:string)) \
            DataPropertyRange(<http://data.example#p> DataOneOf(\"b\"^^xsd:string)) \
            DataPropertyAssertion(<http://data.example#p> <http://individual.example#i> \"a\"^^xsd:string))";

        let mut retained_registry = IriRegistry::new();
        let mut raw_rbox = rbox::RawRbox::default();
        let mut retained_declared = Vec::new();
        let mut retained_ranges = data_range::DataRanges::default();
        let mut retained_abox = data_abox::DataAbox::default();
        let retained_ontology =
            parse::parse_axioms_observed(&mut retained_registry, text, |node| {
                raw_rbox.observe(node);
                retained_ranges.observe(node);
                retained_abox.observe(node);
                if let Some(name) = parse::declared_class_node(node) {
                    retained_declared.push(name);
                }
            })
            .unwrap();
        let retained_bottom = bottom_prepass::BottomPrepass::from_ontology(&retained_ontology);
        let mut retained_roles = bottom_prepass::RawRoleConstraints::default();
        for node in raw_rbox.source_nodes() {
            retained_roles.observe(node);
        }
        let retained_records = raw_rbox.resolve(&mut retained_registry);
        let retained = finish_side_scan(
            retained_registry,
            retained_records,
            retained_declared,
            retained_ranges,
            retained_abox,
            retained_roles,
            retained_bottom,
        );

        let mut legacy_registry = IriRegistry::new();
        let legacy_ontology = parse::parse_axioms(&mut legacy_registry, text).unwrap();
        let legacy_bottom = bottom_prepass::BottomPrepass::from_ontology(&legacy_ontology);
        let mut legacy_records = Vec::new();
        let mut legacy_declared = Vec::new();
        let mut legacy_ranges = data_range::DataRanges::default();
        let mut legacy_abox = data_abox::DataAbox::default();
        let mut legacy_roles = bottom_prepass::RawRoleConstraints::default();
        parse::for_each_ontology_child(text, |node| {
            rbox::rbox_node(&mut legacy_registry, node, &mut legacy_records);
            legacy_ranges.observe(node);
            legacy_abox.observe(node);
            legacy_roles.observe(node);
            if let Some(name) = parse::declared_class_node(node) {
                legacy_declared.push(name);
            }
            Ok(())
        })
        .unwrap();
        let legacy = finish_side_scan(
            legacy_registry,
            legacy_records,
            legacy_declared,
            legacy_ranges,
            legacy_abox,
            legacy_roles,
            legacy_bottom,
        );

        assert_eq!(retained, legacy);
    }
}

/// Convert the ontology's parsed `DLSafeRule` axioms into the JSON rule channel
/// (`JRule`). The rule fragment has three tiers:
///
///   * FIRED — every atom is a `ClassAtom` over a *named* class, an
///     `ObjectPropertyAtom`, or a `SameIndividualAtom`. These reach the fast Ht
///     and fire (`cb_to_ht::build_rule_clause`); a body `SameAs` unifies its two
///     terms, a head `SameAs` derives an equality.
///   * DEFERRED — the rule additionally carries a `DifferentIndividualsAtom`. It
///     is carried through here but dropped at firing time (the fast Ht tracks no
///     node distinctness). Dropping a rule from the one-sided consistency
///     precheck is sound: a lost constraint can lose an inconsistency, never
///     invent one. This is why a Diff-bearing rule does NOT decline the route
///     (that would forfeit the fired rules that DO detect 2669/15516's clash).
///   * DECLINED — the rule has an atom the parser cannot represent at all
///     (`DataPropertyAtom` / `BuiltInAtom` / `DataRangeAtom`, i.e. a concrete
///     domain), or a `ClassAtom` over a complex class expression. The parser
///     omits that AST rule, so `parsed < source` here and the whole rule-aware
///     route is REJECTED rather than silently dropped: a datatype/built-in
///     obligation is not an approximable constraint, so KM declines (the honest
///     ORE 10860 decline: 4 of its 17 rules use SWRL built-ins).
fn collect_rules(
    ontology: &syntax::Ontology,
    source_rule_count: u64,
    certified_unsupported_rules: u64,
) -> Result<Vec<crate::json_io::JRule>, parse::OutOfFragment> {
    use crate::json_io::{JRule, JRuleAtom, JRuleTerm};
    use syntax::{Axiom, Concept, RuleAtom, RuleTerm};
    let term = |t: &RuleTerm| -> JRuleTerm {
        match t {
            RuleTerm::Var(n) => JRuleTerm::Var { name: n.clone() },
            RuleTerm::Ind(n) => JRuleTerm::Ind { name: n.clone() },
        }
    };
    // a rule atom is representable only if every ClassAtom is over a *named* class.
    let conv_atom = |a: &RuleAtom| -> Option<JRuleAtom> {
        Some(match a {
            RuleAtom::Class(Concept::Name(c), t) => JRuleAtom::Class {
                concept: c.clone(),
                term: term(t),
            },
            RuleAtom::Class(_, _) => return None, // complex class expression: drop the rule
            RuleAtom::Role(r, s, t) => JRuleAtom::Role {
                role: r.clone(),
                source: term(s),
                target: term(t),
            },
            RuleAtom::Same(l, r) => JRuleAtom::Same {
                left: term(l),
                right: term(r),
            },
            RuleAtom::Diff(l, r) => JRuleAtom::Diff {
                left: term(l),
                right: term(r),
            },
            RuleAtom::Data(..) | RuleAtom::Builtin(..) | RuleAtom::DataRange(..) => return None,
        })
    };
    let parsed_rule_count = ontology.rules().count() as u64 + ontology.duplicate_abox_axioms("DLSafeRule");
    if parsed_rule_count + certified_unsupported_rules != source_rule_count {
        let mut builtins = BTreeSet::new();
        for rule in ontology.datatype_rules() {
            if let Axiom::DataRule(body, head) = rule {
                for atom in body.iter().chain(head) {
                    if let RuleAtom::Builtin(iri, _) = atom {
                        builtins.insert(iri.as_str());
                    }
                }
            }
        }
        let detail = if builtins.is_empty() {
            String::new()
        } else {
            format!(
                " (built-in atom(s): {})",
                builtins.into_iter().collect::<Vec<_>>().join(", ")
            )
        };
        return Err(parse::OutOfFragment(format!(
            "DL-safe rules: parsed {parsed_rule_count} and certified {certified_unsupported_rules} of {source_rule_count}; an atom or head shape is unsupported{detail}"
        )));
    }
    let mut out = Vec::new();
    for ax in ontology.rules() {
        if let Axiom::Rule(body, head) = ax {
            let jb: Option<Vec<_>> = body.iter().map(&conv_atom).collect();
            let jh: Option<Vec<_>> = head.iter().map(&conv_atom).collect();
            let (Some(b), Some(h)) = (jb, jh) else {
                return Err(parse::OutOfFragment(
                    "DL-safe rule contains a complex class atom".to_string(),
                ));
            };
            out.push(JRule { body: b, head: h });
        }
    }
    Ok(out)
}

#[cfg(test)]
mod rule_contract_tests {
    use super::*;

    fn ontology(text: &str) -> syntax::Ontology {
        let mut registry = IriRegistry::new();
        parse::parse_axioms(&mut registry, text).expect("rule test ontology")
    }

    #[test]
    fn named_dl_safe_rule_is_fully_representable() {
        let _test_env = crate::test_env::write();
        let parsed = ontology(
            "Ontology(DLSafeRule(Body(ClassAtom(<A> Variable(<x>))) Head(ClassAtom(<B> Variable(<x>)))))",
        );
        assert_eq!(
            collect_rules(&parsed, 1, 0).expect("supported rule").len(),
            1
        );
    }

    #[test]
    fn rule_contract_rejects_dropped_and_complex_atoms() {
        let _test_env = crate::test_env::write();
        let dropped = ontology(
            "Ontology(DLSafeRule(Body(BuiltInAtom(<p> Variable(<x>))) Head(ClassAtom(<B> Variable(<x>)))))",
        );
        assert!(collect_rules(&dropped, 1, 0).is_err());

        let complex = ontology(
            "Ontology(DLSafeRule(Body(ClassAtom(ObjectIntersectionOf(<A> <B>) Variable(<x>))) Head(ClassAtom(<C> Variable(<x>)))))",
        );
        assert!(collect_rules(&complex, 1, 0).is_err());
    }

    #[test]
    fn same_individual_rule_is_representable() {
        let _test_env = crate::test_env::write();
        // SameIndividual is in the FIRED tier: the contract accepts it (it fires
        // downstream via variable identification / a derived equality).
        let parsed = ontology(
            "Ontology(DLSafeRule(Body(ClassAtom(<A> Variable(<x>)) SameIndividualAtom(Variable(<x>) Variable(<y>))) Head(ClassAtom(<B> Variable(<x>)))))",
        );
        let rules = collect_rules(&parsed, 1, 0).expect("SameAs rule accepted");
        assert_eq!(rules.len(), 1);
    }

    #[test]
    fn different_individuals_rule_does_not_decline_the_route() {
        let _test_env = crate::test_env::write();
        // DEFERRED tier: a Diff-bearing rule is carried through the contract (it
        // must NOT decline the route — that would forfeit the fired rules that
        // detect the 2669/15516 clash). It is dropped at firing time instead.
        let parsed = ontology(
            "Ontology(DLSafeRule(Body(ObjectPropertyAtom(<r> Variable(<x>) Variable(<y>)) DifferentIndividualsAtom(Variable(<x>) Variable(<y>))) Head(ClassAtom(<B> Variable(<x>)))))",
        );
        let rules = collect_rules(&parsed, 1, 0).expect("Diff rule carried, route not declined");
        assert_eq!(
            rules.len(),
            1,
            "the rule is represented (Diff dropped only at firing)"
        );

        // A mixed corpus (one fired + one deferred) is still accepted wholesale.
        let mixed = ontology(
            "Ontology(\
DLSafeRule(Body(ClassAtom(<A> Variable(<x>))) Head(ClassAtom(<B> Variable(<x>)))) \
DLSafeRule(Body(ObjectPropertyAtom(<r> Variable(<x>) Variable(<y>)) DifferentIndividualsAtom(Variable(<x>) Variable(<y>))) Head(ClassAtom(<C> Variable(<x>)))))",
        );
        assert_eq!(
            collect_rules(&mixed, 2, 0).expect("mixed accepted").len(),
            2
        );
    }

    #[test]
    fn builtin_bearing_corpus_declines_even_with_representable_rules() {
        let _test_env = crate::test_env::write();
        // Negative contract: one built-in rule beside representable rules still
        // declines the whole route. The retained datatype obligation is outside
        // the object-only partition, so uncovered source (2) still refuses.
        let parsed = ontology(
            "Ontology(\
DLSafeRule(Body(ClassAtom(<A> Variable(<x>))) Head(ClassAtom(<B> Variable(<x>)))) \
DLSafeRule(Body(BuiltInAtom(<gt> Variable(<x>) \"5\")) Head(ClassAtom(<C> Variable(<x>)))))",
        );
        assert!(
            collect_rules(&parsed, 2, 0).is_err(),
            "a concrete-domain built-in rule declines the route wholesale"
        );
    }
}

#[cfg(test)]
mod nominal_abox_contract_tests {
    use super::*;

    const PREFIX: &str = "Prefix(:=<http://example.org/>)\nOntology(";

    #[test]
    fn functional_data_projection_keeps_entailed_different_individuals() {
        let _test_env = crate::test_env::write();
        let result = ofn_to_clauses(
            "Ontology(Declaration(Class(<http://e#A>))
             ClassAssertion(<http://e#A> <http://e#a>)
             ClassAssertion(<http://e#A> <http://e#b>)
             FunctionalDataProperty(<http://e#p>)
             DataPropertyRange(<http://e#p> <http://www.w3.org/2001/XMLSchema#string>)
             DataPropertyAssertion(<http://e#p> <http://e#a> \"left\")
             DataPropertyAssertion(<http://e#p> <http://e#b> \"right\"))",
        )
        .unwrap();
        assert!(
            result.nominal_abox.complete,
            "{:?}",
            result.nominal_abox.unsupported
        );
        assert_eq!(
            result.nominal_abox.different,
            vec![("a".into(), "b".into())]
        );
    }

    #[test]
    fn nary_different_individuals_is_certified_as_exact_pairs() {
        let _test_env = crate::test_env::write();
        let result = ofn_to_clauses(&format!(
            "{PREFIX}\
             Declaration(Class(:A))\
             Declaration(Class(:OnlyA)) Declaration(Class(:OnlyB)) Declaration(Class(:OnlyC))\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\
             EquivalentClasses(:OnlyA ObjectOneOf(:a))\
             EquivalentClasses(:OnlyB ObjectOneOf(:b))\
             EquivalentClasses(:OnlyC ObjectOneOf(:c))\
             ClassAssertion(:A :a)\
             DifferentIndividuals(:a :b :c))"
        ))
        .expect("nominal ontology is parsed");
        let meta = result.nominal_abox;
        assert!(meta.complete, "coverage reasons: {:?}", meta.unsupported);
        assert_eq!(meta.individuals.len(), 3);
        assert_eq!(
            meta.different.len(),
            3,
            "three-way Different expands pairwise"
        );
        assert_eq!(
            meta.individuals
                .iter()
                .map(|entry| entry.assertions.len())
                .sum::<usize>(),
            1
        );
        assert!(meta
            .individuals
            .iter()
            .all(|entry| !entry.proxies.is_empty()));
    }

    #[test]
    fn object_abox_and_assertion_only_individuals_are_certified() {
        let _test_env = crate::test_env::write();
        let result = ofn_to_clauses(&format!(
            "{PREFIX}\
             Declaration(ObjectProperty(:r))\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\
             ObjectPropertyAssertion(:r :a :b))"
        ))
        .expect("object ABox is parsed");
        assert!(
            result.nominal_abox.complete,
            "coverage reasons: {:?}",
            result.nominal_abox.unsupported
        );
        assert_eq!(result.nominal_abox.role_assertions.len(), 1);

        let result = ofn_to_clauses(&format!(
            "{PREFIX}\
             Declaration(Class(:A)) Declaration(NamedIndividual(:a))\
             ClassAssertion(:A :a))"
        ))
        .expect("plain class assertion ontology is parsed");
        assert!(
            result.nominal_abox.complete,
            "coverage reasons: {:?}",
            result.nominal_abox.unsupported
        );
        assert_eq!(result.nominal_abox.individuals.len(), 1);
        assert_eq!(result.nominal_abox.individuals[0].assertions.len(), 1);
        assert_eq!(
            result.nominal_abox.individuals[0].assertion_markers.len(),
            1
        );
        assert!(!result.nominal_abox.individuals[0].proxies.is_empty());
    }

    #[test]
    fn identity_is_retained_while_data_fails_and_negative_object_roles_are_retained() {
        let _test_env = crate::test_env::write();
        let result = ofn_to_clauses(&format!(
            "{PREFIX}\
             Declaration(Class(:OnlyA)) Declaration(Class(:OnlyB))\
             Declaration(ObjectProperty(:r)) Declaration(DataProperty(:p))\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\
             EquivalentClasses(:OnlyA ObjectOneOf(:a))\
             EquivalentClasses(:OnlyB ObjectOneOf(:b))\
             SameIndividual(:a :b)\
             NegativeObjectPropertyAssertion(:r :a :b)\
             NegativeDataPropertyAssertion(:p :a \"x\"))"
        ))
        .expect("unsupported ABox constructs are still profiled");
        assert!(!result.nominal_abox.complete);
        assert_eq!(result.nominal_abox.same.len(), 1);
        assert!(result
            .nominal_abox
            .unsupported
            .iter()
            .any(|reason| reason.contains("data-property assertion")));
        assert_eq!(result.nominal_abox.negative_role_assertions.len(), 1);
    }

    #[test]
    fn typed_abox_preserves_class_roles_negatives_and_different() {
        let _test_env = crate::test_env::write();
        let result = ofn_to_clauses(&format!(
            "{PREFIX}\
             Declaration(Class(:A)) Declaration(Class(:B))\
             Declaration(ObjectProperty(:r))\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\
             ClassAssertion(ObjectIntersectionOf(:A :B) :a)\
             ObjectPropertyAssertion(:r :a :b)\
             NegativeObjectPropertyAssertion(:r :b :a)\
             DifferentIndividuals(:a :b))"
        ))
        .expect("typed object ABox parses");
        let meta = result.nominal_abox;
        assert!(meta.complete, "coverage reasons: {:?}", meta.unsupported);
        assert_eq!(meta.individuals.len(), 2);
        assert_eq!(meta.different.len(), 1);
        assert_eq!(meta.role_assertions.len(), 1);
        assert_eq!(meta.negative_role_assertions.len(), 1);
        let a = meta
            .individuals
            .iter()
            .find(|entry| entry.individual == "a")
            .unwrap();
        assert_eq!(a.assertions.len(), 1);
        assert_eq!(a.assertion_markers.len(), 1);
        assert!(!a.proxies.is_empty());
    }

    #[test]
    fn assertion_only_proxy_uses_normalizer_mapping_without_default_clause_injection() {
        let _test_env = crate::test_env::write();
        let mut registry = IriRegistry::new();
        let ontology = parse::parse_axioms(
            &mut registry,
            &format!(
                "{PREFIX}\
                 Declaration(Class(:A)) Declaration(Class(:__nom__a))\
                 Declaration(NamedIndividual(:a)) SubClassOf(:__nom__a :A)\
                 ClassAssertion(:A :a))"
            ),
        )
        .expect("collision probe parses");
        let (_tbox, _abox, hooks) = normalise::normalise(&ontology);
        assert!(
            hooks.nominal_to_individual.is_empty(),
            "assertion-only individuals must not change ordinary nominal preprocessing"
        );
        assert_eq!(
            hooks.abox_nominal_to_individual.get("__nom__a"),
            Some(&"a".to_string())
        );
        let generated = "__nom__a";
        let source_class = registry
            .owned_names()
            .into_iter()
            .find(|name| registry.full_iri(name) == "http://example.org/__nom__a")
            .expect("source generated-looking class retained");
        assert_ne!(generated, source_class);
        assert!(source_class.starts_with("km_src_"));
    }

    #[test]
    fn identity_and_redundant_positive_data_are_complete_while_unsupported_abox_fails_closed() {
        let _test_env = crate::test_env::write();
        let identity = ofn_to_clauses(&format!(
            "{PREFIX} Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) SameIndividual(:a :b))"
        ))
        .expect("identity ABox parses")
        .nominal_abox;
        assert!(identity.complete);
        assert_eq!(identity.same, vec![("a".into(), "b".into())]);

        let redundant_positive_data = ofn_to_clauses(&format!(
            "{PREFIX} Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a)) DataPropertyAssertion(:p :a \"x\"))"
        ))
        .expect("redundant positive data ABox parses")
        .nominal_abox;
        assert!(
            redundant_positive_data.complete,
            "the data-ABox certificate proves this unconstrained positive assertion redundant: {:?}",
            redundant_positive_data.unsupported
        );

        // `owl:bottomObjectProperty` assertions are now folded by `bottom_role::encode`
        // into `ClassAssertion(owl:Nothing :a)` + `ClassAssertion(owl:Thing :b)`, so the
        // nominal ABox representation is complete and sound.
        let bot_obj_assert = ofn_to_clauses(&format!(
            "{PREFIX} Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) ObjectPropertyAssertion(owl:bottomObjectProperty :a :b))"
        ))
        .expect("bottomObjectProperty assertion parses")
        .nominal_abox;
        assert!(
            bot_obj_assert.complete,
            "bottomObjectProperty assertion must fold cleanly: {:?}",
            bot_obj_assert.unsupported
        );

        for (source, expected) in [(
            format!(
                "{PREFIX} Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a)) NegativeDataPropertyAssertion(:p :a \"x\"))"
            ),
            "data-property assertion",
        )] {
            let meta = ofn_to_clauses(&source)
                .expect("unsupported ABox still parses for fail-closed metadata")
                .nominal_abox;
            assert!(!meta.complete, "unsupported ABox was certified: {source}");
            assert!(
                meta.unsupported.iter().any(|reason| reason.contains(expected)),
                "{expected}: {:?}",
                meta.unsupported
            );
        }
    }
}

pub mod numeric_source;
