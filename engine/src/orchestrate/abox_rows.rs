//! Entailed object property values and different individuals between named
//! individuals (W5b, `km classify --values`, `--different`).
//!
//! # Semantics
//!
//! For a consistent ontology `O`, named individuals `a`, `b` and a named
//! object property `r` of the source (not `owl:topObjectProperty` or
//! `owl:bottomObjectProperty`):
//!
//! * `VALUE r a b` iff `O ⊨ r(a, b)`;
//! * `DIFFERENT a b` iff `O ⊨ a ≠ b`, once per pair with `a < b`.
//!
//! # Mechanism
//!
//! The realization run's probes `P_a ≡ {a}` plus, for every property `r` and
//! individual `b`, a fresh class `V_rb ≡ ∃r.{b}` (`--values`) and, for every
//! individual `b`, `N_b ≡ ¬{b}` (`--different`). The extension only defines
//! fresh names, so it is conservative, and `O ⊨ r(a, b)` iff `{a} ⊑ ∃r.{b}`
//! iff `P_a ⊑ V_rb`, and `O ⊨ a ≠ b` iff `{a} ⊑ ¬{b}` iff `P_a ⊑ N_b`. All
//! pairs come from the one classification of the extended ontology that the
//! realization already needs, instead of one consistency test per pair.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::frontend::sexpr::Node;

use super::realize::{fresh_namespace_for, prefix_bindings, resolved_name, Realization};
use super::{Classification, OrchestrateError};

/// The rows of `--values` and `--different`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AboxRows {
    /// `[r, a, b]` rows, sorted; present iff `--values`.
    pub values: Option<Vec<[String; 3]>>,
    /// `[a, b]` rows with `a < b`, sorted; present iff `--different`.
    pub different: Option<Vec<[String; 2]>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Probe {
    Value(usize, usize),
    Not(usize),
}

/// The probe classes of one extension.
#[derive(Clone, Debug)]
pub struct AboxProbes {
    probes: BTreeMap<String, Probe>,
    roles: Vec<String>,
    individuals: Vec<String>,
    values: bool,
    different: bool,
}

impl AboxProbes {
    pub(super) fn is_probe(&self, name: &str) -> bool {
        self.probes.contains_key(name)
    }

    pub(super) fn probe_iris(&self) -> impl Iterator<Item = &str> {
        self.probes.keys().map(String::as_str)
    }
}

/// The probe axioms for `roles` and `individuals` (source spellings).
pub(super) fn extension(
    text: &str,
    roles: &[String],
    individuals: &[String],
    values: bool,
    different: bool,
) -> (String, AboxProbes) {
    let prefixes =
        prefix_bindings(text).unwrap_or_else(|_| crate::frontend::iri::standard_prefixes());
    let ns = fresh_namespace_for(text, "aboxrows");
    let mut out = String::new();
    let mut probes = BTreeMap::new();
    if values {
        let role_bound = (roles.len().saturating_mul(individuals.len()) >= 256)
            .then(|| crate::frontend::named_role_bound::NamedRoleBound::compute(text))
            .flatten();
        for (r, role) in roles.iter().enumerate() {
            let pub_role = resolved_name(role, &prefixes);
            if let Some(bound) = &role_bound {
                let has_self = bound.role_has_self_by_full_iri(&pub_role);
                if !has_self {
                    let targets = bound.reachable_targets_by_full_iri(&pub_role);
                    for (b, individual) in individuals.iter().enumerate() {
                        if !targets.contains(&resolved_name(individual, &prefixes)) {
                            continue;
                        }
                        let probe = format!("{ns}value{r}_{b}");
                        out.push_str(&format!(
                            "Declaration(Class(<{probe}>))\nEquivalentClasses(<{probe}> ObjectSomeValuesFrom({role} ObjectOneOf({individual})))\n"
                        ));
                        probes.insert(probe, Probe::Value(r, b));
                    }
                    continue;
                }
            }
            for (b, individual) in individuals.iter().enumerate() {
                let probe = format!("{ns}value{r}_{b}");
                out.push_str(&format!(
                    "Declaration(Class(<{probe}>))\nEquivalentClasses(<{probe}> ObjectSomeValuesFrom({role} ObjectOneOf({individual})))\n"
                ));
                probes.insert(probe, Probe::Value(r, b));
            }
        }
    }
    if different {
        for (b, individual) in individuals.iter().enumerate() {
            let probe = format!("{ns}not{b}");
            out.push_str(&format!(
                "Declaration(Class(<{probe}>))\nEquivalentClasses(<{probe}> ObjectComplementOf(ObjectOneOf({individual})))\n"
            ));
            probes.insert(probe, Probe::Not(b));
        }
    }
    let probes = AboxProbes {
        probes,
        roles: roles.iter().map(|r| resolved_name(r, &prefixes)).collect(),
        individuals: individuals
            .iter()
            .map(|a| resolved_name(a, &prefixes))
            .collect(),
        values,
        different,
    };
    (out, probes)
}

/// Remove the probes from the classification and read the rows off the
/// subsumptions `P_a ⊑ probe`. `individual_of` maps the realization probe
/// class of each individual to its public name.
pub(super) fn split(
    extended: &mut Classification,
    probes: &AboxProbes,
    individual_of: &BTreeMap<String, String>,
) -> Result<AboxRows, OrchestrateError> {
    let probe = |name: &str| probes.probes.get(name).copied();
    let unsatisfiable: Vec<Probe> = extended.unsatisfiable.iter().filter_map(|n| probe(n)).collect();
    extended.unsatisfiable.retain(|name| probe(name).is_none());
    let mut values = BTreeSet::new();
    let mut different = BTreeSet::new();
    extended.subsumptions.retain(|[low, high]| {
        let (low_probe, high_probe) = (probe(low), probe(high));
        if low_probe.is_none() && high_probe.is_none() {
            return true;
        }
        if let (Some(a), Some(p)) = (individual_of.get(low), high_probe) {
            match p {
                Probe::Value(r, b) => {
                    values.insert([probes.roles[r].clone(), a.clone(), probes.individuals[b].clone()]);
                }
                Probe::Not(b) => {
                    let b = &probes.individuals[b];
                    if a != b {
                        let (x, y) = if a < b { (a, b) } else { (b, a) };
                        different.insert([x.clone(), y.clone()]);
                    }
                }
            }
        }
        false
    });
    if extended.consistent && unsatisfiable.iter().any(|p| matches!(p, Probe::Not(_))) {
        // `¬{b}` is unsatisfiable only when the domain is `{b}`; then no
        // other individual is different from `b`, and the rows above are
        // already right. Nothing to report.
    }
    Ok(AboxRows {
        values: probes.values.then(|| values.into_iter().collect()),
        different: probes.different.then(|| different.into_iter().collect()),
    })
}

/// Result of analyzing the exported consistency model for `--values` and
/// `--different`: deductively proved rows plus any undecided residual queries
/// that could not be refuted by a verified model or merged-pair saturation and
/// therefore go to the exact probe reduction.
#[derive(Clone, Debug, Default)]
pub(super) struct ModelAboxPlan {
    pub proved_values: BTreeSet<[String; 3]>,
    pub proved_different: BTreeSet<[String; 2]>,
    pub residual_value_targets: BTreeSet<(usize, usize)>,
    pub residual_value_sources: BTreeSet<usize>,
    pub residual_different_pairs: BTreeSet<(usize, usize)>,
}

/// Build the conservative probe extension for only the residual `(r, b)` value
/// targets and `(a, b)` different-individual pairs that were neither
/// constructively proved nor refuted by the model shortcut.
pub(super) fn residual_extension(
    text: &str,
    roles: &[String],
    individuals: &[String],
    values: bool,
    different: bool,
    plan: &ModelAboxPlan,
) -> (String, Vec<(String, String)>, AboxProbes) {
    let prefixes =
        prefix_bindings(text).unwrap_or_else(|_| crate::frontend::iri::standard_prefixes());
    let ind_ns = fresh_namespace_for(text, "realize");
    let ns = fresh_namespace_for(text, "aboxrows");
    let mut need_ind_probes: BTreeSet<usize> = BTreeSet::new();
    let mut need_not_probes: BTreeSet<usize> = BTreeSet::new();
    let mut kept_value_targets: Vec<(usize, usize)> = Vec::new();
    if values && !plan.residual_value_targets.is_empty() {
        let role_bound = (roles.len().saturating_mul(individuals.len()) >= 256)
            .then(|| crate::frontend::named_role_bound::NamedRoleBound::compute(text))
            .flatten();
        for &(r, b) in &plan.residual_value_targets {
            if let (Some(role), Some(ind)) = (roles.get(r), individuals.get(b)) {
                if let Some(bound) = &role_bound {
                    let pub_role = resolved_name(role, &prefixes);
                    if !bound.role_has_self_by_full_iri(&pub_role) {
                        let targets = bound.reachable_targets_by_full_iri(&pub_role);
                        if !targets.contains(&resolved_name(ind, &prefixes)) {
                            continue;
                        }
                    }
                }
                kept_value_targets.push((r, b));
            }
        }
    }
    if !kept_value_targets.is_empty() {
        need_ind_probes.extend(plan.residual_value_sources.iter().copied());
    }
    if different {
        for &(a, b) in &plan.residual_different_pairs {
            need_ind_probes.insert(a);
            need_not_probes.insert(b);
        }
    }
    let mut out = String::new();
    let mut ind_probes = Vec::with_capacity(need_ind_probes.len());
    for i in need_ind_probes {
        if let Some(ind) = individuals.get(i) {
            let probe = format!("{ind_ns}individual{i}");
            out.push_str(&format!(
                "Declaration(Class(<{probe}>))\nEquivalentClasses(<{probe}> ObjectOneOf({ind}))\n"
            ));
            ind_probes.push((probe, resolved_name(ind, &prefixes)));
        }
    }
    let mut probes = BTreeMap::new();
    for (r, b) in kept_value_targets {
        if let (Some(role), Some(ind)) = (roles.get(r), individuals.get(b)) {
            let probe = format!("{ns}value{r}_{b}");
            out.push_str(&format!(
                "Declaration(Class(<{probe}>))\nEquivalentClasses(<{probe}> ObjectSomeValuesFrom({role} ObjectOneOf({ind})))\n"
            ));
            probes.insert(probe, Probe::Value(r, b));
        }
    }
    if different {
        for b in need_not_probes {
            if let Some(ind) = individuals.get(b) {
                let probe = format!("{ns}not{b}");
                out.push_str(&format!(
                    "Declaration(Class(<{probe}>))\nEquivalentClasses(<{probe}> ObjectComplementOf(ObjectOneOf({ind})))\n"
                ));
                probes.insert(probe, Probe::Not(b));
            }
        }
    }
    let abox_probes = AboxProbes {
        probes,
        roles: roles.iter().map(|r| resolved_name(r, &prefixes)).collect(),
        individuals: individuals
            .iter()
            .map(|a| resolved_name(a, &prefixes))
            .collect(),
        values,
        different,
    };
    (out, ind_probes, abox_probes)
}

#[allow(clippy::too_many_arguments)]
/// Guard bound on the rounds of `saturate_horn_in_place`; reaching it
/// declines the model plan instead of using a partly saturated model.
const HORN_SATURATION_MAX_ROUNDS: usize = 100_000;
/// Guard bound on the steps of one quotient-graph merge test; reaching it
/// makes the pair `Undecided` (exact residual probe).
const GRAPH_MERGE_MAX_STEPS: usize = 32;

pub(super) fn from_exported_model(
    text: &str,
    roles: &[String],
    individuals: &[String],
    values_requested: bool,
    different_requested: bool,
    classification: &Classification,
    realization: &Realization,
    raw: &super::model_export::RawModel,
    meta: &super::frontend_run::Meta,
) -> Option<ModelAboxPlan> {
    if !classification.consistent {
        return Some(ModelAboxPlan::default());
    }
    let bound_disabled = crate::frontend::named_role_bound::NamedRoleBound::bound_disabled();
    if bound_disabled && !different_requested {
        return None;
    }
    if !matches!(raw.route, "el-canonical" | "cb-horn" | "ht-bridge") {
        return None;
    }
    if raw.partial_reason.is_some() && raw.route != "ht-bridge" {
        return None;
    }
    if crate::frontend::sexpr::has_any_keyword_call(text, &["DLSafeRule", "HasKey"]) {
        return None;
    }

    const OWL_THING_IRI: &str = crate::frontend::iri::OWL_THING_IRI;
    const OWL_NOTHING_IRI: &str = crate::frontend::iri::OWL_NOTHING_IRI;

    let prefixes = prefix_bindings(text).ok()?;
    let expand_tok = |token: &str| -> String { resolved_name(token, &prefixes) };

    let mut pub_ind_to_idx: HashMap<String, usize> = HashMap::new();
    let mut pub_individuals: Vec<String> = Vec::with_capacity(individuals.len());
    for (idx, tok) in individuals.iter().enumerate() {
        let abs_ind = resolved_name(tok, &prefixes);
        pub_ind_to_idx.insert(abs_ind.clone(), idx);
        pub_individuals.push(abs_ind);
    }
    // Separate source-token individual resolution from internal-short-name
    // resolution so a full IRI such as `<urn:x_b>` can never collide with a
    // prefixed name `urn:x_b` or an internal short name.
    let resolve_source_ind = |tok: &str| -> Option<String> {
        let abs = resolved_name(tok, &prefixes);
        pub_ind_to_idx.contains_key(&abs).then_some(abs)
    };
    let resolve_meta_ind = |name: &str| -> Option<String> {
        if let Some(abs) = meta.iri_map.get(name) {
            return pub_ind_to_idx.contains_key(abs).then(|| abs.clone());
        }
        pub_ind_to_idx.contains_key(name).then(|| name.to_string())
    };
    let resolve_abs_ind = |abs: &str| -> Option<String> {
        pub_ind_to_idx.contains_key(abs).then(|| abs.to_string())
    };

    let mut pub_role_to_idx: HashMap<String, usize> = HashMap::new();
    for (idx, tok) in roles.iter().enumerate() {
        let abs_r = resolved_name(tok, &prefixes);
        pub_role_to_idx.insert(abs_r, idx);
    }
    let mut full_to_short: HashMap<&str, &str> = HashMap::with_capacity(meta.iri_map.len());
    for (short, full) in &meta.iri_map {
        full_to_short.entry(full.as_str()).or_insert(short.as_str());
    }
    // Map a source role token to its internal `meta` short name (without
    // mixing source tokens and already-resolved absolute IRIs).
    let resolve_role_short = |tok: &str| -> String {
        let abs = resolved_name(tok, &prefixes);
        full_to_short
            .get(abs.as_str())
            .map(|&short| short.to_string())
            .unwrap_or(abs)
    };
    // Map an already-resolved absolute role IRI (from `iri_map` or
    // `closed_data_assertions`) to its internal `meta` short name without
    // prefix re-expansion.
    let resolve_abs_role_short = |abs: &str| -> String {
        full_to_short
            .get(abs)
            .map(|&short| short.to_string())
            .unwrap_or_else(|| abs.to_string())
    };
    // Map an internal `meta` short role name back to its exact absolute role IRI
    // if it belongs to `roles`.
    let resolve_internal_role_pub = |short: &str| -> Option<String> {
        let abs = meta.iri_map.get(short).map(String::as_str).unwrap_or(short);
        pub_role_to_idx.contains_key(abs).then(|| abs.to_string())
    };
    let resolve_class_iri = |tok: &str| -> String { resolved_name(tok, &prefixes) };

    let mut one_refl: HashSet<(usize, String, usize)> = HashSet::new();
    let _ = crate::engine::close_edges_under_rbox_rows(&meta.rbox, 1, &mut one_refl);
    let refl_roles: Vec<String> = one_refl.into_iter().map(|(_, r, _)| r).collect();

    let reconstructed = raw.abox_elided || raw.route == "el-canonical";
    let use_base = !reconstructed && raw.route == "ht-bridge" && !raw.base_labels.is_empty();
    // Blocked-node pairs in the exact element-index coordinate space of `labels`
    // and `edge_set`:
    // - `reconstructed`: freshly built `0..n_same_components` has no TBox
    //   blocked nodes; indexing `raw.blocked` here would mix index spaces.
    // - `use_base`: pre-prune `raw.base_labels` / `raw.base_edges` coordinates
    //   (`raw.base_blocked`, snapshotted alongside `base_labels` in `bridge.rs`).
    // - otherwise: post-prune `raw.labels` / `raw.edges` coordinates (`raw.blocked`).
    let active_blocked: &[(usize, usize)] = if reconstructed {
        &[]
    } else if use_base {
        &raw.base_blocked
    } else {
        &raw.blocked
    };
    let mut labels: Vec<Vec<String>>;
    let mut edge_set: HashSet<(usize, String, usize)>;
    let mut elem_inds: Vec<Vec<String>>;
    let mut ind_to_elem: HashMap<String, usize> = HashMap::new();
    // Individuals the exported model does not contain (stand-in elements).
    let mut stand_ins: HashSet<String> = HashSet::new();

    if reconstructed {
        let mut init_same: Vec<(String, String)> = Vec::new();
        for [a, b] in &realization.same {
            init_same.push((a.clone(), b.clone()));
        }
        if crate::frontend::sexpr::has_keyword_call(text, "SameIndividual") {
            let _ = crate::frontend::parse::for_each_ontology_child(text, |node| {
                let Node::List(head, args) = node else {
                    return Ok(());
                };
                if *head == "SameIndividual" {
                    let inds: Vec<String> = args
                        .iter()
                        .filter(|a| a.head() != Some("Annotation"))
                        .filter_map(|n| n.as_atom())
                        .filter_map(resolve_source_ind)
                        .collect();
                    for w in inds.windows(2) {
                        init_same.push((w[0].clone(), w[1].clone()));
                    }
                }
                Ok(())
            });
        }
        let mut s_adj: HashMap<&str, Vec<&str>> = HashMap::new();
        for (a, b) in &init_same {
            s_adj.entry(a.as_str()).or_default().push(b.as_str());
            s_adj.entry(b.as_str()).or_default().push(a.as_str());
        }
        labels = Vec::new();
        edge_set = HashSet::new();
        elem_inds = Vec::new();
        for pub_ind in &pub_individuals {
            if ind_to_elem.contains_key(pub_ind) {
                continue;
            }
            let mut comp: Vec<String> = Vec::new();
            let mut stack = vec![pub_ind.as_str()];
            let u_new = labels.len();
            while let Some(cur) = stack.pop() {
                if !ind_to_elem.contains_key(cur) {
                    ind_to_elem.insert(cur.to_string(), u_new);
                    comp.push(cur.to_string());
                    if let Some(nbrs) = s_adj.get(cur) {
                        stack.extend(nbrs.iter().copied());
                    }
                }
            }
            comp.sort();
            comp.dedup();
            let lbl: Vec<String> = comp.iter().map(|i| format!("__nom__{i}")).collect();
            labels.push(lbl);
            elem_inds.push(comp);
            for r in &refl_roles {
                edge_set.insert((u_new, r.clone(), u_new));
            }
        }
    } else {
        labels = if use_base {
            raw.base_labels.clone()
        } else {
            raw.labels.clone()
        };
        edge_set = if use_base {
            raw.base_edges.iter().cloned().collect()
        } else {
            raw.edges.iter().cloned().collect()
        };
        elem_inds = vec![Vec::new(); labels.len()];
        for (u, lbl) in labels.iter().enumerate() {
            // `raw.contexts` is indexed by `raw.labels`, not `raw.base_labels`;
            // reading `raw.contexts[u]` when `use_base == true` injects another
            // element's context onto `u` and creates spurious duplicate nominals
            // (BLOCKER-1: ore_ont_6934).
            let ctx_item = (!use_base).then(|| raw.contexts.get(u)).flatten();
            for item in lbl.iter().chain(ctx_item) {
                if let Some(rest) = item.strip_prefix("__nom__") {
                    if let Some(pub_ind) = resolve_meta_ind(rest) {
                        if let Some(&prev) = ind_to_elem.get(&pub_ind) {
                            if prev != u {
                                return None;
                            }
                        } else {
                            ind_to_elem.insert(pub_ind.clone(), u);
                        }
                        if !elem_inds[u].contains(&pub_ind) {
                            elem_inds[u].push(pub_ind);
                        }
                    }
                }
            }
            elem_inds[u].sort();
            elem_inds[u].dedup();
        }
        for pub_ind in &pub_individuals {
            if !ind_to_elem.contains_key(pub_ind) {
                let u_new = labels.len();
                stand_ins.insert(pub_ind.clone());
                labels.push(vec![format!("__nom__{pub_ind}")]);
                elem_inds.push(vec![pub_ind.clone()]);
                ind_to_elem.insert(pub_ind.clone(), u_new);
                for r in &refl_roles {
                    edge_set.insert((u_new, r.clone(), u_new));
                }
            }
        }
    }

    let n_elems = labels.len();
    let model_len = if reconstructed {
        0
    } else if use_base {
        raw.base_labels.len()
    } else {
        raw.labels.len()
    };
    if active_blocked
        .iter()
        .any(|&(b, blk)| b >= model_len || blk >= model_len)
    {
        return None;
    }
    let mut elem_classes: Vec<HashSet<String>> = vec![HashSet::new(); n_elems];
    let mut entailed_elem_classes: Vec<HashSet<String>> = vec![HashSet::new(); n_elems];
    for u in 0..n_elems {
        for ind in &elem_inds[u] {
            let nom = format!("__nom__{ind}");
            elem_classes[u].insert(nom.clone());
            entailed_elem_classes[u].insert(nom);
        }
    }
    let synthetic_class_shorts: HashSet<&str> =
        meta.synthetic_classes.iter().map(String::as_str).collect();
    for (u, lbl) in labels.iter().enumerate() {
        for item in lbl {
            if item.starts_with("__") || item.starts_with("Q_") || synthetic_class_shorts.contains(item.as_str()) {
                continue;
            }
            let full = meta.iri_map.get(item).cloned().unwrap_or_else(|| item.clone());
            if !meta.synthetic.classes.contains(&full) && !full.starts_with("_:") {
                elem_classes[u].insert(full);
            }
        }
    }
    for [ind_pub, class_pub] in &realization.types {
        if let Some(&u) = ind_to_elem.get(ind_pub) {
            elem_classes[u].insert(class_pub.clone());
            entailed_elem_classes[u].insert(class_pub.clone());
        }
    }

    let mut same_pairs: Vec<(String, String)> = Vec::new();
    for [a, b] in &realization.same {
        same_pairs.push((a.clone(), b.clone()));
    }
    let mut diff_ind_groups: Vec<Vec<String>> = Vec::new();
    let mut disjoint_class_groups: Vec<Vec<String>> = Vec::new();
    let mut class_disjoint_inds: Vec<(String, String)> = Vec::new();
    let mut class_has_self: Vec<(Vec<String>, String)> = Vec::new();
    let mut source_role_assertions: Vec<(usize, String, usize)> = Vec::new();
    let mut neg_role_assertions: Vec<(String, usize, usize)> = Vec::new();
    let mut irrefl_roles: HashSet<String> = HashSet::new();
    let mut asym_roles: HashSet<String> = HashSet::new();
    // `(r1, r2, opposite)`: if `opposite` is false, `r1(x, y) ∧ r2(x, y) → ⊥`;
    // if `opposite` is true, `r1(x, y) ∧ r2(y, x) → ⊥`.
    let mut disjoint_role_pairs: HashSet<(String, String, bool)> = HashSet::new();
    let mut disjoint_role_groups: Vec<Vec<(String, bool)>> = Vec::new();
    fn insert_disjoint_role_pair(
        pairs: &mut HashSet<(String, String, bool)>,
        asym: &mut HashSet<String>,
        r1: String,
        inv1: bool,
        r2: String,
        inv2: bool,
    ) {
        let opposite = inv1 != inv2;
        if r1 == r2 {
            if opposite {
                asym.insert(r1);
            }
        } else if r1 <= r2 {
            pairs.insert((r1, r2, opposite));
        } else {
            pairs.insert((r2, r1, opposite));
        }
    }
    let mut func_obj_roles: HashSet<String> = HashSet::new();
    let mut inv_func_obj_roles: HashSet<String> = HashSet::new();
    let mut func_data_props: HashSet<String> = HashSet::new();
    let mut sub_data_props: HashMap<String, Vec<String>> = HashMap::new();
    let mut data_domains: Vec<(String, String)> = Vec::new();
    let mut source_data_assertions: Vec<(usize, String, String)> = Vec::new();
    // Individuals with a `NegativeDataPropertyAssertion`: no pair test reads
    // those assertions, so pairs with them go to the exact probes.
    let mut negative_data_elems: HashSet<usize> = HashSet::new();
    let mut elem_neg_classes: Vec<HashSet<String>> = vec![HashSet::new(); n_elems];

    fn collect_has_self_rhs<'a>(node: &'a Node<'a>, self_out: &mut Vec<&'a str>) {
        let Node::List(head, args) = node else { return };
        let plain: Vec<&Node<'a>> = args
            .iter()
            .filter(|a| a.head() != Some("Annotation"))
            .collect();
        match *head {
            "ObjectIntersectionOf" => {
                for op in plain {
                    collect_has_self_rhs(op, self_out);
                }
            }
            "ObjectHasSelf" if !plain.is_empty() => match plain[0] {
                Node::Atom(r) => self_out.push(r),
                Node::List("ObjectInverseOf", r_args) => {
                    if let Some(r) = r_args.first().and_then(Node::as_atom) {
                        self_out.push(r);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    // Data properties a TBox restriction reads. Merging an individual that
    // has an asserted value of such a property with another one can meet the
    // restriction (`C ⊑ ≤0 d.R` on one, `d(b, v)` with `v ∈ R` on the
    // other), which no pair test checks, so such individuals are restricted
    // below and their pairs go to the exact probes.
    fn collect_data_restricted(node: &Node<'_>, expand: &dyn Fn(&str) -> String, out: &mut HashSet<String>) {
        let Node::List(head, args) = node else { return };
        let atoms = |items: &[Node<'_>]| -> Vec<String> {
            items.iter().filter_map(Node::as_atom).map(expand).collect()
        };
        match *head {
            "DataSomeValuesFrom" | "DataAllValuesFrom" | "DataHasValue" => {
                if let Some(p) = args.first().and_then(Node::as_atom) {
                    out.insert(expand(p));
                }
            }
            "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
                if let Some(p) = args.get(1).and_then(Node::as_atom) {
                    out.insert(expand(p));
                }
            }
            "DisjointDataProperties" => out.extend(atoms(args)),
            "HasKey" => {
                for group in args.iter().skip(1) {
                    if let Node::List(_, items) = group {
                        out.extend(atoms(items));
                    }
                }
            }
            _ => {}
        }
        for a in args {
            collect_data_restricted(a, expand, out);
        }
    }
    let mut data_restricted_props: HashSet<String> = HashSet::new();
    let mut has_nontaut_builtin_obj_prop = false;
    if crate::frontend::parse::for_each_ontology_child(text, |node| {
        if !has_nontaut_builtin_obj_prop
            && axiom_has_nontaut_builtin_prop(node, &expand_tok, false)
        {
            has_nontaut_builtin_obj_prop = true;
        }
        if !matches!(node.head(), Some("DataPropertyAssertion" | "NegativeDataPropertyAssertion" | "Declaration")) {
            collect_data_restricted(node, &|t: &str| expand_tok(t), &mut data_restricted_props);
        }
        let Node::List(head, args) = node else {
            return Ok(());
        };
        let plain: Vec<&Node<'_>> = args
            .iter()
            .filter(|a| a.head() != Some("Annotation"))
            .collect();
        match *head {
            "SameIndividual" => {
                let inds: Vec<String> = plain
                    .iter()
                    .filter_map(|n| n.as_atom())
                    .filter_map(resolve_source_ind)
                    .collect();
                for w in inds.windows(2) {
                    same_pairs.push((w[0].clone(), w[1].clone()));
                }
            }
            "DifferentIndividuals" => {
                let inds: Vec<String> = plain
                    .iter()
                    .filter_map(|n| n.as_atom())
                    .filter_map(resolve_source_ind)
                    .collect();
                if inds.len() >= 2 {
                    diff_ind_groups.push(inds);
                }
            }
            "DisjointClasses" | "DisjointUnion" => {
                let slice = if *head == "DisjointUnion" && !plain.is_empty() {
                    &plain[1..]
                } else {
                    &plain[..]
                };
                let mut named_group: Vec<String> = Vec::new();
                let mut one_ofs: Vec<Vec<String>> = Vec::new();
                for item in slice {
                    if let Some(c) = item.as_atom() {
                        named_group.push(resolve_class_iri(c));
                    } else if let Node::List("ObjectOneOf", inds) = item {
                        let group: Vec<String> = inds
                            .iter()
                            .filter_map(|n| n.as_atom())
                            .filter_map(resolve_source_ind)
                            .collect();
                        if !group.is_empty() {
                            one_ofs.push(group);
                        }
                    }
                }
                if named_group.len() >= 2 {
                    disjoint_class_groups.push(named_group.clone());
                }
                for c in &named_group {
                    for grp in &one_ofs {
                        for ind in grp {
                            class_disjoint_inds.push((c.clone(), ind.clone()));
                        }
                    }
                }
            }
            "SubClassOf" if plain.len() == 2 => {
                if let Some(lhs) = plain[0].as_atom() {
                    let lhs_iri = resolve_class_iri(lhs);
                    let mut selfs = Vec::new();
                    collect_has_self_rhs(plain[1], &mut selfs);
                    for r_tok in selfs {
                        class_has_self.push((vec![lhs_iri.clone()], resolve_role_short(r_tok)));
                    }
                    if let Node::List("ObjectComplementOf", inner) = plain[1] {
                        if let Some(rhs) = inner.first().and_then(Node::as_atom) {
                            disjoint_class_groups.push(vec![lhs_iri, resolve_class_iri(rhs)]);
                        } else if let Some(Node::List("ObjectOneOf", inds)) = inner.first() {
                            for n in inds {
                                if let Some(t) = n.as_atom() {
                                    if let Some(pub_ind) = resolve_source_ind(t) {
                                        class_disjoint_inds.push((lhs_iri.clone(), pub_ind));
                                    }
                                }
                            }
                        }
                    } else if let Node::List("DataMaxCardinality" | "DataExactCardinality", c_args) =
                        plain[1]
                    {
                        // Only an unqualified `<=1 p` / `=1 p` or one qualified
                        // by `rdfs:Literal` makes `p` globally functional; a
                        // qualified `<=1 p.D` (e.g. `xsd:integer`) allows
                        // multiple distinct values outside `D` (OLDER-1).
                        if c_args.len() >= 2
                            && c_args[0].as_atom() == Some("1")
                            && (c_args.len() == 2
                                || c_args.get(2).and_then(Node::as_atom).is_some_and(|f| {
                                    expand_tok(f) == RDFS_LITERAL_IRI
                                }))
                        {
                            if let Some(p) = c_args[1].as_atom() {
                                if lhs_iri == OWL_THING_IRI {
                                    func_data_props.insert(expand_tok(p));
                                }
                            }
                        }
                    } else if let Node::List(
                        "ObjectMaxCardinality" | "ObjectExactCardinality",
                        c_args,
                    ) = plain[1]
                    {
                        if c_args.len() >= 2 && c_args[0].as_atom() == Some("1") {
                            if c_args.len() == 2
                                || c_args.get(2).and_then(Node::as_atom).is_some_and(|f| {
                                    resolve_class_iri(f) == OWL_THING_IRI
                                })
                            {
                                if lhs_iri == OWL_THING_IRI {
                                    match &c_args[1] {
                                        Node::Atom(r) => {
                                            func_obj_roles.insert(resolve_role_short(r));
                                        }
                                        Node::List("ObjectInverseOf", r_args) => {
                                            if let Some(r) = r_args.first().and_then(Node::as_atom) {
                                                inv_func_obj_roles.insert(resolve_role_short(r));
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
                } else if let (Node::List("ObjectIntersectionOf", inter), Some(rhs)) =
                    (plain[0], plain[1].as_atom())
                {
                    if resolve_class_iri(rhs) == OWL_NOTHING_IRI && inter.len() == 2 {
                        if let (Some(c1), Some(c2)) = (inter[0].as_atom(), inter[1].as_atom()) {
                            disjoint_class_groups
                                .push(vec![resolve_class_iri(c1), resolve_class_iri(c2)]);
                        }
                    }
                }
            }
            "EquivalentClasses" if plain.len() >= 2 => {
                for i in 0..plain.len() {
                    for j in 0..plain.len() {
                        if i == j {
                            continue;
                        }
                        if let Some(lhs) = plain[i].as_atom() {
                            let lhs_iri = resolve_class_iri(lhs);
                            let mut selfs = Vec::new();
                            collect_has_self_rhs(plain[j], &mut selfs);
                            for r_tok in selfs {
                                class_has_self
                                    .push((vec![lhs_iri.clone()], resolve_role_short(r_tok)));
                            }
                            if let Node::List("ObjectComplementOf", inner) = plain[j] {
                                if let Some(rhs) = inner.first().and_then(Node::as_atom) {
                                    disjoint_class_groups
                                        .push(vec![lhs_iri, resolve_class_iri(rhs)]);
                                }
                            }
                        }
                    }
                }
            }
            "ClassAssertion" if plain.len() == 2 => {
                if let Some(ind_tok) = plain[1].as_atom() {
                    if let Some(&u) = resolve_source_ind(ind_tok)
                        .as_deref()
                        .and_then(|pub_i| ind_to_elem.get(pub_i))
                    {
                        if let Some(c_tok) = plain[0].as_atom() {
                            let c_iri = resolve_class_iri(c_tok);
                            elem_classes[u].insert(c_iri.clone());
                            entailed_elem_classes[u].insert(c_iri);
                        } else if let Node::List("ObjectComplementOf", inner) = plain[0] {
                            if let Some(c) = inner.first().and_then(Node::as_atom) {
                                elem_neg_classes[u].insert(resolve_class_iri(c));
                            }
                        }
                    }
                }
            }
            "ObjectPropertyAssertion" if plain.len() == 3 => {
                if let (Some(a_tok), Some(b_tok)) = (plain[1].as_atom(), plain[2].as_atom()) {
                    let ua = resolve_source_ind(a_tok)
                        .as_deref()
                        .and_then(|p| ind_to_elem.get(p))
                        .copied();
                    let ub = resolve_source_ind(b_tok)
                        .as_deref()
                        .and_then(|p| ind_to_elem.get(p))
                        .copied();
                    if let (Some(ua), Some(ub)) = (ua, ub) {
                        match plain[0] {
                            Node::Atom(r) => {
                                let rs = resolve_role_short(r);
                                edge_set.insert((ua, rs.clone(), ub));
                                source_role_assertions.push((ua, rs, ub));
                            }
                            Node::List("ObjectInverseOf", r_args) => {
                                if let Some(r) = r_args.first().and_then(Node::as_atom) {
                                    let rs = resolve_role_short(r);
                                    edge_set.insert((ub, rs.clone(), ua));
                                    source_role_assertions.push((ub, rs, ua));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            "NegativeObjectPropertyAssertion" if plain.len() == 3 => {
                if let (Some(a_tok), Some(b_tok)) = (plain[1].as_atom(), plain[2].as_atom()) {
                    let ua = resolve_source_ind(a_tok)
                        .as_deref()
                        .and_then(|p| ind_to_elem.get(p))
                        .copied();
                    let ub = resolve_source_ind(b_tok)
                        .as_deref()
                        .and_then(|p| ind_to_elem.get(p))
                        .copied();
                    if let (Some(ua), Some(ub)) = (ua, ub) {
                        match plain[0] {
                            Node::Atom(r) => {
                                neg_role_assertions.push((resolve_role_short(r), ua, ub));
                            }
                            Node::List("ObjectInverseOf", r_args) => {
                                if let Some(r) = r_args.first().and_then(Node::as_atom) {
                                    neg_role_assertions.push((resolve_role_short(r), ub, ua));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            "IrreflexiveObjectProperty" if !plain.is_empty() => match plain[0] {
                Node::Atom(r) => {
                    irrefl_roles.insert(resolve_role_short(r));
                }
                Node::List("ObjectInverseOf", r_args) => {
                    if let Some(r) = r_args.first().and_then(Node::as_atom) {
                        irrefl_roles.insert(resolve_role_short(r));
                    }
                }
                _ => {}
            },
            "AsymmetricObjectProperty" if !plain.is_empty() => match plain[0] {
                Node::Atom(r) => {
                    asym_roles.insert(resolve_role_short(r));
                }
                Node::List("ObjectInverseOf", r_args) => {
                    if let Some(r) = r_args.first().and_then(Node::as_atom) {
                        asym_roles.insert(resolve_role_short(r));
                    }
                }
                _ => {}
            },
            "DisjointObjectProperties" if plain.len() >= 2 => {
                let mut grp: Vec<(String, bool)> = Vec::new();
                let mut grp_seen: HashSet<(String, bool)> = HashSet::new();
                for n in &plain {
                    let entry = match n {
                        Node::Atom(r) => Some((resolve_role_short(r), false)),
                        Node::List("ObjectInverseOf", r_args) => r_args
                            .first()
                            .and_then(Node::as_atom)
                            .map(|r| (resolve_role_short(r), true)),
                        _ => None,
                    };
                    if let Some(pair) = entry {
                        if grp_seen.insert(pair.clone()) {
                            grp.push(pair);
                        }
                    }
                }
                if grp.len() <= 16 {
                    for i in 0..grp.len() {
                        for j in (i + 1)..grp.len() {
                            insert_disjoint_role_pair(
                                &mut disjoint_role_pairs,
                                &mut asym_roles,
                                grp[i].0.clone(),
                                grp[i].1,
                                grp[j].0.clone(),
                                grp[j].1,
                            );
                        }
                    }
                } else {
                    // Check if any role appears with both orientations (asymmetric).
                    let mut seen_role: HashMap<&str, bool> = HashMap::new();
                    for (r, inv) in &grp {
                        if let Some(&prev_inv) = seen_role.get(r.as_str()) {
                            if prev_inv != *inv {
                                asym_roles.insert(r.clone());
                            }
                        } else {
                            seen_role.insert(r.as_str(), *inv);
                        }
                    }
                    disjoint_role_groups.push(grp);
                }
            }
            "FunctionalObjectProperty" if !plain.is_empty() => {
                match plain[0] {
                    Node::Atom(r) => {
                        func_obj_roles.insert(resolve_role_short(r));
                    }
                    Node::List("ObjectInverseOf", r_args) => {
                        if let Some(r) = r_args.first().and_then(Node::as_atom) {
                            inv_func_obj_roles.insert(resolve_role_short(r));
                        }
                    }
                    _ => {}
                }
            }
            "InverseFunctionalObjectProperty" if !plain.is_empty() => {
                match plain[0] {
                    Node::Atom(r) => {
                        inv_func_obj_roles.insert(resolve_role_short(r));
                    }
                    Node::List("ObjectInverseOf", r_args) => {
                        if let Some(r) = r_args.first().and_then(Node::as_atom) {
                            func_obj_roles.insert(resolve_role_short(r));
                        }
                    }
                    _ => {}
                }
            }
            "FunctionalDataProperty" if !plain.is_empty() => {
                if let Some(p) = plain[0].as_atom() {
                    func_data_props.insert(expand_tok(p));
                }
            }
            "SubDataPropertyOf" if plain.len() == 2 => {
                if let (Some(sub), Some(sup)) = (plain[0].as_atom(), plain[1].as_atom()) {
                    sub_data_props
                        .entry(expand_tok(sub))
                        .or_default()
                        .push(expand_tok(sup));
                }
            }
            "EquivalentDataProperties" if plain.len() >= 2 => {
                let props: Vec<String> = plain
                    .iter()
                    .filter_map(|n| n.as_atom())
                    .map(&expand_tok)
                    .collect();
                for k in 0..props.len().saturating_sub(1) {
                    if props[k] != props[k + 1] {
                        sub_data_props
                            .entry(props[k].clone())
                            .or_default()
                            .push(props[k + 1].clone());
                        sub_data_props
                            .entry(props[k + 1].clone())
                            .or_default()
                            .push(props[k].clone());
                    }
                }
            }
            "DataPropertyDomain" if plain.len() == 2 => {
                if let (Some(p), Some(c)) = (plain[0].as_atom(), plain[1].as_atom()) {
                    data_domains.push((expand_tok(p), resolve_class_iri(c)));
                }
            }
            "NegativeDataPropertyAssertion" if plain.len() >= 3 => {
                if let Some(ind_tok) = plain[1].as_atom() {
                    if let Some(&u) = resolve_source_ind(ind_tok)
                        .as_deref()
                        .and_then(|p| ind_to_elem.get(p))
                    {
                        negative_data_elems.insert(u);
                    }
                }
            }
            "DataPropertyAssertion" if plain.len() >= 3 => {
                if let (Some(p_tok), Some(ind_tok)) = (plain[0].as_atom(), plain[1].as_atom()) {
                    if let Some(&u) = resolve_source_ind(ind_tok)
                        .as_deref()
                        .and_then(|p| ind_to_elem.get(p))
                    {
                        let lit_parts: Option<Vec<&str>> =
                            plain[2..].iter().map(|n| n.as_atom()).collect();
                        if let Some(parts) = lit_parts {
                            let raw_lit = parts.concat();
                            let lit = if let Some((lex, dt_tok)) = raw_lit.rsplit_once("^^") {
                                if let Some(abs_dt) =
                                    crate::frontend::iri::resolve_token(dt_tok, &prefixes)
                                {
                                    format!("{lex}^^<{abs_dt}>")
                                } else {
                                    raw_lit
                                }
                            } else {
                                raw_lit
                            };
                            source_data_assertions.push((u, expand_tok(p_tok), lit));
                        }
                    }
                }
            }
            _ => {}
        }
        Ok(())
    })
    .is_err()
    {
        return None;
    }

    let mut proved_edge_set: HashSet<(usize, String, usize)> = source_role_assertions
        .iter()
        .cloned()
        .collect();
    for u in 0..n_elems {
        for r in &refl_roles {
            proved_edge_set.insert((u, r.clone(), u));
        }
    }
    for (owner_iri, prop_iri, lit) in &raw.extra_values {
        if let Some(&u) = resolve_abs_ind(owner_iri)
            .as_deref()
            .and_then(|pub_i| ind_to_elem.get(pub_i))
        {
            source_data_assertions.push((u, prop_iri.clone(), lit.clone()));
        }
    }
    let mut closed_data_assertions: Vec<(usize, String, String)> = Vec::new();
    for (u, p, lit) in source_data_assertions {
        let mut stack = vec![p];
        let mut seen = HashSet::new();
        while let Some(cur) = stack.pop() {
            if seen.insert(cur.clone()) {
                for (dp, dc) in &data_domains {
                    if &cur == dp {
                        elem_classes[u].insert(dc.clone());
                        entailed_elem_classes[u].insert(dc.clone());
                    }
                }
                closed_data_assertions.push((u, cur.clone(), lit.clone()));
                if let Some(sups) = sub_data_props.get(&cur) {
                    stack.extend(sups.iter().cloned());
                }
            }
        }
    }

    // Close source and exported edges once under the RBox for the `--values`
    // fast path below (which requires no `ObjectHasValue`/`ObjectOneOf`/
    // `ObjectHasSelf` and reads only `proved_edge_set`/`edge_set`). Whenever
    // that fast path does not return early, `saturate_horn_in_place` closes
    // all domain/range, `ObjectHasValue`, `ObjectHasSelf`, and RBox rules to
    // full fixpoint.
    crate::engine::close_edges_under_rbox_rows(&meta.rbox, n_elems, &mut proved_edge_set).ok()?;
    crate::engine::close_edges_under_rbox_rows(&meta.rbox, n_elems, &mut edge_set).ok()?;

    // A reconstructed structure (elided ABox, or the EL canonical model whose
    // named part is rebuilt from the source) holds only the named individuals
    // and, later, a bounded number of Skolem witnesses. It is not a model, so
    // its named edges do not bound the entailed ones: composite roles (chains,
    // transitivity) also hold between named individuals through anonymous
    // elements, on a path that leaves `a` into its anonymous tree and returns
    // (`c1(a, a)` from `s1(a, x)`, `s3(x, a)` with `s1 ∘ s3 ⊑ c1`), possibly
    // composed with ABox edges. `ExcursionBound` adds those candidates to the
    // upper bound; the residual probes decide them.
    // Individuals that occur in no logical axiom (only in declarations or
    // annotations) are absent from the exported model, whose stand-in
    // elements carry no classes; their rows (for example `s(x, x)` from
    // `⊤ ⊑ ∃s.Self`, or an excursion loop) were lost. Such an individual is
    // interchangeable with a fresh one: without nominals or the universal
    // role it can only be related to itself, so its loops on every role go to
    // the residual probes; with them, the exact probe run decides everything.
    if !reconstructed
        && same_pairs
            .iter()
            .any(|(a, b)| ind_to_elem.get(a) != ind_to_elem.get(b))
    {
        return None;
    }
    let fresh_inds: Vec<usize> = if (values_requested && !bound_disabled) || !stand_ins.is_empty() {
        let mut mentioned: HashSet<String> = HashSet::new();
        if crate::frontend::parse::for_each_ontology_child(text, |node| {
            collect_individual_mentions_in_node(node, &resolve_source_ind, &mut mentioned);
            Ok(())
        })
        .is_err()
        {
            return None;
        }
        // A mentioned individual missing from the model has no reliable
        // edges or classes: let the exact probes answer.
        if stand_ins.iter().any(|p| mentioned.contains(p)) {
            return None;
        }
        if values_requested && !bound_disabled {
            // Only unmaterialized individuals (in a reconstructed model or in
            // `stand_ins`) lack TBox facts from `raw.labels`; an unmentioned
            // punned individual that `raw.labels` already materialized satisfies
            // every TBox axiom in `edge_set` (MIAPA). And when every TBox axiom
            // holds at a fresh empty bare element, unmentioned individuals can
            // have no entailed VALUE rows at all (OCCO, FNS-H), while tautology
            // axioms (`A ⊔ ¬A ⊑ ∃r.{a}`, `⊤ ⊑ ∃r.Self`, `⊤ ⊑ {a, b}`,
            // `ReflexiveObjectProperty`) still keep `fresh_inds` (OLDER-3).
            let cands: Vec<usize> = pub_individuals
                .iter()
                .enumerate()
                .filter(|(_, p)| {
                    (reconstructed || stand_ins.contains(*p)) && !mentioned.contains(*p)
                })
                .map(|(i, _)| i)
                .collect();
            if !cands.is_empty() && empty_bare_element_is_model_safe(text, &expand_tok) {
                Vec::new()
            } else {
                cands
            }
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    };
    // The TBox facts a fresh individual can have: loops on `HasSelf`,
    // reflexive and excursion roles, and with nominals edges to and from any
    // individual. `None` (anonymous individuals in assertions, a
    // non-tautological use of `owl:topObjectProperty` or
    // `owl:bottomObjectProperty`, a fenced chain) falls back to the exact
    // probe run.
    let fresh_spec = if fresh_inds.is_empty() {
        None
    } else {
        Some(ExcursionSpec::collect(
            text,
            &meta.rbox,
            &|tok: &str| resolve_role_short(tok),
            &expand_tok,
        )?)
    };
    let excursion_spec = if reconstructed && values_requested && !bound_disabled {
        Some(ExcursionSpec::collect(
            text,
            &meta.rbox,
            &|tok: &str| resolve_role_short(tok),
            &expand_tok,
        )?)
    } else {
        None
    };
    let excursion_ok = match &excursion_spec {
        Some(spec) => ExcursionBound::compute(spec, &meta.rbox, n_elems, &edge_set).all_proved(&proved_edge_set),
        None => true,
    };

    // Fast path for `--values` without `--different`: when the ontology has no
    // `ObjectHasValue`, `ObjectOneOf`, or `ObjectHasSelf` constructs that could
    // derive new role edges between named individuals during clause saturation,
    // no model element merges individuals whose equality is unproved, and every
    // named-individual edge in `edge_set` and every anonymous-excursion
    // candidate is already in `proved_edge_set`, `proved_edge_set` and
    // `edge_set` are already final on `0..n_elems`.
    let has_elided_func_hazard = reconstructed && {
        if crate::frontend::sexpr::has_any_keyword_call(
            text,
            &["ObjectMaxCardinality", "ObjectExactCardinality", "ObjectMinCardinality"],
        ) {
            true
        } else if func_obj_roles.is_empty() && inv_func_obj_roles.is_empty() {
            false
        } else if n_elems <= 256 {
            true
        } else {
            let mut seen_src: HashMap<(usize, &str), usize> = HashMap::new();
            let mut seen_dst: HashMap<(&str, usize), usize> = HashMap::new();
            let mut collision = false;
            for (u, r, v) in &edge_set {
                if *u >= n_elems || *v >= n_elems {
                    continue;
                }
                if func_obj_roles.contains(r.as_str()) {
                    if let Some(&prev_v) = seen_src.get(&(*u, r.as_str())) {
                        if prev_v != *v {
                            collision = true;
                            break;
                        }
                    } else {
                        seen_src.insert((*u, r.as_str()), *v);
                    }
                }
                if inv_func_obj_roles.contains(r.as_str()) {
                    if let Some(&prev_u) = seen_dst.get(&(r.as_str(), *v)) {
                        if prev_u != *u {
                            collision = true;
                            break;
                        }
                    } else {
                        seen_dst.insert((r.as_str(), *v), *u);
                    }
                }
            }
            collision
        }
    };
    let has_fenced_rbox = meta.rbox.iter().any(|row| {
        if row.first().map(String::as_str) != Some("fenced") {
            return false;
        }
        match row.get(1).map(String::as_str) {
            Some(
                "reflexivity"
                | "reflexive"
                | "symmetric-role"
                | "irreflexivity"
                | "complex-domain"
                | "complex-range"
                | "inverse-functional"
                | "role-constraint",
            ) => false,
            Some("inverse-role") => !row
                .get(2)
                .is_some_and(|d| d.starts_with("domain of ") || d.starts_with("range of ")),
            _ => true,
        }
    });
    // Exact `--values` fast path (`!different_requested`):
    // - When `reconstructed`: requires no `ObjectHasValue`/`ObjectOneOf`/`ObjectHasSelf`,
    //   no elided-functionality hazard, `excursion_ok`, `fresh_inds.is_empty()`, and
    //   every edge in `edge_set` already in `proved_edge_set`.
    // - When `!reconstructed` (genuine exported model `M`): requires
    //   `active_blocked.is_empty()` (no unravelling of any kind — `M` itself is a
    //   complete finite RBox-closed model of `O`), no non-tautological builtin object
    //   property, no fenced role-chain, no `ObjectHasValue`/`ObjectHasSelf`,
    //   `fresh_inds.is_empty()`, every named-to-named edge in `edge_set` already in
    //   `proved_edge_set`, and no unproved element merge touching any named edge.
    //   Soundness: emitted rows come solely from `proved_edge_set` over proved
    //   `same_comp` classes. Completeness: any entailed `r(a, b)` must hold in the
    //   finite model `M`, hence lies in `edge_set` and therefore in `proved_edge_set`.
    //   Whenever `active_blocked` is non-empty on `!reconstructed`, we decline the
    //   fast path and fall through to `saturate_horn_in_place` + exact blocked-
    //   component unravelling isolation below (a53 BLOCKER-01 & BLOCKER-02).
    let fast_val_kws: &[&str] = if reconstructed {
        &["ObjectHasValue", "ObjectOneOf", "ObjectHasSelf"]
    } else {
        &["ObjectHasValue", "ObjectHasSelf"]
    };
    #[cfg(debug_assertions)]
    let mut debug_fast_values_plan: Option<ModelAboxPlan> = None;
    if !different_requested
        && !has_elided_func_hazard
        && !has_nontaut_builtin_obj_prop
        && !has_fenced_rbox
        && (reconstructed || active_blocked.is_empty())
        && !crate::frontend::sexpr::has_any_keyword_call(text, fast_val_kws)
        && edge_set.iter().all(|e| {
            if reconstructed {
                e.0 >= n_elems || e.2 >= n_elems || proved_edge_set.contains(e)
            } else {
                e.0 >= n_elems
                    || e.2 >= n_elems
                    || elem_inds[e.0].is_empty()
                    || elem_inds[e.2].is_empty()
                    || proved_edge_set.contains(e)
            }
        })
        && excursion_ok
        && fresh_inds.is_empty()
    {
        let mut same_adj: HashMap<&str, Vec<&str>> = HashMap::new();
        for (a, b) in &same_pairs {
            same_adj.entry(a.as_str()).or_default().push(b.as_str());
            same_adj.entry(b.as_str()).or_default().push(a.as_str());
        }
        let mut same_comp: HashMap<&str, usize> = HashMap::new();
        let mut cid = 0usize;
        for ind in &pub_individuals {
            if same_comp.contains_key(ind.as_str()) {
                continue;
            }
            cid += 1;
            let mut stack = vec![ind.as_str()];
            while let Some(cur) = stack.pop() {
                if same_comp.insert(cur, cid).is_none() {
                    if let Some(nbrs) = same_adj.get(cur) {
                        stack.extend(nbrs.iter().copied());
                    }
                }
            }
        }
        // If any named role edge touches an exported model element that merges
        // individuals whose equality is not proved in `same_comp` (e.g.,
        // functional/inverse-functional merge without `--realize`, or a
        // non-entailed disjunctive / max-cardinality choice), do not take the
        // fast path: emitting `elem_inds[u] x elem_inds[v]` would be unsound on
        // unproved merges, while skipping `a != b` on `u == v` without residual
        // probes is incomplete. An unproved merge on an element with NO named
        // edges in `edge_set`/`proved_edge_set` (e.g., `FNS-H` `ObjectOneOf`
        // disjunctions) cannot produce or hide any entailed `--values` row.
        let unproved_merged_elem = |u: usize| -> bool {
            elem_inds[u].len() > 1 && {
                let c0 = same_comp.get(elem_inds[u][0].as_str());
                elem_inds[u][1..]
                    .iter()
                    .any(|ind| same_comp.get(ind.as_str()) != c0)
            }
        };
        let has_unproved_edge_merge = edge_set
            .iter()
            .chain(proved_edge_set.iter())
            .any(|&(u, _, v)| {
                u < n_elems
                    && v < n_elems
                    && !elem_inds[u].is_empty()
                    && !elem_inds[v].is_empty()
                    && (unproved_merged_elem(u) || unproved_merged_elem(v))
            });
        if !has_unproved_edge_merge {
            let mut plan = ModelAboxPlan::default();
            if values_requested {
                for (u, r, v) in &proved_edge_set {
                    if *u >= n_elems || *v >= n_elems {
                        continue;
                    }
                    let Some(pub_r) = resolve_internal_role_pub(r) else {
                        continue;
                    };
                    for a in &elem_inds[*u] {
                        for b in &elem_inds[*v] {
                            plan.proved_values
                                .insert([pub_r.clone(), a.clone(), b.clone()]);
                        }
                    }
                }
            }
            #[cfg(not(debug_assertions))]
            return Some(plan);
            #[cfg(debug_assertions)]
            {
                if n_elems <= 512 {
                    debug_fast_values_plan = Some(plan);
                } else {
                    return Some(plan);
                }
            }
        }
    }

    let mut subs_map: HashMap<String, Vec<String>> = HashMap::new();
    for [sub, sup] in &classification.subsumptions {
        if !meta.synthetic.classes.contains(sub.as_str())
            && !meta.synthetic.classes.contains(sup.as_str())
        {
            subs_map.entry(sub.clone()).or_default().push(sup.clone());
        }
    }
    let close_elem_classes = |classes: &mut [HashSet<String>]| {
        for set in classes.iter_mut() {
            let mut stack: Vec<String> = set.iter().cloned().collect();
            while let Some(c) = stack.pop() {
                if let Some(sups) = subs_map.get(&c) {
                    for sup in sups {
                        if set.insert(sup.clone()) {
                            stack.push(sup.clone());
                        }
                    }
                }
            }
        }
    };

    // Parse normalized DL-clauses of `text` to run Horn saturation on merged
    // individual pairs `M_0 / (u = v)`.
    let f_res = {
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
        std::env::set_var("KM_NO_FAST_SEPARABLE_ABOX_PARSE", "1");
        std::env::set_var("KM_NOMINALS", "1");
        std::env::set_var("KM_CARDS", "1");
        std::env::set_var("KM_DATATYPES", "1");
        std::env::set_var("KM_ROUTE", "auto");
        crate::frontend::ofn_to_clauses_for_classifier(text).ok()?
    };
    if f_res.abox_inconsistent || !f_res.rules.is_empty() {
        return None;
    }

    let canon_concept = |c: &str| -> String {
        // Resolve registered user symbols FIRST so a user class with full IRI
        // `<owl:Thing>` (internal short name `km_src_owl:Thing`, iri_map value
        // `"owl:Thing"`) is never conflated with builtin `OWL_THING_IRI`.
        if let Some(abs) = f_res.iri_map.get(c).or_else(|| meta.iri_map.get(c)) {
            return abs.clone();
        }
        if matches!(c, "owl:Thing" | "Thing" | "⊤" | OWL_THING_IRI) {
            return OWL_THING_IRI.to_string();
        }
        if matches!(c, "owl:Nothing" | "Nothing" | "⊥" | OWL_NOTHING_IRI) {
            return OWL_NOTHING_IRI.to_string();
        }
        if let Some(rest) = c.strip_prefix("__nom__") {
            let abs = f_res
                .iri_map
                .get(rest)
                .or_else(|| meta.iri_map.get(rest))
                .map(String::as_str)
                .unwrap_or(rest);
            return format!("__nom__{abs}");
        }
        c.to_string()
    };
    let canon_role = |r: &str| -> (String, bool) {
        if let Some(base) = r.strip_prefix("__inv__") {
            let full = f_res
                .iri_map
                .get(base)
                .or_else(|| meta.iri_map.get(base))
                .map(String::as_str)
                .unwrap_or(base);
            (resolve_abs_role_short(full), true)
        } else {
            let full = f_res
                .iri_map
                .get(r)
                .or_else(|| meta.iri_map.get(r))
                .map(String::as_str)
                .unwrap_or(r);
            (resolve_abs_role_short(full), false)
        }
    };
    let resolve_ind_elem = |ind_name: &str| -> Option<usize> {
        let abs = f_res
            .iri_map
            .get(ind_name)
            .or_else(|| meta.iri_map.get(ind_name))
            .map(String::as_str)
            .unwrap_or(ind_name);
        ind_to_elem.get(abs).copied()
    };

    #[derive(Clone, Debug)]
    struct ConceptClauseRule {
        body: Vec<String>,
        heads: Vec<String>,
        nom_merge: Option<usize>,
    }
    #[derive(Clone, Debug)]
    enum RoleHeadAction {
        Clash,
        AddX(String),
        AddY(String),
        AddRole(String, bool),
        MergeXY,
        MergeXElem(usize),
        MergeYElem(usize),
        Disj(Vec<(bool, String)>),
    }
    #[derive(Clone, Debug)]
    struct RoleClauseRule {
        role: String,
        self_only: bool,
        body_x: Vec<String>,
        body_y: Vec<String>,
        action: RoleHeadAction,
    }
    #[derive(Clone, Debug)]
    struct HasValueClauseRule {
        body: Vec<String>,
        role: String,
        inv: bool,
        target_elem: usize,
    }
    #[derive(Clone, Debug)]
    struct ExistentialGroup {
        body: Vec<String>,
        role: Option<(String, bool)>,
        fillers: Vec<String>,
    }
    #[derive(Clone, Debug)]
    struct QualFuncRule {
        role: String,
        inv: bool,
        max_n: usize,
        body_x: Vec<String>,
        body_y: Vec<String>,
    }

    let mut concept_rules: Vec<ConceptClauseRule> = Vec::new();
    let mut role_rules: Vec<RoleClauseRule> = Vec::new();
    let mut has_value_rules: Vec<HasValueClauseRule> = Vec::new();
    let mut skolem_groups: HashMap<(String, String), ExistentialGroup> = HashMap::new();
    let mut qual_func_rules: Vec<QualFuncRule> = Vec::new();
    let mut singleton_concepts: HashSet<String> = HashSet::new();
    let mut skolem_ineqs: Vec<(Vec<String>, String, String)> = Vec::new();
    let mut has_unhandled_clause = false;

    // A model element is a data value when the model labels it with the data
    // sort or a data property edge ends in it; every other element is an
    // object. Object-only rules (bodies guarded by the object sort) must not
    // reach data values.
    let data_role_set: HashSet<String> = f_res
        .data_roles
        .iter()
        .map(|r| canon_role(r).0)
        .collect();
    let mut data_value_elem = vec![false; n_elems];
    for (u, lbl) in labels.iter().enumerate() {
        if lbl.iter().any(|l| l == crate::frontend::sorts::DATA_SORT || l.starts_with("__dt__")) {
            data_value_elem[u] = true;
        }
    }
    for (_, r, t) in edge_set.iter().chain(proved_edge_set.iter()) {
        if *t < n_elems && data_role_set.contains(r) {
            data_value_elem[*t] = true;
        }
    }
    // An element that interprets an individual is an object. A structure in
    // which a data property edge ends in such an element (or which gives it
    // the data sort, a datatype or a literal: the hypertableau extraction
    // does that on the three inputs named below, where the elements are
    // labelled `__dt__val__"true"^^xsd:boolean` and `__nom__o0` at once) is
    // not an interpretation at all; reading it made the
    // individual a data value, and "an object and a data value are different"
    // then put unentailed rows into DIFFERENT (seeds 2018579, 2009951 and
    // 2002097 of the v1 fuzz, KM 2.1.3). Decline: the exact probes answer.
    if (0..n_elems).any(|u| data_value_elem[u] && !elem_inds[u].is_empty()) {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!("KM_TIMING abox_rows: an individual's element is a data value in the structure; exact probes");
        }
        return None;
    }
    for u in 0..n_elems {
        let sort = if data_value_elem[u] {
            crate::frontend::sorts::DATA_SORT
        } else {
            crate::frontend::sorts::OBJECT_SORT
        };
        elem_classes[u].insert(OWL_THING_IRI.to_string());
        elem_classes[u].insert(sort.to_string());
        entailed_elem_classes[u].insert(OWL_THING_IRI.to_string());
        entailed_elem_classes[u].insert(sort.to_string());
        for ind in &elem_inds[u] {
            let nom_c = format!("__nom__{ind}");
            elem_classes[u].insert(nom_c.clone());
            entailed_elem_classes[u].insert(nom_c);
        }
    }
    for entry in &f_res.nominal_abox.individuals {
        if let Some(u) = resolve_ind_elem(&entry.individual) {
            for marker in &entry.assertion_markers {
                let cc = canon_concept(marker);
                elem_classes[u].insert(cc.clone());
                entailed_elem_classes[u].insert(cc);
            }
        }
    }
    for ra in &f_res.nominal_abox.role_assertions {
        if let (Some(us), Some(ut)) = (resolve_ind_elem(&ra.source), resolve_ind_elem(&ra.target)) {
            let (rs, inv) = canon_role(&ra.role);
            let edge = if inv { (ut, rs, us) } else { (us, rs, ut) };
            edge_set.insert(edge.clone());
            proved_edge_set.insert(edge);
        }
    }
    for ra in &f_res.nominal_abox.negative_role_assertions {
        if let (Some(us), Some(ut)) = (resolve_ind_elem(&ra.source), resolve_ind_elem(&ra.target)) {
            let (rs, inv) = canon_role(&ra.role);
            if inv {
                neg_role_assertions.push((rs, ut, us));
            } else {
                neg_role_assertions.push((rs, us, ut));
            }
        }
    }
    for (a, b) in &f_res.nominal_abox.different {
        if let (Some(pa), Some(pb)) = (
             resolve_ind_elem(a).and_then(|u| elem_inds[u].first().cloned()),
            resolve_ind_elem(b).and_then(|u| elem_inds[u].first().cloned()),
        ) {
            diff_ind_groups.push(vec![pa, pb]);
        }
    }


    use crate::json_io::{JAtom, JTerm};
    for cl in &f_res.clauses {
        if cl.head.len() == 1
            && matches!(
                cl.head[0],
                JAtom::Concept { ref concept, .. }
                    if concept == crate::frontend::sorts::OBJECT_SORT
                        || concept == crate::frontend::sorts::DATA_SORT
            )
        {
            continue;
        }
        let mut body: Vec<&JAtom> = cl
            .body
            .iter()
            .filter(|a| !matches!(a, JAtom::Concept { concept, .. } if concept == crate::frontend::sorts::OBJECT_SORT))
            .collect();
        let body_has_data_sort = body.iter().any(|a| {
            matches!(a, JAtom::Concept { concept, .. } if concept == crate::frontend::sorts::DATA_SORT)
        });
        let head: Vec<&JAtom> = cl
            .head
            .iter()
            .filter(|a| {
                body_has_data_sort
                    || !matches!(a, JAtom::Concept { concept, .. } if concept == crate::frontend::sorts::DATA_SORT)
            })
            .collect();
        // Every element carries exactly one sort, so the head disjunct `D(t)`
        // is the body guard `O(t)`: `→ C(x) ∨ D(x)` (the sorted `⊤ ⊑ C`) holds
        // on objects only. Dropping the disjunct without the guard put `C` on
        // data values. A body guard `O(t)` stays when it is the only atom.
        let object_guards: Vec<JAtom> = if body_has_data_sort {
            Vec::new()
        } else {
            cl.head
                .iter()
                .filter_map(|a| match a {
                    JAtom::Concept { concept, term } if concept == crate::frontend::sorts::DATA_SORT => {
                        Some(JAtom::Concept {
                            concept: crate::frontend::sorts::OBJECT_SORT.to_string(),
                            term: term.clone(),
                        })
                    }
                    _ => None,
                })
                .collect()
        };
        if body.is_empty() && object_guards.is_empty() {
            body = cl.body.iter().collect();
        }
        body.extend(object_guards.iter());

        // Ground ABox clauses
        let all_ground = body.iter().chain(head.iter()).all(|a| match a {
            JAtom::Concept { term, .. } => matches!(term, JTerm::Ind { .. }),
            JAtom::Role { source, target, .. } => {
                matches!(source, JTerm::Ind { .. }) && matches!(target, JTerm::Ind { .. })
            }
            JAtom::Eq { left, right } => {
                matches!(left, JTerm::Ind { .. }) && matches!(right, JTerm::Ind { .. })
            }
        });
        if all_ground && (!body.is_empty() || !head.is_empty()) {
            match (body.as_slice(), head.as_slice()) {
                ([], [JAtom::Concept { concept, term: JTerm::Ind { name } }]) => {
                    if let Some(u) = resolve_ind_elem(name) {
                        let cc = canon_concept(concept);
                        elem_classes[u].insert(cc.clone());
                        entailed_elem_classes[u].insert(cc);
                    }
                    continue;
                }
                ([JAtom::Concept { concept, term: JTerm::Ind { name } }], []) => {
                    if let Some(u) = resolve_ind_elem(name) {
                        elem_neg_classes[u].insert(canon_concept(concept));
                    }
                    continue;
                }
                (
                    [],
                    [JAtom::Role {
                        role,
                        source: JTerm::Ind { name: s },
                        target: JTerm::Ind { name: t },
                    }],
                ) => {
                    if let (Some(us), Some(ut)) = (resolve_ind_elem(s), resolve_ind_elem(t)) {
                        let (rs, inv) = canon_role(role);
                        let edge = if inv { (ut, rs, us) } else { (us, rs, ut) };
                        edge_set.insert(edge.clone());
                        proved_edge_set.insert(edge);
                    }
                    continue;
                }
                (
                    [JAtom::Role {
                        role,
                        source: JTerm::Ind { name: s },
                        target: JTerm::Ind { name: t },
                    }],
                    [],
                ) => {
                    if let (Some(us), Some(ut)) = (resolve_ind_elem(s), resolve_ind_elem(t)) {
                        let (rs, inv) = canon_role(role);
                        if inv {
                            neg_role_assertions.push((rs, ut, us));
                        } else {
                            neg_role_assertions.push((rs, us, ut));
                        }
                    }
                    continue;
                }
                (
                    [JAtom::Eq {
                        left: JTerm::Ind { name: l },
                        right: JTerm::Ind { name: r },
                    }],
                    [],
                ) => {
                    if let (Some(pa), Some(pb)) = (
                        resolve_ind_elem(l).and_then(|u| elem_inds[u].first().cloned()),
                        resolve_ind_elem(r).and_then(|u| elem_inds[u].first().cloned()),
                    ) {
                        diff_ind_groups.push(vec![pa, pb]);
                    }
                    continue;
                }
                _ => continue,
            }
        }

        // Skolem existential clauses: `[B_1(x), ...] -> [r(x, f(x))]` or `[C(f(x))]`
        if head.len() == 1
            && body.iter().all(|a| matches!(a, JAtom::Concept { term: JTerm::Var { .. }, .. }))
        {
            let mut fun_key: Option<(String, String, Option<(String, bool)>, Option<String>)> = None;
            match head[0] {
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: vx },
                    target: JTerm::Fun { function, arg },
                } => {
                    if let JTerm::Var { name: av } = arg.as_ref() {
                        if av == vx {
                            let (rs, inv) = canon_role(role);
                            fun_key = Some((function.clone(), vx.clone(), Some((rs, inv)), None));
                        }
                    }
                }
                JAtom::Role {
                    role,
                    source: JTerm::Fun { function, arg },
                    target: JTerm::Var { name: vx },
                } => {
                    if let JTerm::Var { name: av } = arg.as_ref() {
                        if av == vx {
                            let (rs, inv) = canon_role(role);
                            fun_key = Some((function.clone(), vx.clone(), Some((rs, !inv)), None));
                        }
                    }
                }
                JAtom::Concept {
                    concept,
                    term: JTerm::Fun { function, arg },
                } => {
                    if let JTerm::Var { name: av } = arg.as_ref() {
                        fun_key = Some((
                            function.clone(),
                            av.clone(),
                            None,
                            Some(canon_concept(concept)),
                        ));
                    }
                }
                _ => {}
            }
            if let Some((fn_name, vx, role_opt, filler_opt)) = fun_key {
                if body.iter().all(|a| matches!(a, JAtom::Concept { term: JTerm::Var { name }, .. } if name == &vx)) {
                    let b_concepts: Vec<String> = body
                        .iter()
                        .filter_map(|a| match a {
                            JAtom::Concept { concept, .. } => Some(canon_concept(concept)),
                            _ => None,
                        })
                        .collect();
                    let entry = skolem_groups
                        .entry((fn_name, vx))
                        .or_insert_with(|| ExistentialGroup {
                            body: b_concepts.clone(),
                            role: None,
                            fillers: Vec::new(),
                        });
                    for bc in b_concepts {
                        if !entry.body.contains(&bc) {
                            entry.body.push(bc);
                        }
                    }
                    if let Some(ro) = role_opt {
                        entry.role = Some(ro);
                    }
                    if let Some(fl) = filler_opt {
                        if !entry.fillers.contains(&fl) {
                            entry.fillers.push(fl);
                        }
                    }
                    continue;
                }
            }
        }

        // Skolem distinctness for min-cardinality: `[Concept(M, x), ..., Eq(f1(x), f2(x))] -> []`
        if head.is_empty() && body.iter().any(|a| matches!(a, JAtom::Eq { .. })) {
            let mut eqs = Vec::new();
            let mut b_concepts = Vec::new();
            let mut var_x: Option<&str> = None;
            let mut ok = true;
            for a in &body {
                match a {
                    JAtom::Eq {
                        left: JTerm::Fun { function: f1, arg: a1 },
                        right: JTerm::Fun { function: f2, arg: a2 },
                    } => {
                        if let (JTerm::Var { name: v1 }, JTerm::Var { name: v2 }) =
                            (a1.as_ref(), a2.as_ref())
                        {
                            if v1 == v2 && (var_x.is_none() || var_x == Some(v1.as_str())) {
                                var_x = Some(v1.as_str());
                                eqs.push((f1.clone(), f2.clone()));
                            } else {
                                ok = false;
                            }
                        } else {
                            ok = false;
                        }
                    }
                    JAtom::Concept {
                        concept,
                        term: JTerm::Var { name },
                    } => {
                        if var_x.is_none() || var_x == Some(name.as_str()) {
                            var_x = Some(name.as_str());
                            b_concepts.push(canon_concept(concept));
                        } else {
                            ok = false;
                        }
                    }
                    _ => ok = false,
                }
            }
            if ok && eqs.len() == 1 {
                let (f1, f2) = eqs.pop().unwrap();
                skolem_ineqs.push((b_concepts, f1, f2));
                continue;
            }
        }

        // Singleton uniqueness: `[Concept(N, y0), Concept(N, y1)] -> [Eq(y0, y1)]`
        if body.len() == 2
            && head.len() == 1
            && matches!(
                head[0],
                JAtom::Eq {
                    left: JTerm::Var { .. },
                    right: JTerm::Var { .. }
                }
            )
        {
            if let (
                JAtom::Concept {
                    concept: c1,
                    term: JTerm::Var { name: v1 },
                },
                JAtom::Concept {
                    concept: c2,
                    term: JTerm::Var { name: v2 },
                },
            ) = (body[0], body[1])
            {
                let cc1 = canon_concept(c1);
                let cc2 = canon_concept(c2);
                if cc1 == cc2 && v1 != v2 {
                    singleton_concepts.insert(cc1);
                    continue;
                }
            }
        }

        let body_roles: Vec<(&str, &JTerm, &JTerm)> = body
            .iter()
            .filter_map(|a| match a {
                JAtom::Role {
                    role,
                    source,
                    target,
                } => Some((role.as_str(), source, target)),
                _ => None,
            })
            .collect();

        // Pure concept clauses on a single variable `x`
        if body_roles.is_empty()
            && body.iter().all(|a| matches!(a, JAtom::Concept { term: JTerm::Var { .. }, .. }))
        {
            let mut vars: HashSet<&str> = HashSet::new();
            for a in &body {
                if let JAtom::Concept { term: JTerm::Var { name }, .. } = a {
                    vars.insert(name.as_str());
                }
            }
            for a in &head {
                match a {
                    JAtom::Concept { term: JTerm::Var { name }, .. } => {
                        vars.insert(name.as_str());
                    }
                    JAtom::Role {
                        source: JTerm::Var { name },
                        target: JTerm::Ind { .. },
                        ..
                    }
                    | JAtom::Role {
                        source: JTerm::Ind { .. },
                        target: JTerm::Var { name },
                        ..
                    }
                    | JAtom::Role {
                        source: JTerm::Var { name },
                        target: JTerm::Var { .. },
                        ..
                    } => {
                        vars.insert(name.as_str());
                    }
                    JAtom::Eq {
                        left: JTerm::Var { name },
                        right: JTerm::Ind { .. },
                    }
                    | JAtom::Eq {
                        left: JTerm::Ind { .. },
                        right: JTerm::Var { name },
                    } => {
                        vars.insert(name.as_str());
                    }
                    _ => {}
                }
            }
            if vars.len() <= 1 {
                let b_concepts: Vec<String> = body
                    .iter()
                    .filter_map(|a| match a {
                        JAtom::Concept { concept, .. } => Some(canon_concept(concept)),
                        _ => None,
                    })
                    .collect();
                if head.len() == 1 {
                    match head[0] {
                        JAtom::Role {
                            role,
                            source: JTerm::Var { .. },
                            target: JTerm::Ind { name: ind },
                        } => {
                            if let Some(u_t) = resolve_ind_elem(ind) {
                                let (rs, inv) = canon_role(role);
                                has_value_rules.push(HasValueClauseRule {
                                    body: b_concepts,
                                    role: rs,
                                    inv,
                                    target_elem: u_t,
                                });
                                continue;
                            }
                        }
                        JAtom::Role {
                            role,
                            source: JTerm::Ind { name: ind },
                            target: JTerm::Var { .. },
                        } => {
                            if let Some(u_t) = resolve_ind_elem(ind) {
                                let (rs, inv) = canon_role(role);
                                has_value_rules.push(HasValueClauseRule {
                                    body: b_concepts,
                                    role: rs,
                                    inv: !inv,
                                    target_elem: u_t,
                                });
                                continue;
                            }
                        }
                        JAtom::Role {
                            role,
                            source: JTerm::Var { name: s },
                            target: JTerm::Var { name: t },
                        } if s == t => {
                            let (rs, _) = canon_role(role);
                            let mut body_clean: Vec<String> = b_concepts
                                .into_iter()
                                .filter(|c| c != OWL_THING_IRI)
                                .collect();
                            body_clean.sort();
                            body_clean.dedup();
                            if body_clean.is_empty()
                                || body_clean
                                    == [crate::frontend::sorts::OBJECT_SORT.to_string()]
                            {
                                for u in 0..n_elems {
                                    if !data_value_elem[u] {
                                        edge_set.insert((u, rs.clone(), u));
                                        proved_edge_set.insert((u, rs.clone(), u));
                                    }
                                }
                            } else {
                                class_has_self.push((body_clean, rs));
                            }
                            continue;
                        }
                        JAtom::Eq {
                            left: JTerm::Var { .. },
                            right: JTerm::Ind { name: ind },
                        }
                        | JAtom::Eq {
                            left: JTerm::Ind { name: ind },
                            right: JTerm::Var { .. },
                        } => {
                            if let Some(u_o) = resolve_ind_elem(ind) {
                                concept_rules.push(ConceptClauseRule {
                                    body: b_concepts,
                                    heads: Vec::new(),
                                    nom_merge: Some(u_o),
                                });
                                continue;
                            }
                        }
                        _ => {}
                    }
                }
                if head.iter().all(|a| matches!(a, JAtom::Concept { term: JTerm::Var { .. }, .. })) {
                    let mut h_concepts: Vec<String> = Vec::new();
                    let mut nom_merge = None;
                    for a in &head {
                        if let JAtom::Concept { concept, .. } = a {
                            let cc = canon_concept(concept);
                            if cc != OWL_NOTHING_IRI {
                                if head.len() == 1 {
                                    if let Some(pub_i) = cc.strip_prefix("__nom__") {
                                        nom_merge = ind_to_elem.get(pub_i).copied();
                                    }
                                }
                                h_concepts.push(cc);
                            }
                        }
                    }
                    if b_concepts.iter().any(|b| h_concepts.contains(b)) {
                        continue;
                    }
                    concept_rules.push(ConceptClauseRule {
                        body: b_concepts,
                        heads: h_concepts,
                        nom_merge,
                    });
                    continue;
                }
            }
        }

        // Single-role body clauses `[r(x, y), A(x), C(y)] -> head`
        if body_roles.len() == 1 {
            let (raw_r, s_term, t_term) = body_roles[0];
            let (r_short, r_inv) = canon_role(raw_r);
            let (x_term, y_term) = if r_inv {
                (t_term, s_term)
            } else {
                (s_term, t_term)
            };
            let self_only = x_term == y_term;
            let mut body_x = Vec::new();
            let mut body_y = Vec::new();
            if let JTerm::Ind { name: ind_x } = x_term {
                if let Some(u_x) = resolve_ind_elem(ind_x) {
                    if let Some(p_x) = elem_inds[u_x].first() {
                        body_x.push(format!("__nom__{p_x}"));
                    }
                }
            }
            if let JTerm::Ind { name: ind_y } = y_term {
                if let Some(u_y) = resolve_ind_elem(ind_y) {
                    if let Some(p_y) = elem_inds[u_y].first() {
                        body_y.push(format!("__nom__{p_y}"));
                    }
                }
            }
            let mut body_ok = true;
            for a in &body {
                match a {
                    JAtom::Role { .. } => {}
                    JAtom::Concept { concept, term } => {
                        let cc = canon_concept(concept);
                        if cc == OWL_THING_IRI {
                            continue;
                        }
                        if term == x_term {
                            body_x.push(cc);
                        } else if term == y_term {
                            body_y.push(cc);
                        } else {
                            body_ok = false;
                        }
                    }
                    _ => body_ok = false,
                }
            }
            if body_ok {
                let action_opt = match head.as_slice() {
                    [] => Some(RoleHeadAction::Clash),
                    [JAtom::Concept { concept, term }] => {
                        let cc = canon_concept(concept);
                        if cc == OWL_NOTHING_IRI {
                            Some(RoleHeadAction::Clash)
                        } else if term == x_term {
                            if let Some(pub_i) = cc.strip_prefix("__nom__") {
                                ind_to_elem
                                    .get(pub_i)
                                    .copied()
                                    .map(RoleHeadAction::MergeXElem)
                            } else {
                                Some(RoleHeadAction::AddX(cc))
                            }
                        } else if term == y_term {
                            if let Some(pub_i) = cc.strip_prefix("__nom__") {
                                ind_to_elem
                                    .get(pub_i)
                                    .copied()
                                    .map(RoleHeadAction::MergeYElem)
                            } else {
                                Some(RoleHeadAction::AddY(cc))
                            }
                        } else {
                            None
                        }
                    }
                    [JAtom::Role {
                        role: h_role,
                        source: hs,
                        target: ht,
                    }] => {
                        let (hrs, hinv) = canon_role(h_role);
                        let (hx, hy) = if hinv { (ht, hs) } else { (hs, ht) };
                        if hx == x_term && hy == y_term {
                            Some(RoleHeadAction::AddRole(hrs, false))
                        } else if hx == y_term && hy == x_term {
                            Some(RoleHeadAction::AddRole(hrs, true))
                        } else {
                            None
                        }
                    }
                    [JAtom::Eq { left, right }] => {
                        if (left == x_term && right == y_term) || (left == y_term && right == x_term)
                        {
                            Some(RoleHeadAction::MergeXY)
                        } else if left == x_term {
                            if let JTerm::Ind { name } = right {
                                resolve_ind_elem(name).map(RoleHeadAction::MergeXElem)
                            } else {
                                None
                            }
                        } else if right == x_term {
                            if let JTerm::Ind { name } = left {
                                resolve_ind_elem(name).map(RoleHeadAction::MergeXElem)
                            } else {
                                None
                            }
                        } else if left == y_term {
                            if let JTerm::Ind { name } = right {
                                resolve_ind_elem(name).map(RoleHeadAction::MergeYElem)
                            } else {
                                None
                            }
                        } else if right == y_term {
                            if let JTerm::Ind { name } = left {
                                resolve_ind_elem(name).map(RoleHeadAction::MergeYElem)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    many if many.len() >= 2 => {
                        let mut disj = Vec::new();
                        let mut all_ok = true;
                        for ha in many {
                            if let JAtom::Concept { concept, term } = ha {
                                let cc = canon_concept(concept);
                                if term == x_term {
                                    disj.push((false, cc));
                                } else if term == y_term {
                                    disj.push((true, cc));
                                } else {
                                    all_ok = false;
                                }
                            } else {
                                all_ok = false;
                            }
                        }
                        all_ok.then_some(RoleHeadAction::Disj(disj))
                    }
                    _ => None,
                };
                if let Some(action) = action_opt {
                    role_rules.push(RoleClauseRule {
                        role: r_short,
                        self_only,
                        body_x,
                        body_y,
                        action,
                    });
                    continue;
                }
            }
        }

        // Multi-role body clauses: functionality / at-most-N / disjoint / asymmetric / chain
        if body_roles.len() >= 2 {
            // Disjoint / asymmetric 2-role clash: `[r1(x, y), r2(x, y)] -> []` or `[r1(x, y), r2(y, x)] -> []`
            if body_roles.len() == 2 && body.len() == 2 && head.is_empty() {
                let (r1, s1, t1) = body_roles[0];
                let (r2, s2, t2) = body_roles[1];
                let (rs1, inv1) = canon_role(r1);
                let (rs2, inv2) = canon_role(r2);
                let (x1, y1) = if inv1 { (t1, s1) } else { (s1, t1) };
                let (x2, y2) = if inv2 { (t2, s2) } else { (s2, t2) };
                if x1 == x2 && y1 == y2 {
                    insert_disjoint_role_pair(
                        &mut disjoint_role_pairs,
                        &mut asym_roles,
                        rs1,
                        false,
                        rs2,
                        false,
                    );
                    continue;
                } else if x1 == y2 && y1 == x2 {
                    insert_disjoint_role_pair(
                        &mut disjoint_role_pairs,
                        &mut asym_roles,
                        rs1,
                        false,
                        rs2,
                        true,
                    );
                    continue;
                }
            }
            // Role chain `[r1(x, y), r2(y, z), ...] -> [r3(x, z)]` (already handled by `meta.rbox`)
            if body_roles.len() >= 2
                && body.len() == body_roles.len()
                && head.len() == 1
                && matches!(head[0], JAtom::Role { .. })
            {
                continue;
            }
            // At-most-N / functionality: `k` role atoms on the same base role sharing `x`, with `Eq(y_i, y_j)` in head
            let norm_roles: Vec<(String, &JTerm, &JTerm)> = body_roles
                .iter()
                .map(|&(r, s, t)| {
                    let (rs, inv) = canon_role(r);
                    if inv {
                        (rs, t, s)
                    } else {
                        (rs, s, t)
                    }
                })
                .collect();
            let first_r = &norm_roles[0].0;
            if norm_roles.iter().all(|(r, _, _)| r == first_r)
                && !head.is_empty()
                && head.iter().all(|a| matches!(a, JAtom::Eq { .. }))
                && body
                    .iter()
                    .all(|a| matches!(a, JAtom::Role { .. } | JAtom::Concept { .. }))
            {
                let shared_src = norm_roles.iter().all(|(_, s, _)| *s == norm_roles[0].1);
                let shared_tgt = norm_roles.iter().all(|(_, _, t)| *t == norm_roles[0].2);
                if shared_src ^ shared_tgt {
                    let center = if shared_src {
                        norm_roles[0].1
                    } else {
                        norm_roles[0].2
                    };
                    let targets: Vec<&JTerm> = norm_roles
                        .iter()
                        .map(|(_, s, t)| if shared_src { *t } else { *s })
                        .collect();
                    let targets_distinct_vars = targets
                        .iter()
                        .all(|t| matches!(t, JTerm::Var { .. }) && *t != center)
                        && (0..targets.len())
                            .all(|i| ((i + 1)..targets.len()).all(|j| targets[i] != targets[j]));
                    let head_eq_on_targets = head.iter().all(|a| match a {
                        JAtom::Eq { left, right } => {
                            left != right
                                && targets.contains(&left)
                                && targets.contains(&right)
                        }
                        _ => false,
                    });
                    if targets_distinct_vars && head_eq_on_targets {
                        let mut body_x = Vec::new();
                        let mut target_concepts: Vec<HashSet<String>> =
                            vec![HashSet::new(); targets.len()];
                        let mut body_ok = true;
                        for a in &body {
                            if let JAtom::Concept { concept, term } = a {
                                let cc = canon_concept(concept);
                                if cc == OWL_THING_IRI {
                                    continue;
                                }
                                if term == center {
                                    if !body_x.contains(&cc) {
                                        body_x.push(cc);
                                    }
                                } else if let Some(pos) = targets.iter().position(|t| *t == term) {
                                    target_concepts[pos].insert(cc);
                                } else {
                                    body_ok = false;
                                    break;
                                }
                            }
                        }
                        if body_ok
                            && target_concepts
                                .iter()
                                .skip(1)
                                .all(|s| s == &target_concepts[0])
                        {
                            let mut body_y: Vec<String> =
                                target_concepts[0].iter().cloned().collect();
                            body_y.sort();
                            let max_n = body_roles.len() - 1;
                            qual_func_rules.push(QualFuncRule {
                                role: first_r.clone(),
                                inv: !shared_src,
                                max_n,
                                body_x,
                                body_y,
                            });
                            continue;
                        }
                    }
                }
            }
        }
        has_unhandled_clause = true;
    }

    // Sorted so the witness materialization below (whose element numbering and
    // witness reuse depend on this order) is the same in every run.
    let mut skolem_vec: Vec<((String, String), ExistentialGroup)> =
        skolem_groups.into_iter().collect();
    skolem_vec.sort_by(|a, b| a.0.cmp(&b.0));
    let skolem_vec: Vec<(String, ExistentialGroup)> =
        skolem_vec.into_iter().map(|((fn_name, _), grp)| (fn_name, grp)).collect();
    for (_, grp) in &skolem_vec {
        if let Some((ref r_short, inv)) = grp.role {
            for f in &grp.fillers {
                if let Some(rest) = f.strip_prefix("__nom__") {
                    if let Some(&target_elem) = ind_to_elem.get(rest).or_else(|| {
                        resolve_meta_ind(rest)
                            .as_deref()
                            .and_then(|p| ind_to_elem.get(p))
                    }) {
                        has_value_rules.push(HasValueClauseRule {
                            body: grp.body.clone(),
                            role: r_short.clone(),
                            inv,
                            target_elem,
                        });
                    }
                }
            }
        }
    }

    // Build trigger indexes for fast rule lookup. Every saturation below pops
    // a concept from a worklist and checks the rules indexed under it, so a
    // rule must be indexed under EVERY body concept: indexed under `body[0]`
    // only, the rule `A ⊓ B → C` is never re-examined when `B` is derived after
    // `A` was popped, and whether it fires depends on the (randomly seeded)
    // `HashSet` iteration order of the worklist. That lost the clash of
    // `p3.ofn` in about half of all runs and made `NotDifferent` claim a
    // model that was not one.
    fn index_by_every_body_concept(
        index: &mut HashMap<String, Vec<usize>>,
        idx: usize,
        body: &[String],
    ) {
        let mut seen: HashSet<&str> = HashSet::new();
        for b in body {
            if seen.insert(b.as_str()) {
                index.entry(b.clone()).or_default().push(idx);
            }
        }
    }
    let mut empty_body_concept_rules: Vec<usize> = Vec::new();
    let mut concept_rules_by_trigger: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, cr) in concept_rules.iter().enumerate() {
        if cr.body.is_empty() {
            empty_body_concept_rules.push(idx);
        } else {
            index_by_every_body_concept(&mut concept_rules_by_trigger, idx, &cr.body);
        }
    }
    let mut empty_body_hv_rules: Vec<usize> = Vec::new();
    let mut hv_rules_by_trigger: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, hv) in has_value_rules.iter().enumerate() {
        if hv.body.is_empty() {
            empty_body_hv_rules.push(idx);
        } else {
            index_by_every_body_concept(&mut hv_rules_by_trigger, idx, &hv.body);
        }
    }
    let mut role_rules_by_role: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, rr) in role_rules.iter().enumerate() {
        role_rules_by_role
            .entry(rr.role.clone())
            .or_default()
            .push(idx);
    }
    let mut skolem_by_trigger: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, (_, grp)) in skolem_vec.iter().enumerate() {
        if grp.body.is_empty() {
            // `ofn_to_clauses_for_classifier` emits every Skolem clause with a
            // definer/guard/nominal body; fail closed via `has_unhandled_clause`
            // if a future frontend ever emits an unguarded Skolem clause.
            has_unhandled_clause = true;
        } else {
            skolem_by_trigger
                .entry(grp.body[0].clone())
                .or_default()
                .push(idx);
        }
    }
    let mut cards_by_marker: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, card) in f_res.cardinalities.iter().enumerate() {
        cards_by_marker
            .entry(canon_concept(&card.marker))
            .or_default()
            .push(idx);
    }

    let has_horn_merges = reconstructed
        && (!func_obj_roles.is_empty()
            || !inv_func_obj_roles.is_empty()
            || qual_func_rules.iter().any(|qf| qf.max_n == 1)
            || concept_rules
                .iter()
                .any(|cr| cr.nom_merge.is_some() && cr.heads.len() <= 1)
            || role_rules.iter().any(|rr| {
                matches!(
                    rr.action,
                    RoleHeadAction::MergeXElem(_)
                        | RoleHeadAction::MergeYElem(_)
                        | RoleHeadAction::MergeXY
                )
            }));

    // Set when a saturation stops at its guard bound before its fixpoint; the
    // plan is then declined so the caller runs the exact probe path.
    let horn_saturation_cut = std::cell::Cell::new(false);
    let unrepresented_named_merge = std::cell::Cell::new(false);
    // Saturate a `(classes, edges)` state under deterministic 1-head Horn rules
    let saturate_horn_in_place = |classes: &mut [HashSet<String>],
                                  edges: &mut HashSet<(usize, String, usize)>|
     -> Vec<(usize, usize)> {
        let num = classes.len();
        let mut uf: Vec<usize> = (0..num).collect();
        fn find_uf(uf: &mut [usize], mut x: usize) -> usize {
            while uf[x] != x {
                uf[x] = uf[uf[x]];
                x = uf[x];
            }
            x
        }
        fn union_uf(uf: &mut [usize], a: usize, b: usize) -> bool {
            let ra = find_uf(uf, a);
            let rb = find_uf(uf, b);
            if ra == rb {
                return false;
            }
            let (keep, drop_el) = (ra.min(rb), ra.max(rb));
            uf[drop_el] = keep;
            true
        }
        let _ = crate::engine::close_edges_under_rbox_rows(&meta.rbox, num, edges);
        close_elem_classes(classes);
        // Run to the fixpoint. The state (classes from rule heads, edges over
        // `num` elements, the union-find partition) is finite and every round
        // that sets `changed` grows it, so the loop terminates. A former cap of
        // 8 rounds stopped the saturation of the model `M_0` early. The bound
        // below is a guard only: hitting it marks the plan as unusable.
        let mut reached_fixpoint = false;
        for _round in 0..HORN_SATURATION_MAX_ROUNDS {
            let mut changed = false;
            let mut merged_any = false;
            for u in 0..num {
                let mut work: Vec<String> = classes[u].iter().cloned().collect();
                for &idx in &empty_body_concept_rules {
                    let cr = &concept_rules[idx];
                    if cr.heads.len() == 1 && cr.nom_merge.is_none() {
                        let h = &cr.heads[0];
                        if classes[u].insert(h.clone()) {
                            work.push(h.clone());
                            changed = true;
                        }
                    } else if cr.heads.len() <= 1 {
                        if let Some(u_o) = cr.nom_merge {
                            if u_o < num && union_uf(&mut uf, u, u_o) {
                                merged_any = true;
                            }
                        }
                    }
                }
                while let Some(c) = work.pop() {
                    if let Some(sups) = subs_map.get(&c) {
                        for sup in sups {
                            if classes[u].insert(sup.clone()) {
                                work.push(sup.clone());
                                changed = true;
                            }
                        }
                    }
                    if let Some(indices) = concept_rules_by_trigger.get(&c) {
                        for &idx in indices {
                            let cr = &concept_rules[idx];
                            if cr.heads.len() == 1
                                && cr.nom_merge.is_none()
                                && cr.body.iter().all(|b| classes[u].contains(b))
                            {
                                let h = &cr.heads[0];
                                if classes[u].insert(h.clone()) {
                                    work.push(h.clone());
                                    changed = true;
                                }
                            } else if cr.heads.len() <= 1
                                && cr.body.iter().all(|b| classes[u].contains(b))
                            {
                                // `[B(x)] -> [x = o]` (head `{o}` or none):
                                // a Horn nominal merge.
                                if let Some(u_o) = cr.nom_merge {
                                    if u_o < num && union_uf(&mut uf, u, u_o) {
                                        merged_any = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if !classes[u].contains(crate::frontend::sorts::DATA_SORT) {
                    for (body, r_short) in &class_has_self {
                        if body.iter().all(|b| classes[u].contains(b))
                            && edges.insert((u, r_short.clone(), u))
                        {
                            changed = true;
                        }
                    }
                }
                for &idx in &empty_body_hv_rules {
                    let hv = &has_value_rules[idx];
                    if hv.target_elem < num {
                        let edge = if hv.inv {
                            (hv.target_elem, hv.role.clone(), u)
                        } else {
                            (u, hv.role.clone(), hv.target_elem)
                        };
                        if edges.insert(edge) {
                            changed = true;
                        }
                    }
                }
                let snap_c: Vec<String> = classes[u].iter().cloned().collect();
                for c in &snap_c {
                    if let Some(indices) = hv_rules_by_trigger.get(c) {
                        for &idx in indices {
                            let hv = &has_value_rules[idx];
                            if hv.target_elem < num
                                && hv.body.iter().all(|b| classes[u].contains(b))
                            {
                                let edge = if hv.inv {
                                    (hv.target_elem, hv.role.clone(), u)
                                } else {
                                    (u, hv.role.clone(), hv.target_elem)
                                };
                                if edges.insert(edge) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            let edge_snap: Vec<(usize, String, usize)> = edges.iter().cloned().collect();
            for &(u, ref r, v) in &edge_snap {
                let Some(indices) = role_rules_by_role.get(r) else {
                    continue;
                };
                if u == v && classes[u].contains(crate::frontend::sorts::DATA_SORT) {
                    continue;
                }
                for &idx in indices {
                    let rr = &role_rules[idx];
                    if rr.self_only && u != v {
                        continue;
                    }
                    if !rr.body_x.iter().all(|b| classes[u].contains(b))
                        || !rr.body_y.iter().all(|b| classes[v].contains(b))
                    {
                        continue;
                    }
                    match &rr.action {
                        RoleHeadAction::AddX(d) => {
                            if classes[u].insert(d.clone()) {
                                changed = true;
                            }
                        }
                        RoleHeadAction::AddY(d) => {
                            if classes[v].insert(d.clone()) {
                                changed = true;
                            }
                        }
                        RoleHeadAction::AddRole(s, inv) => {
                            let edge = if *inv {
                                (v, s.clone(), u)
                            } else {
                                (u, s.clone(), v)
                            };
                            if edges.insert(edge) {
                                changed = true;
                            }
                        }
                        RoleHeadAction::MergeXElem(u_o) if *u_o < num => {
                            if union_uf(&mut uf, u, *u_o) {
                                merged_any = true;
                            }
                        }
                        RoleHeadAction::MergeYElem(u_o) if *u_o < num => {
                            if union_uf(&mut uf, v, *u_o) {
                                merged_any = true;
                            }
                        }
                        RoleHeadAction::MergeXY => {
                            if union_uf(&mut uf, u, v) {
                                merged_any = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            if has_horn_merges {
                if !func_obj_roles.is_empty() || !inv_func_obj_roles.is_empty() {
                    let mut func_seen: HashMap<(usize, &str), usize> = HashMap::new();
                    let mut inv_func_seen: HashMap<(usize, &str), usize> = HashMap::new();
                    for &(u, ref r, v) in &edge_snap {
                        let ru = find_uf(&mut uf, u);
                        let rv = find_uf(&mut uf, v);
                        if func_obj_roles.contains(r.as_str()) {
                            if let Some(&v0) = func_seen.get(&(ru, r.as_str())) {
                                if union_uf(&mut uf, v0, rv) {
                                    merged_any = true;
                                }
                            } else {
                                func_seen.insert((ru, r.as_str()), rv);
                            }
                        }
                        if inv_func_obj_roles.contains(r.as_str()) {
                            if let Some(&u0) = inv_func_seen.get(&(rv, r.as_str())) {
                                if union_uf(&mut uf, u0, ru) {
                                    merged_any = true;
                                }
                            } else {
                                inv_func_seen.insert((rv, r.as_str()), ru);
                            }
                        }
                    }
                }
                for qf in &qual_func_rules {
                    if qf.max_n != 1 {
                        continue;
                    }
                    let mut seen_target: HashMap<usize, usize> = HashMap::new();
                    for &(s, ref r, t) in &edge_snap {
                        if r != &qf.role {
                            continue;
                        }
                        let (center, target) = if qf.inv { (t, s) } else { (s, t) };
                        let rc = find_uf(&mut uf, center);
                        let rt = find_uf(&mut uf, target);
                        if !qf
                            .body_x
                            .iter()
                            .all(|b| classes[rc].contains(b) || classes[center].contains(b))
                            || !qf
                                .body_y
                                .iter()
                                .all(|b| classes[rt].contains(b) || classes[target].contains(b))
                        {
                            continue;
                        }
                        if let Some(&t0) = seen_target.get(&rc) {
                            if union_uf(&mut uf, t0, rt) {
                                merged_any = true;
                            }
                        } else {
                            seen_target.insert(rc, rt);
                        }
                    }
                }
                let any_non_root = (0..num).any(|u| find_uf(&mut uf, u) != u);
                if merged_any || (changed && any_non_root) {
                    for u in 0..num {
                        let r = find_uf(&mut uf, u);
                        if r != u {
                            let cu: Vec<String> = classes[u].iter().cloned().collect();
                            for c in cu {
                                if classes[r].insert(c) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    for u in 0..num {
                        let r = find_uf(&mut uf, u);
                        if r != u {
                            let cr: Vec<String> = classes[r].iter().cloned().collect();
                            for c in cr {
                                if classes[u].insert(c) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    let cur_edges: Vec<(usize, String, usize)> = edges.iter().cloned().collect();
                    for (s, role, t) in cur_edges {
                        let rs = find_uf(&mut uf, s);
                        let rt = find_uf(&mut uf, t);
                        if (rs != s || rt != t) && edges.insert((rs, role, rt)) {
                            changed = true;
                        }
                    }
                    if merged_any {
                        changed = true;
                    }
                }
            }
            if changed {
                let _ = crate::engine::close_edges_under_rbox_rows(&meta.rbox, num, edges);
                close_elem_classes(classes);
            } else {
                reached_fixpoint = true;
                break;
            }
        }
        if !reached_fixpoint {
            horn_saturation_cut.set(true);
        }
        // Two named elements forced equal by Horn rules (a nominal domain,
        // `⊤ ⊑ =1 r` with a nominal domain, `B ⊑ {o}`) when the plan does not
        // carry Horn merges (`has_horn_merges` needs an elided ABox): the
        // structure keeps them apart, so it is not a model and its rows of the
        // merged individuals are incomplete (g7002_0026 lost `t0(a1, a0)`,
        // f4104_41 lost 3,240 VALUE rows). Decline; the exact probes answer.
        if !has_horn_merges
            && (0..num.min(n_elems)).any(|u| {
                let r = find_uf(&mut uf, u);
                r != u && r < n_elems
            })
        {
            unrepresented_named_merge.set(true);
        }
        let mut merged_named_pairs: Vec<(usize, usize)> = Vec::new();
        if has_horn_merges && (0..num).any(|u| find_uf(&mut uf, u) != u) {
            let mut members_by_root: HashMap<usize, Vec<usize>> = HashMap::new();
            for u in 0..num.min(n_elems) {
                let r = find_uf(&mut uf, u);
                if r != u && r < n_elems {
                    merged_named_pairs.push((r, u));
                }
                if r < n_elems {
                    members_by_root.entry(r).or_default().push(u);
                }
            }
            let cur_edges: Vec<(usize, String, usize)> = edges.iter().cloned().collect();
            for (s, role, t) in cur_edges {
                let rs = find_uf(&mut uf, s);
                let rt = find_uf(&mut uf, t);
                edges.insert((rs, role.clone(), rt));
                if rs < n_elems && rt < n_elems {
                    if let (Some(ms), Some(mt)) =
                        (members_by_root.get(&rs), members_by_root.get(&rt))
                    {
                        if ms.len() > 1 || mt.len() > 1 {
                            for &us in ms {
                                for &ut in mt {
                                    edges.insert((us, role.clone(), ut));
                                }
                            }
                        }
                    }
                }
            }
        }
        merged_named_pairs
    };

    // First saturate initial element classes/edges so normalizer definers (`Q_0`, ...) hold
    let mut proved_merges = saturate_horn_in_place(&mut entailed_elem_classes, &mut proved_edge_set);
    let _ = saturate_horn_in_place(&mut elem_classes, &mut edge_set);

    // Materialize Skolem existential witnesses on `elem_classes`/`edge_set`
    // and `entailed_elem_classes`/`proved_edge_set` so universal restrictions and
    // existential checks see asserted existential successors (`d2.ofn`, `adv4`, `13700`).
    let mut n_total_elems = n_elems;
    // `skolem_witness_of[(u, f)]` is the element that stands for the Skolem
    // term `f(u)` in the entailed structure `H_0`: only an element created here
    // for exactly that term while the group's body is entailed at `u`. The
    // Skolem inequality test `[M(x), f1(x) = f2(x)] -> []` below concludes a
    // clash from `find(w1) == find(w2)`, which is sound only if `w1` and `w2`
    // are the terms `f1(u)` and `f2(u)`. A reused successor that merely
    // carries the fillers is not: two functions of a min-cardinality could map
    // to the same reused element, and every merge touching `u` then reported a
    // clash (g7001_0022: `≥ 2 s0.D` at `a2` made `a2` "different" from all).
    let mut skolem_witness_of: HashMap<(usize, String), usize> = HashMap::new();
    let sk_rounds = if has_horn_merges { 3 } else { 2 };
    for _sk_round in 0..sk_rounds {
        let cur_limit = n_total_elems;
        let mut added_sk = false;
        let mut proved_out: HashMap<(usize, String), Vec<usize>> = HashMap::new();
        let mut proved_in: HashMap<(usize, String), Vec<usize>> = HashMap::new();
        for &(s, ref r, t) in &proved_edge_set {
            proved_out.entry((s, r.clone())).or_default().push(t);
            proved_in.entry((t, r.clone())).or_default().push(s);
        }
        let mut model_out: HashMap<(usize, String), Vec<usize>> = HashMap::new();
        let mut model_in: HashMap<(usize, String), Vec<usize>> = HashMap::new();
        for &(s, ref r, t) in &edge_set {
            model_out.entry((s, r.clone())).or_default().push(t);
            model_in.entry((t, r.clone())).or_default().push(s);
        }
        for (fn_name, grp) in &skolem_vec {
            let Some((ref r_short, inv)) = grp.role else {
                continue;
            };
            let is_data_role = data_role_set.contains(r_short);
            for u in 0..cur_limit {
                let in_entailed = grp.body.iter().all(|b| entailed_elem_classes[u].contains(b));
                let in_model = grp.body.iter().all(|b| elem_classes[u].contains(b));
                if !in_entailed && !in_model {
                    continue;
                }
                let key = (u, r_short.clone());
                let existing_entailed = if in_entailed {
                    let targets = if inv {
                        proved_in.get(&key)
                    } else {
                        proved_out.get(&key)
                    };
                    targets.and_then(|list| {
                        list.iter().copied().find(|&target| {
                            target < entailed_elem_classes.len()
                                && grp
                                    .fillers
                                    .iter()
                                    .all(|f| entailed_elem_classes[target].contains(f))
                        })
                    })
                } else {
                    None
                };
                let existing_model = if in_model {
                    let targets = if inv {
                        model_in.get(&key)
                    } else {
                        model_out.get(&key)
                    };
                    targets.and_then(|list| {
                        list.iter().copied().find(|&target| {
                            target < elem_classes.len()
                                && grp.fillers.iter().all(|f| elem_classes[target].contains(f))
                        })
                    })
                } else {
                    None
                };
                let already_in_entailed = !in_entailed || existing_entailed.is_some();
                let already_in_model = !in_model || existing_model.is_some();
                if !already_in_entailed || !already_in_model {
                    let w_sk = n_total_elems;
                    n_total_elems += 1;
                    if in_entailed && !already_in_entailed {
                        skolem_witness_of.entry((u, fn_name.clone())).or_insert(w_sk);
                    }
                    let sort_tag = if is_data_role {
                        crate::frontend::sorts::DATA_SORT
                    } else {
                        crate::frontend::sorts::OBJECT_SORT
                    };
                    let mut f_set: HashSet<String> = grp.fillers.iter().cloned().collect();
                    f_set.insert(OWL_THING_IRI.to_string());
                    f_set.insert(sort_tag.to_string());
                    elem_classes.push(f_set.clone());
                    entailed_elem_classes.push(if in_entailed {
                        f_set
                    } else {
                        let mut s = HashSet::new();
                        s.insert(OWL_THING_IRI.to_string());
                        s.insert(sort_tag.to_string());
                        s
                    });
                    elem_neg_classes.push(HashSet::new());
                    elem_inds.push(Vec::new());
                    let edge = if inv {
                        (w_sk, r_short.clone(), u)
                    } else {
                        (u, r_short.clone(), w_sk)
                    };
                    edge_set.insert(edge.clone());
                    if in_entailed {
                        proved_edge_set.insert(edge);
                    }
                    added_sk = true;
                }
            }
        }
        if added_sk {
            proved_merges.extend(saturate_horn_in_place(
                &mut entailed_elem_classes,
                &mut proved_edge_set,
            ));
            let _ = saturate_horn_in_place(&mut elem_classes, &mut edge_set);
        } else {
            break;
        }
    }
    if horn_saturation_cut.get() {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!("KM_TIMING abox_rows: Horn saturation hit its guard bound; plan declined");
        }
        #[cfg(debug_assertions)]
        if let Some(fast_plan) = debug_fast_values_plan.take() {
            return Some(fast_plan);
        }
        return None;
    }
    if unrepresented_named_merge.get() {
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!("KM_TIMING abox_rows: Horn rules merge named individuals the plan keeps apart; plan declined");
        }
        return None;
    }
    for (u_root, u_mem) in proved_merges {
        for a in &elem_inds[u_root] {
            for b in &elem_inds[u_mem] {
                same_pairs.push((a.clone(), b.clone()));
            }
        }
    }

    let mut same_adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for (a, b) in &same_pairs {
        same_adj.entry(a.as_str()).or_default().push(b.as_str());
        same_adj.entry(b.as_str()).or_default().push(a.as_str());
    }
    let mut same_comp: HashMap<&str, usize> = HashMap::new();
    let mut cid = 0usize;
    for ind in &pub_individuals {
        if same_comp.contains_key(ind.as_str()) {
            continue;
        }
        cid += 1;
        let mut stack = vec![ind.as_str()];
        while let Some(cur) = stack.pop() {
            if same_comp.insert(cur, cid).is_none() {
                if let Some(nbrs) = same_adj.get(cur) {
                    stack.extend(nbrs.iter().copied());
                }
            }
        }
    }

    let mut plan = ModelAboxPlan::default();

    if values_requested && bound_disabled {
        for r_idx in 0..roles.len() {
            for b_idx in 0..individuals.len() {
                plan.residual_value_targets.insert((r_idx, b_idx));
            }
        }
        for a_idx in 0..individuals.len() {
            plan.residual_value_sources.insert(a_idx);
        }
    } else if values_requested {
        let has_non_horn_elem_merge = !raw.abox_elided
            && raw.route != "el-canonical"
            && (0..n_elems).any(|u| {
                elem_inds[u].len() > 1 && {
                    let c0 = same_comp.get(elem_inds[u][0].as_str());
                    elem_inds[u][1..]
                        .iter()
                        .any(|ind| same_comp.get(ind.as_str()) != c0)
                }
            });
        let mut unmerged_plan_ok = true;
        if has_non_horn_elem_merge {
            let raw_elided = super::model_export::RawModel {
                route: raw.route,
                contexts: Vec::new(),
                labels: Vec::new(),
                edges: Vec::new(),
                blocked: Vec::new(),
                witness_exact: raw.witness_exact,
                witness_exact_by_class: BTreeMap::new(),
                witnesses: BTreeMap::new(),
                extra_witnesses: Vec::new(),
                closure: raw.closure,
                partial_reason: None,
                extra_values: raw.extra_values.clone(),
                base_labels: Vec::new(),
                base_edges: Vec::new(),
                base_blocked: Vec::new(),
                abox_elided: true,
            };
            if let Some(unmerged_plan) = from_exported_model(
                text,
                roles,
                individuals,
                true,
                false,
                classification,
                realization,
                &raw_elided,
                meta,
            ) {
                plan.proved_values = unmerged_plan.proved_values;
            } else {
                unmerged_plan_ok = false;
            }
        } else {
            for (u, r, v) in &proved_edge_set {
                if *u >= n_elems || *v >= n_elems {
                    continue;
                }
                let Some(pub_r) = resolve_internal_role_pub(r) else {
                    continue;
                };
                if u != v {
                    for a in &elem_inds[*u] {
                        for b in &elem_inds[*v] {
                            plan.proved_values
                                .insert([pub_r.clone(), a.clone(), b.clone()]);
                        }
                    }
                } else {
                    for a in &elem_inds[*u] {
                        for b in &elem_inds[*u] {
                            if a == b || same_comp.get(a.as_str()) == same_comp.get(b.as_str()) {
                                plan.proved_values
                                    .insert([pub_r.clone(), a.clone(), b.clone()]);
                            }
                        }
                    }
                }
            }
        }
        for (u, r, v) in &edge_set {
            if *u >= n_elems || *v >= n_elems {
                continue;
            }
            let Some(pub_r) = resolve_internal_role_pub(r) else {
                continue;
            };
            let Some(&r_idx) = pub_role_to_idx.get(&pub_r) else {
                continue;
            };
            for a in &elem_inds[*u] {
                for b in &elem_inds[*v] {
                    let row = [pub_r.clone(), a.clone(), b.clone()];
                    if !plan.proved_values.contains(&row) {
                        if let (Some(&a_idx), Some(&b_idx)) =
                            (pub_ind_to_idx.get(a), pub_ind_to_idx.get(b))
                        {
                            plan.residual_value_targets.insert((r_idx, b_idx));
                            plan.residual_value_sources.insert(a_idx);
                        }
                    }
                }
            }
        }
        let value_trace = std::env::var_os("KM_DIFF_TRACE").is_some();
        if value_trace {
            eprintln!(
                "KM_DIFF_TRACE values: n_elems={n_elems} individuals={} targets after model edges={}",
                individuals.len(),
                plan.residual_value_targets.len()
            );
        }
        if let Some(spec) = &fresh_spec {
            let mut input = spec.input.clone();
            input.flag_named_self_and_nominal = true;
            for (u, r, v) in &edge_set {
                if *u < n_elems && *v < n_elems {
                    input.named_roles.insert(r.clone());
                }
            }
            let nominal = spec.input.merge_into_named || !spec.input.nominal_roles.is_empty();
            let fresh_roles = crate::frontend::named_role_bound::excursion_roles(&meta.rbox, &input);
            for r in &fresh_roles {
                let Some(pub_r) = resolve_internal_role_pub(r) else {
                    continue;
                };
                let Some(&r_idx) = pub_role_to_idx.get(&pub_r) else {
                    continue;
                };
                for &x in &fresh_inds {
                    let px = &pub_individuals[x];
                    let others: Vec<usize> = if nominal { (0..pub_individuals.len()).collect() } else { vec![x] };
                    for y in others {
                        let py = &pub_individuals[y];
                        if !plan.proved_values.contains(&[pub_r.clone(), px.clone(), py.clone()]) {
                            plan.residual_value_targets.insert((r_idx, y));
                            plan.residual_value_sources.insert(x);
                        }
                        if y != x && !plan.proved_values.contains(&[pub_r.clone(), py.clone(), px.clone()]) {
                            plan.residual_value_targets.insert((r_idx, x));
                            plan.residual_value_sources.insert(y);
                        }
                    }
                }
            }
        }
        // Anonymous-excursion candidates, recomputed on the final `edge_set`
        // (Horn merges may have joined components): every unproved row of an
        // excursion role inside one component goes to the residual probes.
        if let Some(spec) = &excursion_spec {
            let bound = ExcursionBound::compute(spec, &meta.rbox, n_elems, &edge_set);
            let mut comp_inds: HashMap<usize, Vec<&String>> = HashMap::new();
            for u in 0..n_elems {
                comp_inds.entry(bound.comp[u]).or_default().extend(elem_inds[u].iter());
            }
            let comp_of_ind: HashMap<&str, usize> = (0..n_elems)
                .flat_map(|u| elem_inds[u].iter().map(move |a| (a.as_str(), u)))
                .map(|(a, u)| (a, bound.comp[u]))
                .collect();
            for r in &bound.roles {
                let Some(pub_r) = resolve_internal_role_pub(r) else {
                    continue;
                };
                let Some(&r_idx) = pub_role_to_idx.get(&pub_r) else {
                    continue;
                };
                let mut proved_into: HashMap<&str, usize> = HashMap::new();
                for [pr, a, b] in &plan.proved_values {
                    if pr == &pub_r && comp_of_ind.get(a.as_str()) == comp_of_ind.get(b.as_str()) {
                        *proved_into.entry(b.as_str()).or_default() += 1;
                    }
                }
                for inds in comp_inds.values() {
                    let mut open = false;
                    for b in inds {
                        if proved_into.get(b.as_str()).copied().unwrap_or(0) < inds.len() {
                            if let Some(&b_idx) = pub_ind_to_idx.get(b.as_str()) {
                                plan.residual_value_targets.insert((r_idx, b_idx));
                                open = true;
                            }
                        }
                    }
                    if open {
                        for a in inds {
                            if let Some(&a_idx) = pub_ind_to_idx.get(a.as_str()) {
                                plan.residual_value_sources.insert(a_idx);
                            }
                        }
                    }
                }
            }
        }
        // On a genuine exported model (`!reconstructed`), handle non-tautological
        // builtin properties, fenced chains, and unravelling of `active_blocked`:
        // 1. Non-tautological `owl:topObjectProperty`/`owl:bottomObjectProperty`
        //    or fenced role-chains decline the plan (exact probes answer).
        // 2. If any `(b, blk) ∈ active_blocked` is out-of-bounds, represents an
        //    external blocker outside `base_comp` (`b == blk`), or involves a
        //    named element directly, decline the plan.
        // 3. Otherwise (every blocked node and blocker is an internal anonymous
        //    element), any named-to-named pair `(a, r, c)` in the unravelled
        //    model `U(M)` that is absent from `edge_set` must arise from a
        //    composite RBox derivation (`transitive`/`chain`/`chain-n`), whose
        //    leaf premises lie in `comp_body_roles` (composite LHS roles closed
        //    downward along `subrole` and both ways along `inverse`) and whose
        //    conclusions lie in `comp_derived_roles` (composite heads reachable
        //    from roles present in that blocked component, closed upward along
        //    `subrole` and both ways along `inverse`). Any such derivation
        //    projects to an undirected walk in `G_comp` (`comp_body_roles` edges
        //    plus undirected `{b, blk}` blocking edges) connecting `a`, `c`, and
        //    at least one blocked node. Queue every unproved `(a, r, c)` with
        //    `r ∈ comp_derived_roles` inside every blocked connected component
        //    of `G_comp` for exact residual probes (covers arbitrary hop depth
        //    and both incoming/outgoing directions without pulling in unrelated
        //    siblings under a shared non-composite super-property).
        if !reconstructed && !bound_disabled {
            if has_nontaut_builtin_obj_prop || has_fenced_rbox {
                return None;
            }
            if !active_blocked.is_empty() {
                if active_blocked.iter().any(|&(b, blk)| {
                    b >= n_elems
                        || blk >= n_elems
                        || b == blk
                        || !elem_inds[b].is_empty()
                        || !elem_inds[blk].is_empty()
                }) {
                    return None;
                }
                fn strip_inv(r: &str) -> &str {
                    r.strip_prefix("__inv__").unwrap_or(r)
                }
                let mut comp_body_roles: HashSet<String> = HashSet::new();
                for row in &meta.rbox {
                    match row.first().map(String::as_str) {
                        Some("transitive") if row.len() >= 2 => {
                            comp_body_roles.insert(strip_inv(&row[1]).to_string());
                        }
                        Some("chain") if row.len() >= 4 => {
                            comp_body_roles.insert(strip_inv(&row[1]).to_string());
                            comp_body_roles.insert(strip_inv(&row[2]).to_string());
                        }
                        Some("chain-n") if row.len() >= 3 => {
                            for tok in &row[2..] {
                                comp_body_roles.insert(strip_inv(tok).to_string());
                            }
                        }
                        _ => {}
                    }
                }
                if !comp_body_roles.is_empty() {
                    loop {
                        let before = comp_body_roles.len();
                        for row in &meta.rbox {
                            match row.first().map(String::as_str) {
                                Some("subrole" | "sub-role") if row.len() >= 3 => {
                                    let sub = strip_inv(&row[1]);
                                    let sup = strip_inv(&row[2]);
                                    if comp_body_roles.contains(sup) {
                                        comp_body_roles.insert(sub.to_string());
                                    }
                                }
                                Some("inverse") if row.len() >= 3 => {
                                    let r1 = strip_inv(&row[1]);
                                    let r2 = strip_inv(&row[2]);
                                    if comp_body_roles.contains(r1)
                                        || comp_body_roles.contains(r2)
                                    {
                                        comp_body_roles.insert(r1.to_string());
                                        comp_body_roles.insert(r2.to_string());
                                    }
                                }
                                _ => {}
                            }
                        }
                        if comp_body_roles.len() == before {
                            break;
                        }
                    }
                    let mut adj: Vec<Vec<(usize, &str)>> = vec![Vec::new(); n_total_elems];
                    for &(u, ref r, v) in &edge_set {
                        let base_r = strip_inv(r.as_str());
                        if u < n_total_elems
                            && v < n_total_elems
                            && comp_body_roles.contains(base_r)
                        {
                            adj[u].push((v, base_r));
                            adj[v].push((u, base_r));
                        }
                    }
                    for &(b, blk) in active_blocked {
                        adj[b].push((blk, ""));
                        adj[blk].push((b, ""));
                    }
                    let mut seen = vec![false; n_total_elems];
                    for &(b_start, _) in active_blocked {
                        if seen[b_start] {
                            continue;
                        }
                        let mut comp_named: Vec<usize> = Vec::new();
                        let mut comp_active_roles: HashSet<String> = HashSet::new();
                        let mut stack = vec![b_start];
                        seen[b_start] = true;
                        while let Some(cur) = stack.pop() {
                            if cur < n_elems {
                                for ind in &elem_inds[cur] {
                                    if let Some(&idx) = pub_ind_to_idx.get(ind) {
                                        comp_named.push(idx);
                                    }
                                }
                            }
                            for &(nb, r_tok) in &adj[cur] {
                                if !r_tok.is_empty() {
                                    comp_active_roles.insert(r_tok.to_string());
                                }
                                if !seen[nb] {
                                    seen[nb] = true;
                                    stack.push(nb);
                                }
                            }
                        }
                        if comp_named.is_empty() || comp_active_roles.is_empty() {
                            continue;
                        }
                        let mut comp_derived_roles: HashSet<String> = HashSet::new();
                        loop {
                            let before_a = comp_active_roles.len();
                            let before_d = comp_derived_roles.len();
                            for row in &meta.rbox {
                                match row.first().map(String::as_str) {
                                    Some("subrole" | "sub-role") if row.len() >= 3 => {
                                        let sub = strip_inv(&row[1]);
                                        let sup = strip_inv(&row[2]);
                                        if comp_active_roles.contains(sub) {
                                            comp_active_roles.insert(sup.to_string());
                                        }
                                        if comp_derived_roles.contains(sub) {
                                            comp_derived_roles.insert(sup.to_string());
                                        }
                                    }
                                    Some("inverse") if row.len() >= 3 => {
                                        let r1 = strip_inv(&row[1]);
                                        let r2 = strip_inv(&row[2]);
                                        if comp_active_roles.contains(r1)
                                            || comp_active_roles.contains(r2)
                                        {
                                            comp_active_roles.insert(r1.to_string());
                                            comp_active_roles.insert(r2.to_string());
                                        }
                                        if comp_derived_roles.contains(r1)
                                            || comp_derived_roles.contains(r2)
                                        {
                                            comp_derived_roles.insert(r1.to_string());
                                            comp_derived_roles.insert(r2.to_string());
                                        }
                                    }
                                    Some("transitive") if row.len() >= 2 => {
                                        let t = strip_inv(&row[1]);
                                        if comp_active_roles.contains(t) {
                                            comp_derived_roles.insert(t.to_string());
                                        }
                                    }
                                    Some("chain") if row.len() >= 4 => {
                                        let r1 = strip_inv(&row[1]);
                                        let r2 = strip_inv(&row[2]);
                                        let head = strip_inv(&row[3]);
                                        if comp_active_roles.contains(r1)
                                            || comp_active_roles.contains(r2)
                                        {
                                            comp_active_roles.insert(head.to_string());
                                            comp_derived_roles.insert(head.to_string());
                                        }
                                    }
                                    Some("chain-n") if row.len() >= 3 => {
                                        let head = strip_inv(&row[1]);
                                        if row[2..]
                                            .iter()
                                            .any(|tok| comp_active_roles.contains(strip_inv(tok)))
                                        {
                                            comp_active_roles.insert(head.to_string());
                                            comp_derived_roles.insert(head.to_string());
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if comp_active_roles.len() == before_a
                                && comp_derived_roles.len() == before_d
                            {
                                break;
                            }
                        }
                        if comp_derived_roles.is_empty() {
                            continue;
                        }
                        comp_named.sort_unstable();
                        comp_named.dedup();
                        for r_short in &comp_derived_roles {
                            let Some(pub_r) = resolve_internal_role_pub(r_short) else {
                                continue;
                            };
                            let Some(&r_idx) = pub_role_to_idx.get(&pub_r) else {
                                continue;
                            };
                            for &a_idx in &comp_named {
                                let pa = &pub_individuals[a_idx];
                                for &b_idx in &comp_named {
                                    let pb = &pub_individuals[b_idx];
                                    if !plan.proved_values.contains(&[
                                        pub_r.clone(),
                                        pa.clone(),
                                        pb.clone(),
                                    ]) {
                                        plan.residual_value_targets.insert((r_idx, b_idx));
                                        plan.residual_value_sources.insert(a_idx);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Isolated, unconstrained individuals have no VALUE rows at all. An
        // individual `a` that occurs only in its declaration, annotations and
        // `ClassAssertion(A, a)` with named `A` (the set `S_a`) is isolated.
        // If the TBox holds at an element whose atomic classes are exactly
        // `S_a` and that has no successors (checked by `holds_at_bare`, see
        // MODEL-EXPORT.md), take any model `I` of `O` and re-point `a` to a new
        // such element: nothing else changes (no element has an edge to it, no
        // nominal names `a`, no universal role), so the result is a model of
        // `O` in which `a` has no edge. No row `r(a, x)` or `r(x, a)` is then
        // entailed, and its excursion candidates need no probe
        // (ore_ont_14012: 112 probe targets, 300 s timeout before).
        if !plan.residual_value_targets.is_empty() || !plan.residual_value_sources.is_empty() {
            let bare = bare_unconstrained_individuals(text, &resolve_source_ind, &expand_tok);
            if !bare.is_empty() {
                let is_bare = |i: usize| bare.contains(pub_individuals[i].as_str());
                let before = plan.residual_value_targets.len();
                plan.residual_value_targets.retain(|&(_, b)| !is_bare(b));
                plan.residual_value_sources.retain(|&a| !is_bare(a));
                if std::env::var_os("KM_TIMING").is_some() {
                    eprintln!(
                        "KM_TIMING abox_rows: {} bare individuals; value targets {} -> {}",
                        bare.len(),
                        before,
                        plan.residual_value_targets.len()
                    );
                }
            }
        }
        if value_trace {
            let roles_used: BTreeSet<usize> = plan.residual_value_targets.iter().map(|t| t.0).collect();
            let inds_used: BTreeSet<usize> = plan.residual_value_targets.iter().map(|t| t.1).collect();
            eprintln!(
                "KM_DIFF_TRACE values: fresh_inds={} excursion={} targets={} roles={:?} target_inds={} sources={} sample={:?}",
                fresh_inds.len(),
                excursion_spec.is_some(),
                plan.residual_value_targets.len(),
                roles_used.iter().map(|&r| roles[r].as_str()).collect::<Vec<_>>(),
                inds_used.len(),
                plan.residual_value_sources.len(),
                inds_used.iter().take(5).map(|&b| individuals[b].as_str()).collect::<Vec<_>>()
            );
        }
        #[cfg(debug_assertions)]
        if let Some(fast_plan) = debug_fast_values_plan.take() {
            if unmerged_plan_ok {
                debug_assert_eq!(
                    fast_plan.proved_values, plan.proved_values,
                    "fast --values plan proved_values disagreed with plain Horn saturation"
                );
                debug_assert!(
                    plan.residual_value_targets.is_empty(),
                    "fast --values plan skipped non-empty residual_value_targets from plain path: {:?}",
                    plan.residual_value_targets
                );
            }
            return Some(fast_plan);
        }
        let _ = unmerged_plan_ok;
    }

    // An element of the exported model that holds several individuals whose
    // sameness is not proved (`same_comp`) is a choice of that model, not an
    // entailment: with `⊤ ⊑ {a8, a9}` the model puts `a0, a2, ...` into the
    // element of `a9`. Every element-level argument below reads an element as
    // one individual: `DifferentIndividuals(a9, a3)` made the two elements
    // different and printed `DIFFERENT a0 a8` and 13 more rows that are not
    // entailed (nc8302_0001; 2,225 rows in 750 cover cases). Then every pair
    // goes to the exact probe instead.
    let unproved_element_merge = (0..n_elems).any(|u| {
        elem_inds[u].len() > 1 && {
            let c0 = same_comp.get(elem_inds[u][0].as_str());
            elem_inds[u][1..].iter().any(|ind| same_comp.get(ind.as_str()) != c0)
        }
    });
    if different_requested && unproved_element_merge {
        let total_pairs = (individuals.len() as u64)
            .saturating_mul((individuals.len() as u64).saturating_sub(1))
            / 2;
        if total_pairs > 1_000_000 {
            return None;
        }
        for a in 0..individuals.len() {
            for b in (a + 1)..individuals.len() {
                plan.residual_different_pairs.insert((a, b));
            }
        }
        if std::env::var_os("KM_TIMING").is_some() {
            eprintln!(
                "KM_TIMING abox_rows: model elements merge individuals not proved same; {} pairs to the probes",
                plan.residual_different_pairs.len()
            );
        }
    } else if different_requested {
        let pair_key = |u: usize, v: usize| -> (usize, usize) { (u.min(v), u.max(v)) };
        let mut diff: HashSet<(usize, usize)> = HashSet::new();

        // (D1) Explicit `DifferentIndividuals`
        for grp in &diff_ind_groups {
            for i in 0..grp.len() {
                for j in (i + 1)..grp.len() {
                    if let (Some(&u), Some(&v)) =
                        (ind_to_elem.get(&grp[i]), ind_to_elem.get(&grp[j]))
                    {
                        if u != v {
                            diff.insert(pair_key(u, v));
                        }
                    }
                }
            }
        }

        // (D2) Entailed disjoint / complement classes
        let ind_elems: Vec<usize> = (0..n_elems)
            .filter(|&u| !elem_inds[u].is_empty())
            .collect();
        let has_disjoint_sources = !disjoint_class_groups.is_empty()
            || concept_rules
                .iter()
                .any(|r| r.heads.is_empty() && r.nom_merge.is_none() && r.body.len() == 2);
        if has_disjoint_sources && !ind_elems.is_empty() {
            let mut class_to_elems: HashMap<&str, Vec<usize>> = HashMap::new();
            for &u in &ind_elems {
                for c in &entailed_elem_classes[u] {
                    class_to_elems.entry(c.as_str()).or_default().push(u);
                }
            }
            // Linear in `disjoint_class_groups`: only classes instantiated by
            // at least one individual element participate, avoiding O(|grp|^2)
            // pair expansion on large `DisjointClasses` groups.
            for grp in &disjoint_class_groups {
                let active: Vec<&[usize]> = grp
                    .iter()
                    .filter_map(|c| class_to_elems.get(c.as_str()).map(Vec::as_slice))
                    .collect();
                if active.len() < 2 {
                    continue;
                }
                for i in 0..active.len() {
                    for j in (i + 1)..active.len() {
                        for &u in active[i] {
                            for &v in active[j] {
                                if u != v {
                                    diff.insert(pair_key(u, v));
                                }
                            }
                        }
                    }
                }
            }
            for rule in &concept_rules {
                if rule.heads.is_empty() && rule.nom_merge.is_none() && rule.body.len() == 2 {
                    if let (Some(us), Some(vs)) = (
                        class_to_elems.get(rule.body[0].as_str()),
                        class_to_elems.get(rule.body[1].as_str()),
                    ) {
                        for &u in us {
                            for &v in vs {
                                if u != v {
                                    diff.insert(pair_key(u, v));
                                }
                            }
                        }
                    }
                }
            }
        }
        for (c_iri, ind_pub) in &class_disjoint_inds {
            if let Some(&v) = ind_to_elem.get(ind_pub) {
                for &u in &ind_elems {
                    if u != v && entailed_elem_classes[u].contains(c_iri) {
                        diff.insert(pair_key(u, v));
                    }
                }
            }
        }
        for &u in &ind_elems {
            if !elem_neg_classes[u].is_empty() {
                for neg_c in &elem_neg_classes[u] {
                    for &v in &ind_elems {
                        if u != v && entailed_elem_classes[v].contains(neg_c) {
                            diff.insert(pair_key(u, v));
                        }
                    }
                }
            }
        }
        // Value projection digits (`frontend::value_projection`) do not make
        // two individuals different: the digits of two values clash only on
        // an element of the counted guard class `C` (`C ⊓ digit_0 ⊓ digit_1 ⊑
        // ⊥`), and an element outside `C` may carry both values. Functional
        // properties are decided by (D4) below; the pair tests and the exact
        // probes decide the rest.

        // (D3) Entailed role edges (`proved_edge_set`) + negative/irreflexive/asymmetric/disjoint roles
        for &(ref r, ua, ub) in &neg_role_assertions {
            for &(u, ref er, v) in &proved_edge_set {
                if er == r && u < n_elems && v < n_elems {
                    if v == ub && u != ua {
                        diff.insert(pair_key(u, ua));
                    }
                    if u == ua && v != ub {
                        diff.insert(pair_key(v, ub));
                    }
                }
            }
        }
        if !irrefl_roles.is_empty() || !asym_roles.is_empty() {
            for &(u, ref r, v) in &proved_edge_set {
                if u < n_elems && v < n_elems && u != v && (irrefl_roles.contains(r) || asym_roles.contains(r)) {
                    diff.insert(pair_key(u, v));
                }
            }
        }
        let mut disjoint_group_by_role: HashMap<&str, Vec<(usize, usize, bool)>> = HashMap::new();
        for (gid, grp) in disjoint_role_groups.iter().enumerate() {
            for (member_idx, (r, inv)) in grp.iter().enumerate() {
                disjoint_group_by_role
                    .entry(r.as_str())
                    .or_default()
                    .push((gid, member_idx, *inv));
            }
        }
        if !disjoint_role_pairs.is_empty() || !disjoint_role_groups.is_empty() {
            let mut edges_by_role: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
            for &(u, ref r, v) in &proved_edge_set {
                if u < n_elems && v < n_elems {
                    edges_by_role.entry(r.as_str()).or_default().push((u, v));
                }
            }
            let mut active_disjoint_pairs: Vec<(&str, &str, bool)> = disjoint_role_pairs
                .iter()
                .map(|(r1, r2, opp)| (r1.as_str(), r2.as_str(), *opp))
                .collect();
            for grp in &disjoint_role_groups {
                let active: Vec<(&str, bool)> = grp
                    .iter()
                    .filter(|(r, _)| edges_by_role.contains_key(r.as_str()))
                    .map(|(r, inv)| (r.as_str(), *inv))
                    .collect();
                for i in 0..active.len() {
                    for j in (i + 1)..active.len() {
                        let opp = active[i].1 != active[j].1;
                        active_disjoint_pairs.push((active[i].0, active[j].0, opp));
                    }
                }
            }
            for (r1, r2, opposite) in active_disjoint_pairs {
                let e1 = edges_by_role
                    .get(r1)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let e2 = edges_by_role
                    .get(r2)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                // Merging the two named ends that keep the edges `p(u1, v1)`
                // and `q(u2, v2)` (or `q⁻(v2, u2)` when `opposite`) apart
                // would make them one edge of two disjoint properties. A loop
                // at `x` with an edge from or to `y` keeps `x` and `y` apart.
                for &(u1, v1) in e1 {
                    for &(u2_raw, v2_raw) in e2 {
                        let (u2, v2) = if opposite {
                            (v2_raw, u2_raw)
                        } else {
                            (u2_raw, v2_raw)
                        };
                        if u1 == u2 && v1 != v2 {
                            diff.insert(pair_key(v1, v2));
                        }
                        if v1 == v2 && u1 != u2 {
                            diff.insert(pair_key(u1, u2));
                        }
                        if u1 == v2 && v1 == u2 && u1 != v1 {
                            diff.insert(pair_key(u1, v1));
                        }
                        for ((x, loop_x), (a, b)) in [((u1, v1), (u2, v2)), ((u2, v2), (u1, v1))] {
                            if x != loop_x {
                                continue;
                            }
                            if a == x && b != x {
                                diff.insert(pair_key(x, b));
                            }
                            if b == x && a != x {
                                diff.insert(pair_key(x, a));
                            }
                        }
                    }
                }
            }
        }

        // (D4) Functional data properties on closed source `DataPropertyAssertion`s
        let mut func_data_conflict_pairs: HashSet<(usize, usize)> = HashSet::new();
        if !func_data_props.is_empty() && !closed_data_assertions.is_empty() {
            let mut by_prop: HashMap<&str, Vec<(usize, &str)>> = HashMap::new();
            for (u, p, lit) in &closed_data_assertions {
                if func_data_props.contains(p.as_str()) {
                    by_prop.entry(p.as_str()).or_default().push((*u, lit.as_str()));
                }
            }
            for list in by_prop.values() {
                for i in 0..list.len() {
                    for j in (i + 1)..list.len() {
                        let (u1, l1) = list[i];
                        let (u2, l2) = list[j];
                        if u1 != u2 && l1 != l2 {
                            let k1 = format!("__dt__val__{l1}");
                            let k2 = format!("__dt__val__{l2}");
                            match crate::frontend::datatypes::bridge_exact_value_equal(&k1, &k2) {
                                Some(false) => {
                                    diff.insert(pair_key(u1, u2));
                                    func_data_conflict_pairs.insert(pair_key(u1, u2));
                                }
                                None => {
                                    func_data_conflict_pairs.insert(pair_key(u1, u2));
                                }
                                Some(true) => {}
                            }
                        }
                    }
                }
            }
        }

        // (D5) Fixpoint propagation under functional and inverse-functional object properties
        if (!func_obj_roles.is_empty() || !inv_func_obj_roles.is_empty()) && !diff.is_empty() {
            let mut func_edges: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
            let mut inv_func_edges: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
            for &(u, ref r, v) in &proved_edge_set {
                if u < n_elems && v < n_elems {
                    if func_obj_roles.contains(r.as_str()) {
                        func_edges.entry(r.as_str()).or_default().push((u, v));
                    }
                    if inv_func_obj_roles.contains(r.as_str()) {
                        inv_func_edges.entry(r.as_str()).or_default().push((u, v));
                    }
                }
            }
            loop {
                let before = diff.len();
                for list in func_edges.values() {
                    for i in 0..list.len() {
                        for j in (i + 1)..list.len() {
                            let (u1, x1) = list[i];
                            let (u2, x2) = list[j];
                            if u1 != u2 && x1 != x2 && diff.contains(&pair_key(x1, x2)) {
                                diff.insert(pair_key(u1, u2));
                            }
                        }
                    }
                }
                for list in inv_func_edges.values() {
                    for i in 0..list.len() {
                        for j in (i + 1)..list.len() {
                            let (x1, u1) = list[i];
                            let (x2, u2) = list[j];
                            if u1 != u2 && x1 != x2 && diff.contains(&pair_key(x1, x2)) {
                                diff.insert(pair_key(u1, u2));
                            }
                        }
                    }
                }
                if diff.len() == before {
                    break;
                }
            }
        }

        // Now test every remaining pair `(u, v)` (`u < v` in `ind_elems`):
        // - If merging `u` and `v` in the full model `M_0` (`elem_classes`, `edge_set`)
        //   saturates without a clash and satisfies all clauses/cardinalities of `O`,
        //   `M_0 / (u = v)` is a verified model of `O ∪ {a = b}`, proving `O ⊭ a ≠ b`!
        // - If merging `u` and `v` in the minimal entailed Horn graph `H_0`
        //   (`entailed_elem_classes`, `proved_edge_set`) derives a deterministic Horn
        //   clash (`⊥`), then `O ∪ {a = b} ⊨ ⊥` in all models, proving `O ⊨ a ≠ b`!
        // - Every other pair goes into `plan.residual_different_pairs` for the exact
        //   probe test (`P_a ⊑ ¬{b}`)!
        let refl_set: HashSet<&str> = refl_roles.iter().map(String::as_str).collect();
        let mut has_non_refl_edge = vec![false; n_total_elems];
        for &(u, ref r, v) in &edge_set {
            if u != v || !refl_set.contains(r.as_str()) {
                has_non_refl_edge[u] = true;
                has_non_refl_edge[v] = true;
            }
        }
        for &(_, ua, ub) in &neg_role_assertions {
            has_non_refl_edge[ua] = true;
            has_non_refl_edge[ub] = true;
        }
        for hv in &has_value_rules {
            if hv.target_elem < n_total_elems {
                has_non_refl_edge[hv.target_elem] = true;
            }
        }
        for cr in &concept_rules {
            if let Some(u_o) = cr.nom_merge {
                if u_o < n_total_elems {
                    has_non_refl_edge[u_o] = true;
                }
            }
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum PairVerdict {
            NotDifferent,
            HornClash,
            Undecided,
        }

        // Individuals with an asserted value of a data property that a
        // functional or at-most clause restricts. Neither structure carries
        // the asserted literal as a valued data successor (the model's data
        // elements carry no literal class on the routes that rewrite data
        // assertions as classes), so a merge that joins such an individual
        // with a different value of that property looked clash-free and the
        // plan published "not different" without a probe: `Functional(d0)`,
        // `d0(a3, 1)`, `(d0 value 2)(a5)` lost `DIFFERENT a3 a5`, and
        // `A ⊑ ≤1 d1`, `A(a0)`, `d1(a3, 2)`, `d1(a3, 3)` lost `DIFFERENT a0 a3`.
        // A merge that touches one of them is not decided here; the exact
        // residual probe decides it.
        // Clause roles and source property tokens use different spellings
        // (short frontend names, full IRIs); accept a match in any of them.
        let mut restricted_data_roles: HashSet<String> = func_data_props.clone();
        restricted_data_roles.extend(data_restricted_props.iter().cloned());
        for qf in &qual_func_rules {
            restricted_data_roles.insert(qf.role.clone());
            if let Some(abs) = f_res.iri_map.get(&qf.role) {
                restricted_data_roles.insert(abs.clone());
            }
        }
        let mut restricted_data_elem = vec![false; n_elems];
        for (u, p, _) in &closed_data_assertions {
            let short = resolve_abs_role_short(p);
            let restricted = restricted_data_roles.contains(p)
                || restricted_data_roles.contains(&short)
                || full_to_short.get(p.as_str()).is_some_and(|s| restricted_data_roles.contains(*s))
                || meta.iri_map.get(p).is_some_and(|s| restricted_data_roles.contains(s));
            if *u < n_elems && restricted {
                restricted_data_elem[*u] = true;
            }
        }
        for &u in &negative_data_elems {
            if u < n_elems {
                restricted_data_elem[u] = true;
            }
        }
        if std::env::var_os("KM_DIFF_TRACE").is_some() {
            eprintln!(
                "KM_DIFF_TRACE restricted data roles {restricted_data_roles:?} closed {closed_data_assertions:?} elements {:?}",
                (0..n_elems).filter(|&u| restricted_data_elem[u]).collect::<Vec<_>>()
            );
        }

        let clash_trace = std::env::var_os("KM_DIFF_TRACE").is_some();
        macro_rules! horn_clash {
            () => {{
                if clash_trace {
                    eprintln!("KM_DIFF_TRACE clash at abox_rows.rs:{}", line!());
                }
                PairVerdict::HornClash
            }};
        }
        let check_dt_val_clash = |c_set: &HashSet<String>, horn_only: bool| -> Option<PairVerdict> {
            let vals: Vec<&str> = c_set
                .iter()
                .map(String::as_str)
                .filter(|c| c.starts_with("__dt__val__"))
                .collect();
            if vals.len() >= 2 {
                for i in 0..vals.len() {
                    for j in (i + 1)..vals.len() {
                        match crate::frontend::datatypes::bridge_exact_value_equal(vals[i], vals[j])
                        {
                            Some(false) => return Some(horn_clash!()),
                            None if !horn_only => return Some(PairVerdict::Undecided),
                            _ => {}
                        }
                    }
                }
            }
            None
        };

        // Fast concept-only saturation for pure-concept individual elements `(u, v)`
        // that have no non-reflexive edges.
        // The structure `M_0` is a model only where every element meets the
        // disjunctive rules. The Skolem elements this plan adds carry their
        // fillers but no choice of a disjunction (`C ⊑ {a1, a3}` on the two
        // successors of `≥ 2 s5.C`), so a merge that keeps such a structure
        // proves no model either: the model test may then only say undecided.
        let model_disjunction_gap = (0..elem_classes.len()).any(|z| {
            concept_rules.iter().any(|cr| {
                cr.heads.len() >= 2
                    && cr.body.iter().all(|b| elem_classes[z].contains(b))
                    && !cr.heads.iter().any(|h| elem_classes[z].contains(h))
            })
        });
        let test_pure_concept_merge = |u: usize, v: usize, horn_only: bool| -> PairVerdict {
            let base = if horn_only {
                &entailed_elem_classes
            } else {
                &elem_classes
            };
            let mut merged: HashSet<String> = base[u]
                .iter()
                .chain(base[v].iter())
                .filter(|c| !c.starts_with("__nom__"))
                .cloned()
                .collect();
            for ind in elem_inds[u].iter().chain(elem_inds[v].iter()) {
                merged.insert(format!("__nom__{ind}"));
            }
            let neg_merged: HashSet<&str> = elem_neg_classes[u]
                .iter()
                .chain(elem_neg_classes[v].iter())
                .map(String::as_str)
                .collect();
            let mut work: Vec<String> = merged.iter().cloned().collect();
            for &idx in &empty_body_concept_rules {
                let cr = &concept_rules[idx];
                if cr.heads.is_empty() && cr.nom_merge.is_none() {
                    return horn_clash!();
                }
                if let Some(u_o) = cr.nom_merge {
                    if u_o != u && u_o != v {
                        return PairVerdict::Undecided;
                    }
                } else if cr.heads.len() == 1 {
                    let h = &cr.heads[0];
                    if merged.insert(h.clone()) {
                        work.push(h.clone());
                    }
                } else if !horn_only && !cr.heads.iter().any(|h| merged.contains(h)) {
                    return PairVerdict::Undecided;
                }
            }
            while let Some(c) = work.pop() {
                if let Some(sups) = subs_map.get(&c) {
                    for sup in sups {
                        if merged.insert(sup.clone()) {
                            work.push(sup.clone());
                        }
                    }
                }
                if let Some(indices) = concept_rules_by_trigger.get(&c) {
                    for &idx in indices {
                        let cr = &concept_rules[idx];
                        if cr.body.iter().all(|b| merged.contains(b)) {
                            if cr.heads.is_empty() && cr.nom_merge.is_none() {
                                return horn_clash!();
                            }
                            if let Some(u_o) = cr.nom_merge {
                                if u_o != u && u_o != v {
                                    return PairVerdict::Undecided;
                                }
                            } else if cr.heads.len() == 1 {
                                let h = &cr.heads[0];
                                if let Some(pub_i) = h.strip_prefix("__nom__") {
                                    if !elem_inds[u].iter().any(|x| x == pub_i)
                                        && !elem_inds[v].iter().any(|x| x == pub_i)
                                    {
                                        return PairVerdict::Undecided;
                                    }
                                }
                                if merged.insert(h.clone()) {
                                    work.push(h.clone());
                                }
                            } else if !horn_only && !cr.heads.iter().any(|h| merged.contains(h)) {
                                return PairVerdict::Undecided;
                            }
                        }
                    }
                }
            }
            for &nc in &neg_merged {
                if merged.contains(nc) {
                    return horn_clash!();
                }
            }
            if let Some(v_dt) = check_dt_val_clash(&merged, horn_only) {
                return v_dt;
            }
            for c in &merged {
                if let Some(indices) = hv_rules_by_trigger.get(c) {
                    for &idx in indices {
                        if has_value_rules[idx].body.iter().all(|b| merged.contains(b)) {
                            return PairVerdict::Undecided;
                        }
                    }
                }
                if let Some(indices) = skolem_by_trigger.get(c) {
                    for &idx in indices {
                        if skolem_vec[idx].1.body.iter().all(|b| merged.contains(b)) {
                            return PairVerdict::Undecided;
                        }
                    }
                }
            }
            if !empty_body_hv_rules.is_empty() {
                return PairVerdict::Undecided;
            }
            if !horn_only {
                let touches_blocked = active_blocked
                    .iter()
                    .any(|&(b, blk)| b == u || b == v || blk == u || blk == v);
                if has_unhandled_clause || touches_blocked {
                    return PairVerdict::Undecided;
                }
                for c in &merged {
                    if let Some(indices) = cards_by_marker.get(c) {
                        for &idx in indices {
                            let card = &f_res.cardinalities[idx];
                            if card.min && card.n >= 1 {
                                return PairVerdict::Undecided;
                            }
                        }
                    }
                }
            }
            if restricted_data_elem[u] || restricted_data_elem[v] || (!horn_only && model_disjunction_gap) {
                return PairVerdict::Undecided;
            }
            PairVerdict::NotDifferent
        };

        let mut adj_edges_m: Vec<Vec<(usize, String, usize)>> = vec![Vec::new(); n_total_elems];
        for e in &edge_set {
            adj_edges_m[e.0].push(e.clone());
            if e.2 != e.0 {
                adj_edges_m[e.2].push(e.clone());
            }
        }
        let mut adj_edges_h: Vec<Vec<(usize, String, usize)>> = vec![Vec::new(); n_total_elems];
        for e in &proved_edge_set {
            adj_edges_h[e.0].push(e.clone());
            if e.2 != e.0 {
                adj_edges_h[e.2].push(e.clone());
            }
        }
        // Concept -> `(role_short, inv)` pairs where gaining that concept on `z`
        // can make `z` match a qualified at-most cardinality filler on a
        // neighbour connected to `z` by `(role_short, inv)` (OLDER-2).
        let mut qual_filler_roles: HashMap<String, Vec<(String, bool)>> = HashMap::new();
        for qf in &qual_func_rules {
            for b in &qf.body_y {
                let entry = qual_filler_roles.entry(b.clone()).or_default();
                let pair = (qf.role.clone(), qf.inv);
                if !entry.contains(&pair) {
                    entry.push(pair);
                }
            }
        }
        add_card_qual_filler_roles(
            &f_res.cardinalities,
            &canon_role,
            &canon_concept,
            &mut qual_filler_roles,
        );

        // Precompute incremental RBox closure tables for `test_graph_merge`:
        // - `one_step_rbox_rows`: unary rules (`subrole`/`inverse`/`symmetric`)
        //   used to close newly added `extra_edges` in `O(|new_extra|)`.
        // - `comp_rbox_rows`: composite rules (`transitive`/`chain`/`chain-n`)
        //   plus upward-closed unary rules on `comp_relevant_roles`.
        // - `comp_adj_bit_pairs` + `in_bits_*`/`out_bits_*`: exact directional
        //   joinability check so merging `(keep, drop_el)` triggers composite
        //   closure ONLY when an incoming `r1`-edge meets an outgoing `r2`-edge
        //   across the merged pair for some adjacent composite pair `(r1, r2)`.
        fn base_role_of(r: &str) -> (&str, bool) {
            if let Some(b) = r.strip_prefix("__inv__") {
                (b, true)
            } else {
                (r, false)
            }
        }
        let has_any_neg_class = elem_neg_classes.iter().any(|s| !s.is_empty());
        let mut one_step_rbox_rows: Vec<Vec<String>> = Vec::new();
        let mut comp_body_roles: HashSet<String> = HashSet::new();
        let mut comp_relevant_roles: HashSet<String> = HashSet::new();
        let mut comp_adj_dir_pairs: Vec<((String, bool), (String, bool))> = Vec::new();
        let mut trans_roles: Vec<String> = Vec::new();
        let mut has_chain_rbox = false;
        for row in &meta.rbox {
            match row.first().map(String::as_str) {
                Some("subrole" | "sub-role") if row.len() >= 3 => {
                    one_step_rbox_rows.push(row.clone());
                }
                Some("inverse") if row.len() >= 3 => {
                    one_step_rbox_rows.push(row.clone());
                }
                Some("symmetric-role") if row.len() >= 2 => {
                    one_step_rbox_rows.push(row.clone());
                }
                Some("fenced") if row.len() >= 3 && row[1] == "symmetric-role" => {
                    one_step_rbox_rows.push(row.clone());
                }
                Some("transitive") if row.len() >= 2 => {
                    let (b, _) = base_role_of(&row[1]);
                    comp_body_roles.insert(b.to_string());
                    comp_relevant_roles.insert(b.to_string());
                    comp_adj_dir_pairs.push(((b.to_string(), false), (b.to_string(), false)));
                    if !trans_roles.iter().any(|x| x == b) {
                        trans_roles.push(b.to_string());
                    }
                }
                Some("chain") if row.len() >= 4 => {
                    has_chain_rbox = true;
                    let (b1, inv1) = base_role_of(&row[1]);
                    let (b2, inv2) = base_role_of(&row[2]);
                    let (bs, _) = base_role_of(&row[3]);
                    comp_body_roles.insert(b1.to_string());
                    comp_body_roles.insert(b2.to_string());
                    comp_relevant_roles.insert(b1.to_string());
                    comp_relevant_roles.insert(b2.to_string());
                    comp_relevant_roles.insert(bs.to_string());
                    comp_adj_dir_pairs.push(((b1.to_string(), inv1), (b2.to_string(), inv2)));
                }
                Some("chain-n") if row.len() >= 4 => {
                    has_chain_rbox = true;
                    let (bs, _) = base_role_of(&row[1]);
                    comp_relevant_roles.insert(bs.to_string());
                    let steps = &row[2..];
                    for step in steps {
                        let (b, _) = base_role_of(step);
                        comp_body_roles.insert(b.to_string());
                        comp_relevant_roles.insert(b.to_string());
                    }
                    for w in steps.windows(2) {
                        let (b1, inv1) = base_role_of(&w[0]);
                        let (b2, inv2) = base_role_of(&w[1]);
                        comp_adj_dir_pairs
                            .push(((b1.to_string(), inv1), (b2.to_string(), inv2)));
                    }
                }
                _ => {}
            }
        }
        loop {
            let before = comp_relevant_roles.len();
            for row in &one_step_rbox_rows {
                match row.first().map(String::as_str) {
                    Some("subrole" | "sub-role") if row.len() >= 3 => {
                        let (bsub, _) = base_role_of(&row[1]);
                        let (bsup, _) = base_role_of(&row[2]);
                        if comp_relevant_roles.contains(bsub) {
                            comp_relevant_roles.insert(bsup.to_string());
                        }
                    }
                    Some("inverse") if row.len() >= 3 => {
                        let (b1, _) = base_role_of(&row[1]);
                        let (b2, _) = base_role_of(&row[2]);
                        if comp_relevant_roles.contains(b1) || comp_relevant_roles.contains(b2) {
                            comp_relevant_roles.insert(b1.to_string());
                            comp_relevant_roles.insert(b2.to_string());
                        }
                    }
                    _ => {}
                }
            }
            if comp_relevant_roles.len() == before {
                break;
            }
        }
        let mut comp_rbox_rows: Vec<Vec<String>> = Vec::new();
        if !comp_adj_dir_pairs.is_empty() {
            for row in &meta.rbox {
                match row.first().map(String::as_str) {
                    Some("transitive") if row.len() >= 2 => comp_rbox_rows.push(row.clone()),
                    Some("chain" | "chain-n") if row.len() >= 4 => {
                        comp_rbox_rows.push(row.clone())
                    }
                    Some("subrole" | "sub-role") if row.len() >= 3 => {
                        let (bsub, _) = base_role_of(&row[1]);
                        if comp_relevant_roles.contains(bsub) {
                            comp_rbox_rows.push(row.clone());
                        }
                    }
                    Some("inverse") if row.len() >= 3 => {
                        let (b1, _) = base_role_of(&row[1]);
                        let (b2, _) = base_role_of(&row[2]);
                        if comp_relevant_roles.contains(b1) || comp_relevant_roles.contains(b2) {
                            comp_rbox_rows.push(row.clone());
                        }
                    }
                    Some("symmetric-role") if row.len() >= 2 => {
                        let (b, _) = base_role_of(&row[1]);
                        if comp_relevant_roles.contains(b) {
                            comp_rbox_rows.push(row.clone());
                        }
                    }
                    Some("fenced") if row.len() >= 3 && row[1] == "symmetric-role" => {
                        let (b, _) = base_role_of(&row[2]);
                        if comp_relevant_roles.contains(b) {
                            comp_rbox_rows.push(row.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut comp_dir_bit: HashMap<(String, bool), u64> = HashMap::new();
        let mut comp_dir_overflow = false;
        let mut comp_adj_bit_pairs: Vec<(u64, u64)> = Vec::new();
        for (d1, d2) in &comp_adj_dir_pairs {
            let mut get_bit = |d: &(String, bool)| -> Option<u64> {
                if let Some(&b) = comp_dir_bit.get(d) {
                    return Some(b);
                }
                let next = comp_dir_bit.len();
                if next >= 64 {
                    comp_dir_overflow = true;
                    return None;
                }
                let bit = 1u64 << next;
                comp_dir_bit.insert(d.clone(), bit);
                Some(bit)
            };
            if let (Some(b1), Some(b2)) = (get_bit(d1), get_bit(d2)) {
                if !comp_adj_bit_pairs.contains(&(b1, b2)) {
                    comp_adj_bit_pairs.push((b1, b2));
                }
            }
        }
        let trans_role_set: HashSet<String> = trans_roles.iter().cloned().collect();
        let use_delta_trans = !trans_roles.is_empty() && !has_chain_rbox && !comp_dir_overflow;
        let trans_role_bits: Vec<(String, u64)> = if use_delta_trans {
            trans_roles
                .iter()
                .filter_map(|t| {
                    comp_dir_bit
                        .get(&(t.clone(), false))
                        .map(|&b| (t.clone(), b))
                })
                .collect()
        } else {
            Vec::new()
        };
        let build_comp_index = |edges: &HashSet<(usize, String, usize)>| {
            let mut comp_edges: Vec<(usize, String, usize)> = Vec::new();
            let mut in_bits: Vec<u64> = vec![0; n_total_elems];
            let mut out_bits: Vec<u64> = vec![0; n_total_elems];
            let mut has_comp: Vec<bool> = vec![false; n_total_elems];
            let mut trans_in: Vec<HashMap<String, Vec<usize>>> = if use_delta_trans {
                vec![HashMap::new(); n_total_elems]
            } else {
                Vec::new()
            };
            let mut trans_out: Vec<HashMap<String, Vec<usize>>> = if use_delta_trans {
                vec![HashMap::new(); n_total_elems]
            } else {
                Vec::new()
            };
            if !comp_rbox_rows.is_empty() {
                for &(u, ref r, v) in edges {
                    if !use_delta_trans && comp_relevant_roles.contains(r.as_str()) {
                        comp_edges.push((u, r.clone(), v));
                        has_comp[u] = true;
                        has_comp[v] = true;
                    }
                    if use_delta_trans && trans_role_set.contains(r.as_str()) {
                        trans_out[u].entry(r.clone()).or_default().push(v);
                        trans_in[v].entry(r.clone()).or_default().push(u);
                    }
                    if !comp_dir_overflow {
                        if let Some(&b) = comp_dir_bit.get(&(r.clone(), false)) {
                            out_bits[u] |= b;
                            in_bits[v] |= b;
                        }
                        if let Some(&b) = comp_dir_bit.get(&(r.clone(), true)) {
                            out_bits[v] |= b;
                            in_bits[u] |= b;
                        }
                    }
                }
            }
            (comp_edges, in_bits, out_bits, has_comp, trans_in, trans_out)
        };
        let (comp_base_m, in_bits_m, out_bits_m, has_comp_m, trans_in_m, trans_out_m) =
            build_comp_index(&edge_set);
        let (comp_base_h, in_bits_h, out_bits_h, has_comp_h, trans_in_h, trans_out_h) =
            build_comp_index(&proved_edge_set);

        // Full quotient-graph saturation for edge-bearing pairs `(u_init, v_init)`
        let test_graph_merge = |u_init: usize,
                                v_init: usize,
                                horn_only: bool,
                                cur_diff: &HashSet<(usize, usize)>|
         -> PairVerdict {
            let mut uf: Vec<usize> = (0..n_total_elems).collect();
            fn find(uf: &mut [usize], mut x: usize) -> usize {
                while uf[x] != x {
                    uf[x] = uf[uf[x]];
                    x = uf[x];
                }
                x
            }
            let base_c = if horn_only {
                &entailed_elem_classes
            } else {
                &elem_classes
            };
            let base_e = if horn_only {
                &proved_edge_set
            } else {
                &edge_set
            };
            // Normalised ends of every base edge of a large DisjointObjectProperties
            // group, per group: the first member seen there and whether a second,
            // different member was seen. The pairwise check below consults
            // `base_e` as well as the active edges; this index gives the group
            // check the same reach.
            let mut base_group_ends: HashMap<(usize, usize, usize), (usize, bool)> = HashMap::new();
            if !disjoint_role_groups.is_empty() {
                for &(s, ref r, t) in base_e.iter() {
                    if let Some(memberships) = disjoint_group_by_role.get(r.as_str()) {
                        for &(gid, member_idx, inv) in memberships {
                            let (es, et) = if inv { (t, s) } else { (s, t) };
                            base_group_ends
                                .entry((gid, es, et))
                                .and_modify(|e| {
                                    if e.0 != member_idx {
                                        e.1 = true;
                                    }
                                })
                                .or_insert((member_idx, false));
                        }
                    }
                }
            }
            let base_adj = if horn_only {
                &adj_edges_h
            } else {
                &adj_edges_m
            };
            let base_comp_edges = if horn_only {
                &comp_base_h
            } else {
                &comp_base_m
            };
            let base_in = if horn_only { &in_bits_h } else { &in_bits_m };
            let base_out = if horn_only { &out_bits_h } else { &out_bits_m };
            let base_has_comp = if horn_only { &has_comp_h } else { &has_comp_m };
            let base_trans_in = if horn_only { &trans_in_h } else { &trans_in_m };
            let base_trans_out = if horn_only { &trans_out_h } else { &trans_out_m };

            // Copy-on-write element concept sets: only modified elements are cloned
            let mut c_overrides: HashMap<usize, HashSet<String>> = HashMap::new();
            let mut dirty_elems: HashSet<usize> = HashSet::new();
            let mut all_dirty_elems: HashSet<usize> = HashSet::new();
            let dirty_qual_predecessors = |el: usize,
                                           added_concept: &str,
                                           uf: &mut [usize],
                                           class_members: &HashMap<usize, Vec<usize>>,
                                           extra_edges: &HashSet<(usize, String, usize)>,
                                           all_dirty: &mut HashSet<usize>| {
                let Some(role_specs) = qual_filler_roles.get(added_concept) else {
                    return;
                };
                let root = find(uf, el);
                let single = [root];
                let members: &[usize] = class_members
                    .get(&root)
                    .map(Vec::as_slice)
                    .unwrap_or(&single);
                for &(ref q_role, q_inv) in role_specs {
                    for &m in members {
                        for &(s, ref r, t) in &base_adj[m] {
                            if r != q_role {
                                continue;
                            }
                            let rs = find(uf, s);
                            let rt = find(uf, t);
                            let owner = if q_inv {
                                if rs == root { Some(rt) } else { None }
                            } else if rt == root {
                                Some(rs)
                            } else {
                                None
                            };
                            if let Some(nb) = owner {
                                all_dirty.insert(nb);
                                if let Some(nb_members) = class_members.get(&nb) {
                                    for &nm in nb_members {
                                        all_dirty.insert(nm);
                                    }
                                }
                            }
                        }
                    }
                    for &(s, ref r, t) in extra_edges {
                        if r != q_role {
                            continue;
                        }
                        let rs = find(uf, s);
                        let rt = find(uf, t);
                        let owner = if q_inv {
                            if rs == root { Some(rt) } else { None }
                        } else if rt == root {
                            Some(rs)
                        } else {
                            None
                        };
                        if let Some(nb) = owner {
                            all_dirty.insert(nb);
                            if let Some(nb_members) = class_members.get(&nb) {
                                for &nm in nb_members {
                                    all_dirty.insert(nm);
                                }
                            }
                        }
                    }
                }
            };
            let mut extra_edges: HashSet<(usize, String, usize)> = HashSet::new();
            let mut cur_in: HashMap<usize, u64> = HashMap::new();
            let mut cur_out: HashMap<usize, u64> = HashMap::new();
            let mut delta_trans_queue: Vec<(usize, String, usize)> = Vec::new();
            let mut extra_trans_in: HashMap<(usize, String), Vec<usize>> = HashMap::new();
            let mut extra_trans_out: HashMap<(usize, String), Vec<usize>> = HashMap::new();
            let record_edge_bits = |u: usize,
                                    r: &str,
                                    v: usize,
                                    cur_in: &mut HashMap<usize, u64>,
                                    cur_out: &mut HashMap<usize, u64>| {
                if comp_rbox_rows.is_empty() || comp_dir_overflow {
                    return;
                }
                if let Some(&b) = comp_dir_bit.get(&(r.to_string(), false)) {
                    let e_out = cur_out.entry(u).or_insert_with(|| base_out[u]);
                    *e_out |= b;
                    let e_in = cur_in.entry(v).or_insert_with(|| base_in[v]);
                    *e_in |= b;
                }
                if let Some(&b) = comp_dir_bit.get(&(r.to_string(), true)) {
                    let e_out = cur_out.entry(v).or_insert_with(|| base_out[v]);
                    *e_out |= b;
                    let e_in = cur_in.entry(u).or_insert_with(|| base_in[u]);
                    *e_in |= b;
                }
            };

            let mut merge_queue: Vec<(usize, usize)> = vec![(u_init, v_init)];
            // Members of each union-find class with more than one element.
            let mut class_members: HashMap<usize, Vec<usize>> = HashMap::new();
            let mut pending_comp_close = false;
            // Roots whose class contains an individual of `restricted_data_elem`.
            let mut restricted_roots: HashSet<usize> = HashSet::new();
            let mut merged_restricted_data = false;
            // The step bound only guards against a runaway loop. A merge that
            // has not reached its fixpoint within it proves nothing either way:
            // falling through used to return `NotDifferent` for an unsaturated
            // quotient, which silently dropped a `DIFFERENT` row. Such a pair
            // is now `Undecided` and goes to the exact residual probe.
            let mut saturated = false;
            for _step in 0..GRAPH_MERGE_MAX_STEPS {
                let mut need_comp_close = pending_comp_close;
                pending_comp_close = false;
                while let Some((a, b)) = merge_queue.pop() {
                    let ra = find(&mut uf, a);
                    let rb = find(&mut uf, b);
                    if ra == rb {
                        continue;
                    }
                    let (keep, drop_el) = (ra.min(rb), ra.max(rb));
                    // The classes being joined, not just their roots, must be
                    // free of a proved difference: after `u = v` the root of
                    // `{u, v}` stands for both, and a later merge with `w`
                    // clashes when `w != v` is proved even if `w != u` is not
                    // (g8301_366: `a2 = a4`, then `≤ 1 r1` merges `a7` into
                    // the class, and `a7 != a2` is asserted).
                    let mk = class_members.remove(&keep).unwrap_or_else(|| vec![keep]);
                    let md = class_members.remove(&drop_el).unwrap_or_else(|| vec![drop_el]);
                    let proved_apart = mk.iter().filter(|&&x| x < n_elems).any(|&x| {
                        md.iter().filter(|&&y| y < n_elems).any(|&y| {
                            cur_diff.contains(&pair_key(x, y))
                                || func_data_conflict_pairs.contains(&pair_key(x, y))
                        })
                    });
                    // A merge also joins two successors of each neighbour, so
                    // the neighbours face the Skolem inequality test below
                    // (`≥ 2 s.C` at `a0` with `C ⊑ {a1, a3}` keeps `a1` and
                    // `a3` apart although neither carries the restriction).
                    for &(s, _, t) in base_adj[keep].iter().chain(base_adj[drop_el].iter()) {
                        all_dirty_elems.insert(s);
                        all_dirty_elems.insert(t);
                        all_dirty_elems.insert(find(&mut uf, s));
                        all_dirty_elems.insert(find(&mut uf, t));
                    }
                    if proved_apart {
                        return if horn_only {
                            horn_clash!()
                        } else {
                            PairVerdict::Undecided
                        };
                    }
                    if !comp_rbox_rows.is_empty() {
                        if use_delta_trans {
                            let in_k = cur_in.get(&keep).copied().unwrap_or(base_in[keep]);
                            let out_k = cur_out.get(&keep).copied().unwrap_or(base_out[keep]);
                            let in_d = cur_in.remove(&drop_el).unwrap_or(base_in[drop_el]);
                            let out_d = cur_out.remove(&drop_el).unwrap_or(base_out[drop_el]);
                            if (in_k != 0 && out_d != 0) || (in_d != 0 && out_k != 0) {
                                for &(ref t_role, bit) in &trans_role_bits {
                                    if (in_k & bit) != 0 && (out_d & bit) != 0 {
                                        let mut ins: Vec<usize> = Vec::new();
                                        for &m in &mk {
                                            if let Some(v) = base_trans_in[m].get(t_role) {
                                                for &x in v {
                                                    ins.push(find(&mut uf, x));
                                                }
                                            }
                                            if let Some(v) = extra_trans_in.get(&(m, t_role.clone())) {
                                                for &x in v {
                                                    ins.push(find(&mut uf, x));
                                                }
                                            }
                                        }
                                        ins.sort_unstable();
                                        ins.dedup();
                                        let mut outs: Vec<usize> = Vec::new();
                                        for &m in &md {
                                            if let Some(v) = base_trans_out[m].get(t_role) {
                                                for &y in v {
                                                    outs.push(find(&mut uf, y));
                                                }
                                            }
                                            if let Some(v) = extra_trans_out.get(&(m, t_role.clone())) {
                                                for &y in v {
                                                    outs.push(find(&mut uf, y));
                                                }
                                            }
                                        }
                                        outs.sort_unstable();
                                        outs.dedup();
                                        for &x in &ins {
                                            for &y in &outs {
                                                delta_trans_queue.push((x, t_role.clone(), y));
                                            }
                                        }
                                        if !ins.is_empty() && !outs.is_empty() {
                                            need_comp_close = true;
                                        }
                                    }
                                    if (in_d & bit) != 0 && (out_k & bit) != 0 {
                                        let mut ins: Vec<usize> = Vec::new();
                                        for &m in &md {
                                            if let Some(v) = base_trans_in[m].get(t_role) {
                                                for &x in v {
                                                    ins.push(find(&mut uf, x));
                                                }
                                            }
                                            if let Some(v) = extra_trans_in.get(&(m, t_role.clone())) {
                                                for &x in v {
                                                    ins.push(find(&mut uf, x));
                                                }
                                            }
                                        }
                                        ins.sort_unstable();
                                        ins.dedup();
                                        let mut outs: Vec<usize> = Vec::new();
                                        for &m in &mk {
                                            if let Some(v) = base_trans_out[m].get(t_role) {
                                                for &y in v {
                                                    outs.push(find(&mut uf, y));
                                                }
                                            }
                                            if let Some(v) = extra_trans_out.get(&(m, t_role.clone())) {
                                                for &y in v {
                                                    outs.push(find(&mut uf, y));
                                                }
                                            }
                                        }
                                        outs.sort_unstable();
                                        outs.dedup();
                                        for &x in &ins {
                                            for &y in &outs {
                                                delta_trans_queue.push((x, t_role.clone(), y));
                                            }
                                        }
                                        if !ins.is_empty() && !outs.is_empty() {
                                            need_comp_close = true;
                                        }
                                    }
                                }
                            }
                            let merged_in = in_k | in_d;
                            let merged_out = out_k | out_d;
                            if merged_in != base_in[keep] {
                                cur_in.insert(keep, merged_in);
                            }
                            if merged_out != base_out[keep] {
                                cur_out.insert(keep, merged_out);
                            }
                        } else if comp_dir_overflow {
                            if base_has_comp[keep]
                                || base_has_comp[drop_el]
                                || !extra_edges.is_empty()
                            {
                                need_comp_close = true;
                            }
                        } else {
                            let in_k = cur_in.get(&keep).copied().unwrap_or(base_in[keep]);
                            let out_k = cur_out.get(&keep).copied().unwrap_or(base_out[keep]);
                            let in_d = cur_in.remove(&drop_el).unwrap_or(base_in[drop_el]);
                            let out_d = cur_out.remove(&drop_el).unwrap_or(base_out[drop_el]);
                            if !need_comp_close
                                && ((in_k != 0 && out_d != 0) || (in_d != 0 && out_k != 0))
                            {
                                for &(b1, b2) in &comp_adj_bit_pairs {
                                    if ((in_k & b1) != 0 && (out_d & b2) != 0)
                                        || ((in_d & b1) != 0 && (out_k & b2) != 0)
                                    {
                                        need_comp_close = true;
                                        break;
                                    }
                                }
                            }
                            let merged_in = in_k | in_d;
                            let merged_out = out_k | out_d;
                            if merged_in != base_in[keep] {
                                cur_in.insert(keep, merged_in);
                            }
                            if merged_out != base_out[keep] {
                                cur_out.insert(keep, merged_out);
                            }
                        }
                    }
                    let mut joined = mk;
                    joined.extend(md);
                    class_members.insert(keep, joined);
                    let restricted = |x: usize, roots: &HashSet<usize>| {
                        (x < n_elems && restricted_data_elem[x]) || roots.contains(&x)
                    };
                    if restricted(keep, &restricted_roots) || restricted(drop_el, &restricted_roots) {
                        merged_restricted_data = true;
                        restricted_roots.insert(keep);
                    }
                    uf[drop_el] = keep;
                    let drop_c: HashSet<String> = c_overrides
                        .remove(&drop_el)
                        .unwrap_or_else(|| base_c[drop_el].clone());
                    let keep_set = c_overrides
                        .entry(keep)
                        .or_insert_with(|| base_c[keep].clone());
                    keep_set.extend(drop_c);
                    dirty_elems.insert(keep);
                    all_dirty_elems.insert(keep);
                    all_dirty_elems.insert(drop_el);
                }

                // Close composite RBox edges incrementally: O(deg(keep)*deg(drop))
                // delta closure for pure-transitive RBoxes, or composite-role-only
                // subgraph closure when role chains are present.
                if need_comp_close && !comp_rbox_rows.is_empty() {
                    if use_delta_trans {
                        let mut delta_seen: HashSet<(usize, String, usize)> = HashSet::new();
                        while let Some((u0, r, v0)) = delta_trans_queue.pop() {
                            let u = find(&mut uf, u0);
                            let v = find(&mut uf, v0);
                            let seed = (u, r, v);
                            if !delta_seen.insert(seed.clone())
                                || base_e.contains(&seed)
                                || extra_edges.contains(&seed)
                            {
                                continue;
                            }
                            let mut unary_batch: HashSet<(usize, String, usize)> = HashSet::new();
                            unary_batch.insert(seed);
                            if !one_step_rbox_rows.is_empty()
                                && crate::engine::close_edges_under_rbox_rows(
                                    &one_step_rbox_rows,
                                    0,
                                    &mut unary_batch,
                                )
                                .is_err()
                            {
                                return PairVerdict::Undecided;
                            }
                            for ue in unary_batch {
                                let norm = (find(&mut uf, ue.0), ue.1, find(&mut uf, ue.2));
                                if !base_e.contains(&norm) && extra_edges.insert(norm.clone()) {
                                    if extra_edges.len() > 50_000 {
                                        return PairVerdict::Undecided;
                                    }
                                    record_edge_bits(
                                        norm.0,
                                        &norm.1,
                                        norm.2,
                                        &mut cur_in,
                                        &mut cur_out,
                                    );
                                    all_dirty_elems.insert(norm.0);
                                    all_dirty_elems.insert(norm.2);
                                    if trans_role_set.contains(norm.1.as_str()) {
                                        extra_trans_in
                                            .entry((norm.2, norm.1.clone()))
                                            .or_default()
                                            .push(norm.0);
                                        extra_trans_out
                                            .entry((norm.0, norm.1.clone()))
                                            .or_default()
                                            .push(norm.2);
                                        let s0 = [norm.0];
                                        let m0 = class_members
                                            .get(&norm.0)
                                            .map(Vec::as_slice)
                                            .unwrap_or(&s0);
                                        for &m in m0 {
                                            if let Some(vs) = base_trans_in[m].get(&norm.1) {
                                                for &x in vs {
                                                    delta_trans_queue.push((
                                                        x,
                                                        norm.1.clone(),
                                                        norm.2,
                                                    ));
                                                }
                                            }
                                            if let Some(vs) =
                                                extra_trans_in.get(&(m, norm.1.clone()))
                                            {
                                                for &x in vs {
                                                    delta_trans_queue.push((
                                                        x,
                                                        norm.1.clone(),
                                                        norm.2,
                                                    ));
                                                }
                                            }
                                        }
                                        let s2 = [norm.2];
                                        let m2 = class_members
                                            .get(&norm.2)
                                            .map(Vec::as_slice)
                                            .unwrap_or(&s2);
                                        for &m in m2 {
                                            if let Some(vs) = base_trans_out[m].get(&norm.1) {
                                                for &y in vs {
                                                    delta_trans_queue.push((
                                                        norm.0,
                                                        norm.1.clone(),
                                                        y,
                                                    ));
                                                }
                                            }
                                            if let Some(vs) =
                                                extra_trans_out.get(&(m, norm.1.clone()))
                                            {
                                                for &y in vs {
                                                    delta_trans_queue.push((
                                                        norm.0,
                                                        norm.1.clone(),
                                                        y,
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        let mut remapped_comp: HashSet<(usize, String, usize)> =
                            HashSet::with_capacity(base_comp_edges.len() + extra_edges.len());
                        for (s, r, t) in base_comp_edges {
                            remapped_comp.insert((find(&mut uf, *s), r.clone(), find(&mut uf, *t)));
                        }
                        for (s, r, t) in &extra_edges {
                            if comp_relevant_roles.contains(r.as_str()) {
                                remapped_comp.insert((
                                    find(&mut uf, *s),
                                    r.clone(),
                                    find(&mut uf, *t),
                                ));
                            }
                        }
                        let pre_comp = remapped_comp.clone();
                        if crate::engine::close_edges_under_rbox_rows(
                            &comp_rbox_rows,
                            0,
                            &mut remapped_comp,
                        )
                        .is_err()
                        {
                            return PairVerdict::Undecided;
                        }
                        if remapped_comp.len() > pre_comp.len() {
                            for e in remapped_comp {
                                if !pre_comp.contains(&e) {
                                    if extra_edges.insert(e.clone()) {
                                        record_edge_bits(e.0, &e.1, e.2, &mut cur_in, &mut cur_out);
                                    }
                                    all_dirty_elems.insert(e.0);
                                    all_dirty_elems.insert(e.2);
                                }
                            }
                        }
                    }
                }

                let mut active_edges: Vec<(usize, String, usize)> = Vec::new();
                let mut seen_e: HashSet<(usize, String, usize)> = HashSet::new();
                for &d in &all_dirty_elems {
                    for &(s, ref r, t) in &base_adj[d] {
                        let edge = (find(&mut uf, s), r.clone(), find(&mut uf, t));
                        if seen_e.insert(edge.clone()) {
                            active_edges.push(edge);
                        }
                    }
                }
                for (s, r, t) in &extra_edges {
                    let edge = (find(&mut uf, *s), r.clone(), find(&mut uf, *t));
                    if seen_e.insert(edge.clone()) {
                        active_edges.push(edge);
                    }
                }

                let edge_exists = |s: usize,
                                   r: &str,
                                   t: usize,
                                   se: &HashSet<(usize, String, usize)>|
                 -> bool {
                    let key = (s, r.to_string(), t);
                    se.contains(&key) || base_e.contains(&key)
                };

                // Check negative role assertions, irreflexive/asymmetric/disjoint roles
                for &(ref r, ua, ub) in &neg_role_assertions {
                    let rua = find(&mut uf, ua);
                    let rub = find(&mut uf, ub);
                    if edge_exists(rua, r, rub, &seen_e) {
                        return horn_clash!();
                    }
                }
                for &(s, ref r, t) in &active_edges {
                    if s == t && (irrefl_roles.contains(r) || asym_roles.contains(r)) {
                        return horn_clash!();
                    }
                    if s != t && asym_roles.contains(r) && edge_exists(t, r, s, &seen_e) {
                        return horn_clash!();
                    }
                }
                for (r1, r2, opposite) in &disjoint_role_pairs {
                    for &(s, ref r, t) in &active_edges {
                        let (es, et) = if *opposite { (t, s) } else { (s, t) };
                        if (r == r1 && edge_exists(es, r2, et, &seen_e))
                            || (r == r2 && edge_exists(es, r1, et, &seen_e))
                        {
                            return horn_clash!();
                        }
                    }
                }

                if !disjoint_role_groups.is_empty() {
                    let mut group_seen: HashMap<(usize, usize, usize), usize> = HashMap::new();
                    for &(s, ref r, t) in &active_edges {
                        if let Some(memberships) = disjoint_group_by_role.get(r.as_str()) {
                            for &(gid, member_idx, inv) in memberships {
                                let (es, et) = if inv { (t, s) } else { (s, t) };
                                if base_group_ends
                                    .get(&(gid, es, et))
                                    .is_some_and(|&(first, more)| more || first != member_idx)
                                {
                                    return horn_clash!();
                                }
                                if let Some(&prev_idx) = group_seen.get(&(gid, es, et)) {
                                    if prev_idx != member_idx {
                                        return horn_clash!();
                                    }
                                } else {
                                    group_seen.insert((gid, es, et), member_idx);
                                }
                            }
                        }
                    }
                }

                let mut changed = false;
                let mut step_new_extra: Vec<(usize, String, usize)> = Vec::new();
                let dirty_snap: Vec<usize> = dirty_elems
                    .drain()
                    .map(|z| find(&mut uf, z))
                    .collect();
                for z in dirty_snap {
                    if uf[z] != z {
                        continue;
                    }
                    let z_set = c_overrides
                        .entry(z)
                        .or_insert_with(|| base_c[z].clone());
                    let mut z_added_concepts: Vec<String> = Vec::new();
                    let track_qual = !qual_filler_roles.is_empty();
                    let mut st: Vec<String> = z_set.iter().cloned().collect();
                    while let Some(c) = st.pop() {
                        if let Some(sups) = subs_map.get(&c) {
                            for sup in sups {
                                if z_set.insert(sup.clone()) {
                                    st.push(sup.clone());
                                    if track_qual && qual_filler_roles.contains_key(sup) {
                                        z_added_concepts.push(sup.clone());
                                    }
                                    changed = true;
                                }
                            }
                        }
                        if let Some(indices) = concept_rules_by_trigger.get(&c) {
                            for &idx in indices {
                                let cr = &concept_rules[idx];
                                if cr.body.iter().all(|b| z_set.contains(b)) {
                                    if cr.heads.is_empty() && cr.nom_merge.is_none() {
                                        if clash_trace {
                                            let mut labels: Vec<_> = z_set.iter().collect();
                                            labels.sort();
                                            eprintln!("KM_DIFF_TRACE concept rule {:?} closes element {} {:?}", cr.body, z, labels);
                                        }
                                        return horn_clash!();
                                    }
                                    if let Some(u_o) = cr.nom_merge {
                                        let ro = find(&mut uf, u_o);
                                        if ro != z {
                                            merge_queue.push((z, ro));
                                            changed = true;
                                        }
                                    } else if cr.heads.len() == 1 {
                                        let h = &cr.heads[0];
                                        if let Some(pub_i) = h.strip_prefix("__nom__") {
                                            if let Some(&u_o) = ind_to_elem.get(pub_i) {
                                                let ro = find(&mut uf, u_o);
                                                if ro != z {
                                                    merge_queue.push((z, ro));
                                                    changed = true;
                                                }
                                            }
                                        }
                                        if z_set.insert(h.clone()) {
                                            st.push(h.clone());
                                            if track_qual && qual_filler_roles.contains_key(h) {
                                                z_added_concepts.push(h.clone());
                                            }
                                            changed = true;
                                        }
                                    } else if !horn_only
                                        && !cr.heads.iter().any(|h| z_set.contains(h))
                                    {
                                        return PairVerdict::Undecided;
                                    }
                                }
                            }
                        }
                    }
                    if let Some(v_dt) = check_dt_val_clash(z_set, horn_only) {
                        return v_dt;
                    }
                    for added in &z_added_concepts {
                        // A newly derived qualified-cardinality filler concept on
                        // `z` can trigger `<=n r.C` on a neighbour connected to
                        // `z` by `(r, inv)` (OLDER-2); mark only matching owners.
                        dirty_qual_predecessors(
                            z,
                            added,
                            &mut uf,
                            &class_members,
                            &extra_edges,
                            &mut all_dirty_elems,
                        );
                    }
                    if has_any_neg_class {
                        let single = [z];
                        let members = class_members.get(&z).map(Vec::as_slice).unwrap_or(&single);
                        for &orig in members {
                            if orig < n_elems {
                                for nc in &elem_neg_classes[orig] {
                                    if z_set.contains(nc) {
                                        return horn_clash!();
                                    }
                                }
                            }
                        }
                    }
                    let z_concepts: Vec<String> = z_set.iter().cloned().collect();
                    for c in &z_concepts {
                        if singleton_concepts.contains(c) {
                            for other in 0..n_total_elems {
                                let ro = find(&mut uf, other);
                                if ro != z {
                                    let has_c = c_overrides
                                        .get(&ro)
                                        .unwrap_or(&base_c[ro])
                                        .contains(c);
                                    if has_c {
                                        merge_queue.push((z, ro));
                                        changed = true;
                                    }
                                }
                            }
                        }
                        if let Some(indices) = hv_rules_by_trigger.get(c) {
                            let z_cur = c_overrides.get(&z).unwrap_or(&base_c[z]);
                            for &idx in indices {
                                let hv = &has_value_rules[idx];
                                if hv.target_elem < n_total_elems
                                    && hv.body.iter().all(|b| z_cur.contains(b))
                                {
                                    let rt = find(&mut uf, hv.target_elem);
                                    let edge = if hv.inv {
                                        (rt, hv.role.clone(), z)
                                    } else {
                                        (z, hv.role.clone(), rt)
                                    };
                                    if !seen_e.contains(&edge)
                                        && !base_e.contains(&edge)
                                        && extra_edges.insert(edge.clone())
                                    {
                                        seen_e.insert(edge.clone());
                                        active_edges.push(edge.clone());
                                        step_new_extra.push(edge.clone());
                                        all_dirty_elems.insert(edge.0);
                                        all_dirty_elems.insert(edge.2);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    if !class_has_self.is_empty() {
                        let z_cur = c_overrides.get(&z).unwrap_or(&base_c[z]);
                        if !z_cur.contains(crate::frontend::sorts::DATA_SORT) {
                            for (body, r_short) in &class_has_self {
                                if body.iter().all(|b| z_cur.contains(b)) {
                                    let edge = (z, r_short.clone(), z);
                                    if !seen_e.contains(&edge)
                                        && !base_e.contains(&edge)
                                        && extra_edges.insert(edge.clone())
                                    {
                                        seen_e.insert(edge.clone());
                                        active_edges.push(edge.clone());
                                        step_new_extra.push(edge);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }

                // Role rules over active edges
                for i_edge in 0..active_edges.len() {
                    let (u, ref r, v) = active_edges[i_edge].clone();
                    let Some(indices) = role_rules_by_role.get(r) else {
                        continue;
                    };
                    // The rbox closure puts the loops of a reflexive property,
                    // and of the roles it implies (inverses, internal chain
                    // roles), on every element, data values included. These
                    // properties relate objects only, and a data value has no
                    // other loop, so a loop on a data value is no edge and must
                    // not meet the sort clash `r(x, y) ∧ D(x) → ⊥`.
                    if u == v
                        && c_overrides
                            .get(&u)
                            .unwrap_or(&base_c[u])
                            .contains(crate::frontend::sorts::DATA_SORT)
                    {
                        continue;
                    }
                    for &idx in indices {
                        let rr = &role_rules[idx];
                        if rr.self_only && u != v {
                            continue;
                        }
                        let u_has_body = {
                            let u_set = c_overrides.get(&u).unwrap_or(&base_c[u]);
                            rr.body_x.iter().all(|b| u_set.contains(b))
                        };
                        if !u_has_body {
                            continue;
                        }
                        let v_has_body = {
                            let v_set = c_overrides.get(&v).unwrap_or(&base_c[v]);
                            rr.body_y.iter().all(|b| v_set.contains(b))
                        };
                        if !v_has_body {
                            continue;
                        }
                        match &rr.action {
                            RoleHeadAction::Clash => return horn_clash!(),
                            RoleHeadAction::AddX(d) => {
                                if let Some(pub_i) = d.strip_prefix("__nom__") {
                                    if let Some(&u_o) = ind_to_elem.get(pub_i) {
                                        let ro = find(&mut uf, u_o);
                                        if ro != u {
                                            merge_queue.push((u, ro));
                                            changed = true;
                                        }
                                    }
                                }
                                let u_set = c_overrides
                                    .entry(u)
                                    .or_insert_with(|| base_c[u].clone());
                                if u_set.insert(d.clone()) {
                                    dirty_elems.insert(u);
                                    all_dirty_elems.insert(u);
                                    if !qual_filler_roles.is_empty() {
                                        dirty_qual_predecessors(
                                            u,
                                            d,
                                            &mut uf,
                                            &class_members,
                                            &extra_edges,
                                            &mut all_dirty_elems,
                                        );
                                    }
                                    changed = true;
                                }
                            }
                            RoleHeadAction::AddY(d) => {
                                if let Some(pub_i) = d.strip_prefix("__nom__") {
                                    if let Some(&u_o) = ind_to_elem.get(pub_i) {
                                        let ro = find(&mut uf, u_o);
                                        if ro != v {
                                            merge_queue.push((v, ro));
                                            changed = true;
                                        }
                                    }
                                }
                                let v_set = c_overrides
                                    .entry(v)
                                    .or_insert_with(|| base_c[v].clone());
                                if v_set.insert(d.clone()) {
                                    dirty_elems.insert(v);
                                    all_dirty_elems.insert(v);
                                    if !qual_filler_roles.is_empty() {
                                        dirty_qual_predecessors(
                                            v,
                                            d,
                                            &mut uf,
                                            &class_members,
                                            &extra_edges,
                                            &mut all_dirty_elems,
                                        );
                                    }
                                    changed = true;
                                }
                            }
                            RoleHeadAction::AddRole(s, inv) => {
                                let edge = if *inv {
                                    (v, s.clone(), u)
                                } else {
                                    (u, s.clone(), v)
                                };
                                if !seen_e.contains(&edge)
                                    && !base_e.contains(&edge)
                                    && extra_edges.insert(edge.clone())
                                {
                                    seen_e.insert(edge.clone());
                                    step_new_extra.push(edge.clone());
                                    all_dirty_elems.insert(edge.0);
                                    all_dirty_elems.insert(edge.2);
                                    changed = true;
                                }
                            }
                            RoleHeadAction::MergeXY => {
                                if u != v {
                                    merge_queue.push((u, v));
                                    changed = true;
                                }
                            }
                            RoleHeadAction::MergeXElem(u_o) => {
                                let ro = find(&mut uf, *u_o);
                                if u != ro {
                                    merge_queue.push((u, ro));
                                    changed = true;
                                }
                            }
                            RoleHeadAction::MergeYElem(u_o) => {
                                let ro = find(&mut uf, *u_o);
                                if v != ro {
                                    merge_queue.push((v, ro));
                                    changed = true;
                                }
                            }
                            RoleHeadAction::Disj(disj) => {
                                if !horn_only {
                                    let u_set = c_overrides.get(&u).unwrap_or(&base_c[u]);
                                    let v_set = c_overrides.get(&v).unwrap_or(&base_c[v]);
                                    if !disj.iter().any(|(is_y, c)| {
                                        if *is_y {
                                            v_set.contains(c)
                                        } else {
                                            u_set.contains(c)
                                        }
                                    }) {
                                        return PairVerdict::Undecided;
                                    }
                                }
                            }
                        }
                    }
                }

                // Functionality / InverseFunctionality / Qualified At-Most-N on active edges
                for r_func in &func_obj_roles {
                    let mut by_src: HashMap<usize, Vec<usize>> = HashMap::new();
                    for &(s, ref r, t) in &active_edges {
                        if r == r_func {
                            by_src.entry(s).or_default().push(t);
                        }
                    }
                    for tgts in by_src.values() {
                        for w in tgts.windows(2) {
                            if w[0] != w[1] {
                                merge_queue.push((w[0], w[1]));
                                changed = true;
                            }
                        }
                    }
                }
                for r_ifunc in &inv_func_obj_roles {
                    let mut by_tgt: HashMap<usize, Vec<usize>> = HashMap::new();
                    for &(s, ref r, t) in &active_edges {
                        if r == r_ifunc {
                            by_tgt.entry(t).or_default().push(s);
                        }
                    }
                    for srcs in by_tgt.values() {
                        for w in srcs.windows(2) {
                            if w[0] != w[1] {
                                merge_queue.push((w[0], w[1]));
                                changed = true;
                            }
                        }
                    }
                }
                for qf in &qual_func_rules {
                    for &z_raw in &all_dirty_elems {
                        let z = find(&mut uf, z_raw);
                        if uf[z] != z {
                            continue;
                        }
                        let z_set = c_overrides.get(&z).unwrap_or(&base_c[z]);
                        if !qf.body_x.iter().all(|b| z_set.contains(b)) {
                            continue;
                        }
                        let mut matches: Vec<usize> = active_edges
                            .iter()
                            .filter_map(|(s, r, t)| {
                                if r != &qf.role {
                                    return None;
                                }
                                let other = if qf.inv {
                                    if *t == z { Some(*s) } else { None }
                                } else if *s == z {
                                    Some(*t)
                                } else {
                                    None
                                }?;
                                let o_set = c_overrides.get(&other).unwrap_or(&base_c[other]);
                                qf.body_y.iter().all(|b| o_set.contains(b)).then_some(other)
                            })
                            .collect();
                        matches.sort_unstable();
                        matches.dedup();
                        if matches.len() > qf.max_n {
                            if qf.max_n == 1 {
                                for w in matches.windows(2) {
                                    merge_queue.push((w[0], w[1]));
                                    changed = true;
                                }
                            } else if !horn_only {
                                return PairVerdict::Undecided;
                            } else {
                                let all_pairwise_diff = (0..matches.len()).all(|i| {
                                    ((i + 1)..matches.len()).all(|j| {
                                        let a = matches[i];
                                        let b = matches[j];
                                        a < n_elems
                                            && b < n_elems
                                            && cur_diff.contains(&pair_key(a, b))
                                    })
                                });
                                if all_pairwise_diff {
                                    return horn_clash!();
                                }
                            }
                        }
                    }
                }

                // Check Skolem inequality clashes `[M(x), f1(x) = f2(x)] -> []`
                if !skolem_ineqs.is_empty() {
                    for &z_raw in &all_dirty_elems {
                        let z = find(&mut uf, z_raw);
                        let z_set = c_overrides.get(&z).unwrap_or(&base_c[z]);
                        for (b_cons, f1, f2) in &skolem_ineqs {
                            if b_cons.iter().all(|b| z_set.contains(b)) {
                                // Without the witnesses of `f1(u)` and `f2(u)`
                                // for any member `u` of the merged class (the
                                // model reused successors for them), nothing
                                // shows that the two terms stay apart: a
                                // functional or at-most merge may have joined
                                // them, so the merge proves nothing either way.
                                let mut witnessed = false;
                                let single = [z];
                                let members =
                                    class_members.get(&z).map(Vec::as_slice).unwrap_or(&single);
                                for &orig in members {
                                    if orig < n_elems {
                                        if let (Some(&w1), Some(&w2)) = (
                                            skolem_witness_of.get(&(orig, f1.clone())),
                                            skolem_witness_of.get(&(orig, f2.clone())),
                                        ) {
                                            witnessed = true;
                                            if find(&mut uf, w1) == find(&mut uf, w2) {
                                                return if horn_only {
                                                    horn_clash!()
                                                } else {
                                                    PairVerdict::Undecided
                                                };
                                            }
                                        }
                                    }
                                }
                                if !witnessed {
                                    return PairVerdict::Undecided;
                                }
                            }
                        }
                    }
                }

                if !step_new_extra.is_empty() {
                    let step_seeds: HashSet<(usize, String, usize)> = step_new_extra
                        .drain(..)
                        .map(|(s, r, t)| (find(&mut uf, s), r, find(&mut uf, t)))
                        .collect();
                    let mut closed_new = step_seeds.clone();
                    if !one_step_rbox_rows.is_empty()
                        && crate::engine::close_edges_under_rbox_rows(
                            &one_step_rbox_rows,
                            0,
                            &mut closed_new,
                        )
                        .is_err()
                    {
                        return PairVerdict::Undecided;
                    }
                    for e in closed_new {
                        let norm = (find(&mut uf, e.0), e.1, find(&mut uf, e.2));
                        let newly_added = !seen_e.contains(&norm)
                            && !base_e.contains(&norm)
                            && extra_edges.insert(norm.clone());
                        if newly_added {
                            seen_e.insert(norm.clone());
                            all_dirty_elems.insert(norm.0);
                            all_dirty_elems.insert(norm.2);
                            changed = true;
                        }
                        if newly_added || step_seeds.contains(&norm) {
                            record_edge_bits(norm.0, &norm.1, norm.2, &mut cur_in, &mut cur_out);
                            if use_delta_trans && trans_role_set.contains(norm.1.as_str()) {
                                extra_trans_in
                                    .entry((norm.2, norm.1.clone()))
                                    .or_default()
                                    .push(norm.0);
                                extra_trans_out
                                    .entry((norm.0, norm.1.clone()))
                                    .or_default()
                                    .push(norm.2);
                                let s0 = [norm.0];
                                let m0 = class_members
                                    .get(&norm.0)
                                    .map(Vec::as_slice)
                                    .unwrap_or(&s0);
                                for &m in m0 {
                                    if let Some(vs) = base_trans_in[m].get(&norm.1) {
                                        for &x in vs {
                                            delta_trans_queue.push((x, norm.1.clone(), norm.2));
                                            pending_comp_close = true;
                                        }
                                    }
                                    if let Some(vs) = extra_trans_in.get(&(m, norm.1.clone())) {
                                        for &x in vs {
                                            delta_trans_queue.push((x, norm.1.clone(), norm.2));
                                            pending_comp_close = true;
                                        }
                                    }
                                }
                                let s2 = [norm.2];
                                let m2 = class_members
                                    .get(&norm.2)
                                    .map(Vec::as_slice)
                                    .unwrap_or(&s2);
                                for &m in m2 {
                                    if let Some(vs) = base_trans_out[m].get(&norm.1) {
                                        for &y in vs {
                                            delta_trans_queue.push((norm.0, norm.1.clone(), y));
                                            pending_comp_close = true;
                                        }
                                    }
                                    if let Some(vs) = extra_trans_out.get(&(m, norm.1.clone())) {
                                        for &y in vs {
                                            delta_trans_queue.push((norm.0, norm.1.clone(), y));
                                            pending_comp_close = true;
                                        }
                                    }
                                }
                            } else if !comp_rbox_rows.is_empty()
                                && comp_body_roles.contains(norm.1.as_str())
                            {
                                pending_comp_close = true;
                            }
                        }
                    }
                }
                if !merge_queue.is_empty() || pending_comp_close || changed {
                    continue;
                }
                saturated = true;
                break;
            }
            if !saturated {
                return PairVerdict::Undecided;
            }
            #[cfg(debug_assertions)]
            if n_total_elems <= 256 {
                // Cross-check 3: incremental RBox closure (`use_delta_trans`,
                // `comp_rbox_rows`, `comp_adj_bit_pairs`, `one_step_rbox_rows`,
                // `AddRole` dedup) vs plain full RBox closure on quotient graph.
                let mut plain_edges: HashSet<(usize, String, usize)> = HashSet::new();
                for &(s, ref r, t) in base_e.iter().chain(extra_edges.iter()) {
                    plain_edges.insert((find(&mut uf, s), r.clone(), find(&mut uf, t)));
                }
                let before_plain = plain_edges.len();
                if crate::engine::close_edges_under_rbox_rows(&meta.rbox, 0, &mut plain_edges)
                    .is_ok()
                {
                    debug_assert_eq!(
                        plain_edges.len(),
                        before_plain,
                        "incremental RBox closure in test_graph_merge missed edges (use_delta_trans={use_delta_trans}, horn_only={horn_only})"
                    );
                }
                // Cross-check 4: `class_members` exact union-find partition invariant.
                for orig in 0..n_total_elems {
                    let r = find(&mut uf, orig);
                    if r != orig {
                        let mems = class_members.get(&r);
                        debug_assert!(
                            mems.is_some_and(|v| v.contains(&orig) && v.contains(&r)),
                            "class_members missing merged element {orig} under root {r}"
                        );
                    }
                }
                for (&r, mems) in &class_members {
                    for &m in mems {
                        debug_assert_eq!(
                            find(&mut uf, m),
                            r,
                            "class_members[{r}] contains element {m} with different root"
                        );
                    }
                }
                // Cross-check 5: `qual_filler_roles` / `dirty_qual_predecessors` 2-hop invariant.
                if !qual_filler_roles.is_empty() {
                    for (&z, z_set) in &c_overrides {
                        let rz = find(&mut uf, z);
                        for added in z_set {
                            if base_c[z].contains(added) {
                                continue;
                            }
                            if let Some(role_specs) = qual_filler_roles.get(added) {
                                for &(ref q_role, q_inv) in role_specs {
                                    for &(s, ref r, t) in base_e.iter().chain(extra_edges.iter()) {
                                        if r != q_role {
                                            continue;
                                        }
                                        let rs = find(&mut uf, s);
                                        let rt = find(&mut uf, t);
                                        let owner = if q_inv {
                                            (rs == rz).then_some(rt)
                                        } else {
                                            (rt == rz).then_some(rs)
                                        };
                                        if let Some(nb) = owner {
                                            debug_assert!(
                                                all_dirty_elems.contains(&nb),
                                                "qual_filler_roles missed 2-hop owner {nb} of filler {rz} ({added}) via ({q_role}, inv={q_inv})"
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if !horn_only {
                let touches_blocked = active_blocked
                    .iter()
                    .any(|&(b, blk)| all_dirty_elems.contains(&b) || all_dirty_elems.contains(&blk));
                if has_unhandled_clause || touches_blocked {
                    return PairVerdict::Undecided;
                }
                let mut active_edges: Vec<(usize, String, usize)> = Vec::new();
                let mut seen_e: HashSet<(usize, String, usize)> = HashSet::new();
                for &d in &all_dirty_elems {
                    for &(s, ref r, t) in &base_adj[d] {
                        let edge = (find(&mut uf, s), r.clone(), find(&mut uf, t));
                        if seen_e.insert(edge.clone()) {
                            active_edges.push(edge);
                        }
                    }
                }
                for (s, r, t) in &extra_edges {
                    let edge = (find(&mut uf, *s), r.clone(), find(&mut uf, *t));
                    if seen_e.insert(edge.clone()) {
                        active_edges.push(edge);
                    }
                }

                // Check Skolem existential requirements and cardinality bounds on dirty elements
                let mut checked_z: HashSet<usize> = HashSet::new();
                for &z_raw in &all_dirty_elems {
                    let z = find(&mut uf, z_raw);
                    if !checked_z.insert(z) {
                        continue;
                    }
                    let z_set = c_overrides.get(&z).unwrap_or(&base_c[z]);
                    for c in z_set {
                        if let Some(indices) = skolem_by_trigger.get(c) {
                            for &idx in indices {
                                let grp = &skolem_vec[idx].1;
                                if grp.body.iter().all(|b| z_set.contains(b)) {
                                    let Some((ref r_short, inv)) = grp.role else {
                                        return PairVerdict::Undecided;
                                    };
                                    let witnessed = active_edges.iter().any(|(s, r, t)| {
                                        r == r_short
                                            && if inv { *t == z } else { *s == z }
                                            && grp.fillers.iter().all(|f| {
                                                let target = if inv { *s } else { *t };
                                                let t_set = c_overrides
                                                    .get(&target)
                                                    .unwrap_or(&base_c[target]);
                                                t_set.contains(f)
                                            })
                                    });
                                    if !witnessed {
                                        return PairVerdict::Undecided;
                                    }
                                }
                            }
                        }
                        if let Some(indices) = cards_by_marker.get(c) {
                            for &idx in indices {
                                let card = &f_res.cardinalities[idx];
                                let (r_short, inv) = canon_role(&card.role);
                                let f_c = canon_concept(&card.filler);
                                let mut targets: Vec<usize> = active_edges
                                    .iter()
                                    .filter_map(|(s, r, t)| {
                                        if r != &r_short {
                                            return None;
                                        }
                                        let other = if inv {
                                            if *t == z { Some(*s) } else { None }
                                        } else if *s == z {
                                            Some(*t)
                                        } else {
                                            None
                                        }?;
                                        let o_set =
                                            c_overrides.get(&other).unwrap_or(&base_c[other]);
                                        (f_c == OWL_THING_IRI || o_set.contains(&f_c))
                                            .then_some(other)
                                    })
                                    .collect();
                                targets.sort_unstable();
                                targets.dedup();
                                if card.min && targets.len() < card.n as usize {
                                    return PairVerdict::Undecided;
                                }
                                if !card.min && targets.len() > card.n as usize {
                                    return PairVerdict::Undecided;
                                }
                            }
                        }
                    }
                }
            }
            if merged_restricted_data || (!horn_only && model_disjunction_gap) {
                return PairVerdict::Undecided;
            }
            PairVerdict::NotDifferent
        };

        // Memoize pure-concept and graph pair evaluations by element signature.
        // An element is marked `special_ind` whenever any individual-specific
        // axiom, proved difference, blocked-node entry, or nominal mention in a
        // rule body/head can distinguish it from another element with the same
        // class/edge signature.
        let mut pure_sig_id: Vec<Option<usize>> = vec![None; n_elems];
        let mut sig_to_id: HashMap<(Vec<String>, Vec<String>, Vec<String>, Vec<String>), usize> =
            HashMap::new();
        let mut special_ind: Vec<bool> = vec![false; n_elems];
        let mark_nom = |special: &mut [bool], c: &str| {
            if let Some(pub_i) = c.strip_prefix("__nom__") {
                if let Some(&u) = ind_to_elem.get(pub_i) {
                    if u < special.len() {
                        special[u] = true;
                    }
                }
            }
        };
        for &(_, ua, ub) in &neg_role_assertions {
            if ua < n_elems {
                special_ind[ua] = true;
            }
            if ub < n_elems {
                special_ind[ub] = true;
            }
        }
        for hv in &has_value_rules {
            if hv.target_elem < n_elems {
                special_ind[hv.target_elem] = true;
            }
            for b in &hv.body {
                mark_nom(&mut special_ind, b);
            }
        }
        for cr in &concept_rules {
            if let Some(u_o) = cr.nom_merge {
                if u_o < n_elems {
                    special_ind[u_o] = true;
                }
            }
            for b in &cr.body {
                mark_nom(&mut special_ind, b);
            }
            for h in &cr.heads {
                mark_nom(&mut special_ind, h);
            }
        }
        for rr in &role_rules {
            for b in &rr.body_x {
                mark_nom(&mut special_ind, b);
            }
            for b in &rr.body_y {
                mark_nom(&mut special_ind, b);
            }
            match &rr.action {
                RoleHeadAction::MergeXElem(u_o) | RoleHeadAction::MergeYElem(u_o) => {
                    if *u_o < n_elems {
                        special_ind[*u_o] = true;
                    }
                }
                RoleHeadAction::AddX(c) | RoleHeadAction::AddY(c) => {
                    mark_nom(&mut special_ind, c);
                }
                RoleHeadAction::Disj(ds) => {
                    for (_, c) in ds {
                        mark_nom(&mut special_ind, c);
                    }
                }
                _ => {}
            }
        }
        for qf in &qual_func_rules {
            for b in &qf.body_x {
                mark_nom(&mut special_ind, b);
            }
            for b in &qf.body_y {
                mark_nom(&mut special_ind, b);
            }
        }
        for (_, grp) in &skolem_vec {
            for b in &grp.body {
                mark_nom(&mut special_ind, b);
            }
            for f in &grp.fillers {
                mark_nom(&mut special_ind, f);
            }
        }
        for (body, _) in &class_has_self {
            for b in body {
                mark_nom(&mut special_ind, b);
            }
        }
        for card in &f_res.cardinalities {
            mark_nom(&mut special_ind, &canon_concept(&card.marker));
            mark_nom(&mut special_ind, &canon_concept(&card.filler));
        }
        // `test_pure_concept_merge` never merges a third element and never
        // reads `diff` or `func_data_conflict_pairs` (the outer loop already
        // skips pairs `(u, v)` in `diff ∪ func_data_conflict_pairs`), so
        // `pure_sig_id` does not depend on `diff`.
        // `test_graph_merge` reads `cur_diff` / `func_data_conflict_pairs`
        // beyond the initial pair `(u_init, v_init)` ONLY when a secondary
        // merge can be pushed to `merge_queue` or `qual_func_rules` performs a
        // pigeonhole check. When `has_secondary_merge_or_pigeonhole` holds, two
        // non-special elements `u, u'` with identical class/edge signatures and
        // identical `(diff_nbrs, fdc_nbrs)` neighbor sets are related by an
        // exact transposition automorphism `u <-> u'` of the graph, rules, and
        // `base_diff`/`func_data_conflict_pairs` (and `(u, u') ∉ diff` because
        // `u' ∈ diff_nbrs[u]` while `u' ∉ diff_nbrs[u']`). Keying `GraphSigKey`
        // and `mixed_memo` on `diff_sig_id[u]` preserves soundness while
        // keeping deduplication intact on disjoint-class and star-diff graphs.
        let has_secondary_merge_or_pigeonhole = !func_obj_roles.is_empty()
            || !inv_func_obj_roles.is_empty()
            || !qual_func_rules.is_empty()
            || !singleton_concepts.is_empty()
            || concept_rules.iter().any(|cr| {
                cr.nom_merge.is_some() || cr.heads.iter().any(|h| h.starts_with("__nom__"))
            })
            || role_rules.iter().any(|rr| match &rr.action {
                RoleHeadAction::MergeXY
                | RoleHeadAction::MergeXElem(_)
                | RoleHeadAction::MergeYElem(_) => true,
                RoleHeadAction::AddX(c) | RoleHeadAction::AddY(c) => c.starts_with("__nom__"),
                _ => false,
            });
        let diff_sig_id: Vec<usize> = if has_secondary_merge_or_pigeonhole
            && (!diff.is_empty() || !func_data_conflict_pairs.is_empty())
        {
            let mut diff_adj: Vec<Vec<usize>> = vec![Vec::new(); n_elems];
            for &(a, b) in &diff {
                if a < n_elems && b < n_elems && a != b {
                    diff_adj[a].push(b);
                    diff_adj[b].push(a);
                }
            }
            let mut fdc_adj: Vec<Vec<usize>> = vec![Vec::new(); n_elems];
            for &(a, b) in &func_data_conflict_pairs {
                if a < n_elems && b < n_elems && a != b {
                    fdc_adj[a].push(b);
                    fdc_adj[b].push(a);
                }
            }
            let mut ids = vec![0usize; n_elems];
            let mut map: HashMap<(Vec<usize>, Vec<usize>), usize> = HashMap::new();
            for u in 0..n_elems {
                let mut dn = std::mem::take(&mut diff_adj[u]);
                dn.sort_unstable();
                dn.dedup();
                let mut fn_ = std::mem::take(&mut fdc_adj[u]);
                fn_.sort_unstable();
                fn_.dedup();
                let next_id = map.len();
                ids[u] = *map.entry((dn, fn_)).or_insert(next_id);
            }
            ids
        } else {
            vec![0usize; n_elems]
        };
        let mut blocked_elems: HashSet<usize> = HashSet::new();
        for &(b, blk) in active_blocked {
            blocked_elems.insert(b);
            blocked_elems.insert(blk);
            if b < n_elems {
                special_ind[b] = true;
            }
            if blk < n_elems {
                special_ind[blk] = true;
            }
        }
        let refl_has_rules = refl_roles.iter().any(|r| {
            role_rules_by_role.contains_key(r)
                || irrefl_roles.contains(r)
                || asym_roles.contains(r)
                || disjoint_role_pairs
                    .iter()
                    .any(|(r1, r2, _)| r1 == r || r2 == r)
                || disjoint_group_by_role.contains_key(r.as_str())
                || func_obj_roles.contains(r)
                || inv_func_obj_roles.contains(r)
                || qual_func_rules.iter().any(|qf| &qf.role == r)
        }) || f_res
            .cardinalities
            .iter()
            .any(|c| refl_set.contains(canon_role(&c.role).0.as_str()));
        let pure_concept_merge_safe = !refl_has_rules
            && class_has_self.is_empty()
            && singleton_concepts.is_empty()
            && skolem_ineqs.is_empty();
        type GraphSigKey = (
            Option<usize>,
            usize,
            Vec<String>,
            Vec<String>,
            Vec<String>,
            Vec<(String, bool, usize)>,
            Vec<(String, bool, usize)>,
            Vec<(String, bool, Vec<String>, Vec<String>)>,
            Vec<(String, bool, Vec<String>)>,
        );
        let mut graph_sig_id: Vec<Option<usize>> = vec![None; n_elems];
        let mut graph_sig_to_id: HashMap<GraphSigKey, usize> = HashMap::new();
        for u in 0..n_elems {
            if restricted_data_elem[u] {
                special_ind[u] = true;
            }
        }
        for &u in &ind_elems {
            let mut m_c: Vec<String> = elem_classes[u]
                .iter()
                .filter(|c| !c.starts_with("__nom__"))
                .cloned()
                .collect();
            m_c.sort();
            let mut h_c: Vec<String> = entailed_elem_classes[u]
                .iter()
                .filter(|c| !c.starts_with("__nom__"))
                .cloned()
                .collect();
            h_c.sort();
            let mut n_c: Vec<String> = elem_neg_classes[u].iter().cloned().collect();
            n_c.sort();
            if pure_concept_merge_safe
                && !special_ind[u]
                && !has_non_refl_edge[u]
                && !restricted_data_elem[u]
            {
                let key = (m_c.clone(), h_c.clone(), n_c.clone(), Vec::new());
                let next_id = sig_to_id.len();
                let id = *sig_to_id.entry(key).or_insert(next_id);
                pure_sig_id[u] = Some(id);
            }
            if skolem_ineqs.is_empty() {
                let mut m_ind_e = Vec::new();
                let mut m_sk_e = Vec::new();
                let mut can_memo = true;
                for &(s, ref r, t) in &adj_edges_m[u] {
                    let (is_out, other) = if s == u { (true, t) } else { (false, s) };
                    if other < n_elems {
                        m_ind_e.push((
                            r.clone(),
                            is_out,
                            if other == u { usize::MAX } else { other },
                        ));
                    } else if !blocked_elems.contains(&other)
                        && adj_edges_m[other]
                            .iter()
                            .all(|&(es, _, et)| (es == u || es == other) && (et == u || et == other))
                    {
                        let mut oc_m: Vec<String> = elem_classes[other].iter().cloned().collect();
                        oc_m.sort();
                        let mut oc_h: Vec<String> =
                            entailed_elem_classes[other].iter().cloned().collect();
                        oc_h.sort();
                        m_sk_e.push((r.clone(), is_out, oc_m, oc_h));
                    } else {
                        can_memo = false;
                        break;
                    }
                }
                if can_memo {
                    m_ind_e.sort();
                    m_sk_e.sort();
                    let mut h_ind_e = Vec::new();
                    let mut h_sk_e = Vec::new();
                    for &(s, ref r, t) in &adj_edges_h[u] {
                        let (is_out, other) = if s == u { (true, t) } else { (false, s) };
                        if other < n_elems {
                            h_ind_e.push((
                                r.clone(),
                                is_out,
                                if other == u { usize::MAX } else { other },
                            ));
                        } else {
                            let mut oc_h: Vec<String> =
                                entailed_elem_classes[other].iter().cloned().collect();
                            oc_h.sort();
                            h_sk_e.push((r.clone(), is_out, oc_h));
                        }
                    }
                    h_ind_e.sort();
                    h_sk_e.sort();
                    let gkey = (
                        special_ind[u].then_some(u),
                        diff_sig_id[u],
                        m_c,
                        h_c,
                        n_c,
                        m_ind_e,
                        h_ind_e,
                        m_sk_e,
                        h_sk_e,
                    );
                    let next_gid = graph_sig_to_id.len();
                    let gid = *graph_sig_to_id.entry(gkey).or_insert(next_gid);
                    graph_sig_id[u] = Some(gid);
                }
            }
        }
        let mut pure_memo: HashMap<(usize, usize), (PairVerdict, PairVerdict)> = HashMap::new();
        let mut graph_memo: HashMap<(usize, usize), (PairVerdict, PairVerdict)> = HashMap::new();
        let mut mixed_memo: HashMap<(usize, usize, usize, bool), (PairVerdict, PairVerdict)> =
            HashMap::new();
        let base_diff = diff.clone();
        let diff_trace = std::env::var_os("KM_DIFF_TRACE").is_some();
        if diff_trace {
            for &u in &ind_elems {
                let mut m: Vec<&String> = elem_classes[u].iter().collect();
                m.sort();
                let mut h: Vec<&String> = entailed_elem_classes[u].iter().collect();
                h.sort();
                let mut n: Vec<&String> = elem_neg_classes[u].iter().collect();
                n.sort();
                eprintln!("KM_DIFF_TRACE elem {u} {:?}\n  model={m:?}\n  horn={h:?}\n  neg={n:?}", elem_inds[u]);
            }
            let mut es: Vec<_> = edge_set.iter().collect();
            es.sort();
            eprintln!("KM_DIFF_TRACE model edges {es:?}");
            let mut ps: Vec<_> = proved_edge_set.iter().collect();
            ps.sort();
            eprintln!("KM_DIFF_TRACE horn edges {ps:?}");
            let mut d: Vec<_> = diff.iter().collect();
            d.sort();
            eprintln!("KM_DIFF_TRACE pre-loop diff {d:?}");
            for (i, rr) in role_rules.iter().enumerate() {
                eprintln!("KM_DIFF_TRACE role_rule {i}: role={} x={:?} y={:?} self={} action={:?}", rr.role, rr.body_x, rr.body_y, rr.self_only, rr.action);
            }
            for (i, qf) in qual_func_rules.iter().enumerate() {
                eprintln!("KM_DIFF_TRACE qual_func {i}: role={} inv={} x={:?} y={:?} max={}", qf.role, qf.inv, qf.body_x, qf.body_y, qf.max_n);
            }
            eprintln!("KM_DIFF_TRACE skolem_ineqs {:?}", skolem_ineqs);
            eprintln!("KM_DIFF_TRACE skolem_witness_of {:?}", skolem_witness_of);
            eprintln!("KM_DIFF_TRACE func {:?} invfunc {:?}", func_obj_roles, inv_func_obj_roles);
            for (i, cr) in concept_rules.iter().enumerate() {
                eprintln!("KM_DIFF_TRACE concept_rule {i}: {:?} -> {:?} nom={:?}", cr.body, cr.heads, cr.nom_merge);
            }
        }
        if std::env::var_os("KM_TIMING").is_some() {
            let n_pure = ind_elems.iter().filter(|&&u| pure_sig_id[u].is_some()).count();
            let n_graph = ind_elems.iter().filter(|&&u| graph_sig_id[u].is_some()).count();
            eprintln!(
                "KM_TIMING abox_rows: ind_elems={} n_total_elems={} pure_sig={}/{} graph_sig={}/{} unhandled={} blocked={} func_data_conflicts={} skolem_ineqs={}",
                ind_elems.len(),
                n_total_elems,
                n_pure,
                sig_to_id.len(),
                n_graph,
                graph_sig_to_id.len(),
                has_unhandled_clause,
                active_blocked.len(),
                func_data_conflict_pairs.len(),
                skolem_ineqs.len()
            );
        }

        let mut graph_merge_calls: usize = 0;
        let mut graph_merge_residual: usize = 0;
        let mut res_diff_src_elems: HashSet<usize> = HashSet::new();
        #[cfg(debug_assertions)]
        let mut debug_memo_checks: usize = 0;
        for i in 0..ind_elems.len() {
            let u = ind_elems[i];
            for &v in &ind_elems[(i + 1)..] {
                let pk = pair_key(u, v);
                if diff.contains(&pk) {
                    continue;
                }
                if func_data_conflict_pairs.contains(&pk) {
                    for a in &elem_inds[u] {
                        for b in &elem_inds[v] {
                            if let (Some(&ai), Some(&bi)) =
                                (pub_ind_to_idx.get(a), pub_ind_to_idx.get(b))
                            {
                                if ai != bi {
                                    plan.residual_different_pairs
                                        .insert((ai.min(bi), ai.max(bi)));
                                }
                            }
                        }
                    }
                    continue;
                }
                let mut ran_graph_merge = false;
                let (model_v, horn_v) = match (pure_sig_id[u], pure_sig_id[v]) {
                    (Some(su), Some(sv)) => {
                        let sk = (su.min(sv), su.max(sv));
                        if let Some(&cached) = pure_memo.get(&sk) {
                            #[cfg(debug_assertions)]
                            if ind_elems.len() <= 128 && debug_memo_checks < 512 {
                                debug_memo_checks += 1;
                                let plain_mv = test_pure_concept_merge(u, v, false);
                                let plain_hv = if plain_mv == PairVerdict::NotDifferent {
                                    PairVerdict::NotDifferent
                                } else {
                                    test_pure_concept_merge(u, v, true)
                                };
                                debug_assert_eq!(
                                    (plain_mv, plain_hv),
                                    cached,
                                    "pure_memo mismatch for ({u}, {v})"
                                );
                            }
                            cached
                        } else {
                            let mv = test_pure_concept_merge(u, v, false);
                            let hv = if mv == PairVerdict::NotDifferent {
                                PairVerdict::NotDifferent
                            } else {
                                test_pure_concept_merge(u, v, true)
                            };
                            pure_memo.insert(sk, (mv, hv));
                            (mv, hv)
                        }
                    }
                    _ => {
                        let direct_link = adj_edges_m[u]
                            .iter()
                            .any(|&(s, _, t)| (s == u && t == v) || (s == v && t == u));
                        if !direct_link {
                            if let (Some(gu), Some(gv)) = (graph_sig_id[u], graph_sig_id[v]) {
                                let gk = (gu.min(gv), gu.max(gv));
                                if let Some(&cached) = graph_memo.get(&gk) {
                                    #[cfg(debug_assertions)]
                                    if ind_elems.len() <= 128 && debug_memo_checks < 512 {
                                        debug_memo_checks += 1;
                                        let plain_mv = test_graph_merge(u, v, false, &base_diff);
                                        let plain_hv = if plain_mv == PairVerdict::NotDifferent {
                                            PairVerdict::NotDifferent
                                        } else {
                                            test_graph_merge(u, v, true, &base_diff)
                                        };
                                        debug_assert_eq!(
                                            (plain_mv, plain_hv),
                                            cached,
                                            "graph_memo mismatch for ({u}, {v})"
                                        );
                                    }
                                    cached
                                } else {
                                    ran_graph_merge = true;
                                    let mv = test_graph_merge(u, v, false, &base_diff);
                                    let hv = if mv == PairVerdict::NotDifferent {
                                        PairVerdict::NotDifferent
                                    } else {
                                        test_graph_merge(u, v, true, &base_diff)
                                    };
                                    graph_memo.insert(gk, (mv, hv));
                                    (mv, hv)
                                }
                            } else if skolem_ineqs.is_empty()
                                && pure_sig_id[v].is_some()
                                && !special_ind[v]
                            {
                                let mk = (u, pure_sig_id[v].unwrap(), diff_sig_id[v], u < v);
                                if let Some(&cached) = mixed_memo.get(&mk) {
                                    #[cfg(debug_assertions)]
                                    if ind_elems.len() <= 128 && debug_memo_checks < 512 {
                                        debug_memo_checks += 1;
                                        let plain_mv = test_graph_merge(u, v, false, &base_diff);
                                        let plain_hv = if plain_mv == PairVerdict::NotDifferent {
                                            PairVerdict::NotDifferent
                                        } else {
                                            test_graph_merge(u, v, true, &base_diff)
                                        };
                                        debug_assert_eq!(
                                            (plain_mv, plain_hv),
                                            cached,
                                            "mixed_memo (v pure) mismatch for ({u}, {v})"
                                        );
                                    }
                                    cached
                                } else {
                                    ran_graph_merge = true;
                                    let mv = test_graph_merge(u, v, false, &base_diff);
                                    let hv = if mv == PairVerdict::NotDifferent {
                                        PairVerdict::NotDifferent
                                    } else {
                                        test_graph_merge(u, v, true, &base_diff)
                                    };
                                    mixed_memo.insert(mk, (mv, hv));
                                    (mv, hv)
                                }
                            } else if skolem_ineqs.is_empty()
                                && pure_sig_id[u].is_some()
                                && !special_ind[u]
                            {
                                let mk = (v, pure_sig_id[u].unwrap(), diff_sig_id[u], v < u);
                                if let Some(&cached) = mixed_memo.get(&mk) {
                                    #[cfg(debug_assertions)]
                                    if ind_elems.len() <= 128 && debug_memo_checks < 512 {
                                        debug_memo_checks += 1;
                                        let plain_mv = test_graph_merge(u, v, false, &base_diff);
                                        let plain_hv = if plain_mv == PairVerdict::NotDifferent {
                                            PairVerdict::NotDifferent
                                        } else {
                                            test_graph_merge(u, v, true, &base_diff)
                                        };
                                        debug_assert_eq!(
                                            (plain_mv, plain_hv),
                                            cached,
                                            "mixed_memo (u pure) mismatch for ({u}, {v})"
                                        );
                                    }
                                    cached
                                } else {
                                    ran_graph_merge = true;
                                    let mv = test_graph_merge(u, v, false, &base_diff);
                                    let hv = if mv == PairVerdict::NotDifferent {
                                        PairVerdict::NotDifferent
                                    } else {
                                        test_graph_merge(u, v, true, &base_diff)
                                    };
                                    mixed_memo.insert(mk, (mv, hv));
                                    (mv, hv)
                                }
                            } else {
                                ran_graph_merge = true;
                                let mv = test_graph_merge(u, v, false, &diff);
                                let hv = if mv == PairVerdict::NotDifferent {
                                    PairVerdict::NotDifferent
                                } else {
                                    test_graph_merge(u, v, true, &diff)
                                };
                                (mv, hv)
                            }
                        } else {
                            ran_graph_merge = true;
                            let mv = test_graph_merge(u, v, false, &diff);
                            let hv = if mv == PairVerdict::NotDifferent {
                                PairVerdict::NotDifferent
                            } else {
                                test_graph_merge(u, v, true, &diff)
                            };
                            (mv, hv)
                        }
                    }
                };
                if ran_graph_merge {
                    graph_merge_calls += 1;
                }
                if diff_trace {
                    eprintln!(
                        "KM_DIFF_TRACE pair {:?} {:?}: model={:?} horn={:?}",
                        elem_inds[u], elem_inds[v], model_v, horn_v
                    );
                }
                match (model_v, horn_v) {
                    (PairVerdict::NotDifferent, _) => {}
                    (_, PairVerdict::HornClash) => {
                        diff.insert(pk);
                    }
                    _ => {
                        if ran_graph_merge {
                            graph_merge_residual += 1;
                            res_diff_src_elems.insert(u);
                        }
                        for a in &elem_inds[u] {
                            for b in &elem_inds[v] {
                                if let (Some(&ai), Some(&bi)) =
                                    (pub_ind_to_idx.get(a), pub_ind_to_idx.get(b))
                                {
                                    if ai != bi {
                                        plan.residual_different_pairs
                                            .insert((ai.min(bi), ai.max(bi)));
                                    }
                                }
                            }
                        }
                        if !values_requested
                            && ind_elems.len() >= 128
                            && graph_merge_calls >= 512
                            && res_diff_src_elems.len() >= 8
                            && graph_merge_residual * 4 >= graph_merge_calls * 3
                        {
                            if std::env::var_os("KM_TIMING").is_some() {
                                eprintln!(
                                    "KM_TIMING abox_rows: declining --different plan after {}/{} undecided graph-merge tests ({} residual sources); falling back to exact probes",
                                    graph_merge_residual,
                                    graph_merge_calls,
                                    res_diff_src_elems.len()
                                );
                            }
                            return None;
                        }
                    }
                }
            }
        }

        // Propagate any newly discovered Horn clashes along functional / inverse-functional roles
        if (!func_obj_roles.is_empty() || !inv_func_obj_roles.is_empty()) && !diff.is_empty() {
            let mut func_edges: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
            let mut inv_func_edges: HashMap<&str, Vec<(usize, usize)>> = HashMap::new();
            for &(u, ref r, v) in &proved_edge_set {
                if u < n_elems && v < n_elems {
                    if func_obj_roles.contains(r.as_str()) {
                        func_edges.entry(r.as_str()).or_default().push((u, v));
                    }
                    if inv_func_obj_roles.contains(r.as_str()) {
                        inv_func_edges.entry(r.as_str()).or_default().push((u, v));
                    }
                }
            }
            loop {
                let before = diff.len();
                for list in func_edges.values() {
                    for i in 0..list.len() {
                        for j in (i + 1)..list.len() {
                            let (u1, x1) = list[i];
                            let (u2, x2) = list[j];
                            if u1 != u2 && x1 != x2 && diff.contains(&pair_key(x1, x2)) {
                                diff.insert(pair_key(u1, u2));
                            }
                        }
                    }
                }
                for list in inv_func_edges.values() {
                    for i in 0..list.len() {
                        for j in (i + 1)..list.len() {
                            let (x1, u1) = list[i];
                            let (x2, u2) = list[j];
                            if u1 != u2 && x1 != x2 && diff.contains(&pair_key(x1, x2)) {
                                diff.insert(pair_key(u1, u2));
                            }
                        }
                    }
                }
                if diff.len() == before {
                    break;
                }
            }
        }

        for (u, v) in diff {
            if u < n_elems && v < n_elems {
                for a in &elem_inds[u] {
                    for b in &elem_inds[v] {
                        if a != b {
                            let (x, y) = if a < b { (a, b) } else { (b, a) };
                            plan.proved_different.insert([x.clone(), y.clone()]);
                            if let (Some(&ai), Some(&bi)) =
                                (pub_ind_to_idx.get(a), pub_ind_to_idx.get(b))
                            {
                                plan.residual_different_pairs
                                    .remove(&(ai.min(bi), ai.max(bi)));
                            }
                        }
                    }
                }
            }
        }
    }

    Some(plan)
}

/// What the TBox lets an anonymous element do, read from the source for
/// `ExcursionBound`. Role names are the short names of `meta.rbox`; an inverse
/// role is `__inv__r`.
#[derive(Debug, Default)]
struct ExcursionSpec {
    input: crate::frontend::named_role_bound::ExcursionInput,
    /// A nominal edge or a merge into a nominal can lead from the anonymous
    /// tree of any named individual to any nominal individual: then all named
    /// individuals are one component.
    global: bool,
    /// An anonymous individual occurs in an object property assertion or an
    /// equality axiom.
    anonymous_links: bool,
    /// A logical axiom uses `owl:topObjectProperty` or
    /// `owl:bottomObjectProperty` in a non-tautological way.
    nontaut_builtin_prop: bool,
}

const OWL_TOP_OBJECT_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const OWL_BOTTOM_OBJECT_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";
const OWL_TOP_DATA_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const OWL_BOTTOM_DATA_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";
const RDFS_LITERAL_IRI: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";

/// Whether a top-level OWL 2 FSS axiom contains a non-tautological use of
/// `owl:topObjectProperty` (`U`) or `owl:bottomObjectProperty` (`B`), and
/// (when `include_data` is true) `owl:topDataProperty` (`U_D`) or
/// `owl:bottomDataProperty` (`B_D`).
///
/// Harmless / tautological uses (which hold in every interpretation `I` with
/// non-empty domain `Δ^I` where `U^I = Δ^I × Δ^I`, `B^I = ∅`,
/// `U_D^I = Δ^I × Δ_D`, `B_D^I = ∅`, and therefore neither constrain models
/// nor entail any non-trivial role pair):
/// - Non-logical axioms (`Declaration`, `Annotation*`, `Import`).
/// - `SubObjectPropertyOf(sub, sup)` when:
///   * `sup` is `U` or `ObjectInverseOf(U)` and `sub` does not mention `U`/`B`
///     (or `sub` itself is `U`/`B`): `sub^I ⊆ Δ^I × Δ^I` always holds;
///   * `sub` is `B` or `ObjectInverseOf(B)` and `sup` does not mention `U`/`B`
///     (or `sup` is `U`/`B`): `∅ ⊆ sup^I` always holds;
///   * `sub` is `ObjectPropertyChain(...)` containing `B`/`B⁻` and `U` does not
///     occur in the axiom: composition with `∅` is `∅ ⊆ sup^I`.
/// - `ReflexiveObjectProperty(U)`, `SymmetricObjectProperty(U)`,
///   `TransitiveObjectProperty(U)`; and `Symmetric/Transitive/Asymmetric/
///   Irreflexive/Functional/InverseFunctionalObjectProperty(B)`.
/// - `ObjectPropertyAssertion(U, a, b)` and
///   `NegativeObjectPropertyAssertion(B, a, b)`.
/// - `ObjectPropertyDomain(B, C)` / `ObjectPropertyRange(B, C)` when `C` does
///   not mention builtin properties, and `ObjectPropertyDomain/Range(U, ⊤)`.
/// - `EquivalentObjectProperties` / `InverseObjectProperties` whose operands
///   are all `U`/`U⁻` or all `B`/`B⁻`.
/// - When `include_data`: `SubDataPropertyOf(sub, U_D)`,
///   `SubDataPropertyOf(B_D, sup)`, `FunctionalDataProperty(B_D)`,
///   `DataPropertyDomain(B_D, C)` / `DataPropertyRange(B_D, DR)` (without
///   builtin props in `C`/`DR`), `DataPropertyDomain(U_D, ⊤)`,
///   `DataPropertyRange(U_D, rdfs:Literal)`, and `EquivalentDataProperties`
///   whose operands are all `U_D` or all `B_D`.
///
/// Every other occurrence of `U`, `B` (or `U_D`, `B_D` when `include_data`) in
/// any logical axiom returns `true` (non-tautological; caller declines the
/// fast plan).
fn axiom_has_nontaut_builtin_prop(
    node: &Node<'_>,
    expand: &dyn Fn(&str) -> String,
    include_data: bool,
) -> bool {
    fn is_obj_prop_iri(node: &Node<'_>, target: &str, expand: &dyn Fn(&str) -> String) -> bool {
        match node {
            Node::Atom(tok) => expand(tok) == target,
            Node::List("ObjectInverseOf", args) => {
                let plain: Vec<&Node<'_>> =
                    args.iter().filter(|a| a.head() != Some("Annotation")).collect();
                plain.len() == 1 && is_obj_prop_iri(plain[0], target, expand)
            }
            _ => false,
        }
    }
    fn is_top_obj(node: &Node<'_>, expand: &dyn Fn(&str) -> String) -> bool {
        is_obj_prop_iri(node, OWL_TOP_OBJECT_PROPERTY_IRI, expand)
    }
    fn is_bot_obj(node: &Node<'_>, expand: &dyn Fn(&str) -> String) -> bool {
        is_obj_prop_iri(node, OWL_BOTTOM_OBJECT_PROPERTY_IRI, expand)
    }
    fn is_data_prop_iri(node: &Node<'_>, target: &str, expand: &dyn Fn(&str) -> String) -> bool {
        node.as_atom().is_some_and(|tok| expand(tok) == target)
    }
    fn mentions_builtin(
        node: &Node<'_>,
        expand: &dyn Fn(&str) -> String,
        include_data: bool,
    ) -> bool {
        match node {
            Node::Atom(tok) => {
                let full = expand(tok);
                full == OWL_TOP_OBJECT_PROPERTY_IRI
                    || full == OWL_BOTTOM_OBJECT_PROPERTY_IRI
                    || (include_data
                        && (full == OWL_TOP_DATA_PROPERTY_IRI
                            || full == OWL_BOTTOM_DATA_PROPERTY_IRI))
            }
            Node::List("Annotation", _) => false,
            Node::List(_, args) => args
                .iter()
                .any(|a| mentions_builtin(a, expand, include_data)),
        }
    }
    let Node::List(head, args) = node else {
        return mentions_builtin(node, expand, include_data);
    };
    if matches!(
        *head,
        "Declaration"
            | "AnnotationAssertion"
            | "Annotation"
            | "Import"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
    ) {
        return false;
    }
    if !mentions_builtin(node, expand, include_data) {
        return false;
    }
    let plain: Vec<&Node<'_>> =
        args.iter().filter(|a| a.head() != Some("Annotation")).collect();
    match *head {
        "SubObjectPropertyOf" if plain.len() == 2 => {
            let (sub, sup) = (plain[0], plain[1]);
            if is_top_obj(sup, expand)
                && (!mentions_builtin(sub, expand, include_data)
                    || is_top_obj(sub, expand)
                    || is_bot_obj(sub, expand))
            {
                return false;
            }
            if is_bot_obj(sub, expand)
                && (!mentions_builtin(sup, expand, include_data)
                    || is_top_obj(sup, expand)
                    || is_bot_obj(sup, expand))
            {
                return false;
            }
            if let Node::List("ObjectPropertyChain", parts) = sub {
                let chain: Vec<&Node<'_>> =
                    parts.iter().filter(|a| a.head() != Some("Annotation")).collect();
                let has_bot = chain.iter().any(|p| is_bot_obj(p, expand));
                let has_other_builtin = chain.iter().any(|p| {
                    !is_bot_obj(p, expand) && mentions_builtin(p, expand, include_data)
                });
                if has_bot
                    && !has_other_builtin
                    && (!mentions_builtin(sup, expand, include_data)
                        || is_top_obj(sup, expand)
                        || is_bot_obj(sup, expand))
                {
                    return false;
                }
            }
            true
        }
        "ReflexiveObjectProperty" if plain.len() == 1 => !is_top_obj(plain[0], expand),
        "SymmetricObjectProperty" | "TransitiveObjectProperty" if plain.len() == 1 => {
            !(is_top_obj(plain[0], expand) || is_bot_obj(plain[0], expand))
        }
        "AsymmetricObjectProperty"
        | "IrreflexiveObjectProperty"
        | "FunctionalObjectProperty"
        | "InverseFunctionalObjectProperty"
            if plain.len() == 1 =>
        {
            !is_bot_obj(plain[0], expand)
        }
        "ObjectPropertyAssertion" if plain.len() == 3 => !is_top_obj(plain[0], expand),
        "NegativeObjectPropertyAssertion" if plain.len() == 3 => !is_bot_obj(plain[0], expand),
        "ObjectPropertyDomain" | "ObjectPropertyRange" if plain.len() == 2 => {
            if is_bot_obj(plain[0], expand) && !mentions_builtin(plain[1], expand, include_data) {
                return false;
            }
            if is_top_obj(plain[0], expand)
                && plain[1]
                    .as_atom()
                    .is_some_and(|c| expand(c) == crate::frontend::iri::OWL_THING_IRI)
            {
                return false;
            }
            true
        }
        "EquivalentObjectProperties" if plain.len() >= 2 => {
            !(plain.iter().all(|p| is_top_obj(p, expand))
                || plain.iter().all(|p| is_bot_obj(p, expand)))
        }
        "InverseObjectProperties" if plain.len() == 2 => {
            !((is_top_obj(plain[0], expand) && is_top_obj(plain[1], expand))
                || (is_bot_obj(plain[0], expand) && is_bot_obj(plain[1], expand)))
        }
        "SubDataPropertyOf" if include_data && plain.len() == 2 => {
            let (sub, sup) = (plain[0], plain[1]);
            let sup_top = is_data_prop_iri(sup, OWL_TOP_DATA_PROPERTY_IRI, expand);
            let sup_bot = is_data_prop_iri(sup, OWL_BOTTOM_DATA_PROPERTY_IRI, expand);
            let sub_top = is_data_prop_iri(sub, OWL_TOP_DATA_PROPERTY_IRI, expand);
            let sub_bot = is_data_prop_iri(sub, OWL_BOTTOM_DATA_PROPERTY_IRI, expand);
            if sup_top && (!mentions_builtin(sub, expand, true) || sub_top || sub_bot) {
                return false;
            }
            if sub_bot && (!mentions_builtin(sup, expand, true) || sup_top || sup_bot) {
                return false;
            }
            true
        }
        "FunctionalDataProperty" if include_data && plain.len() == 1 => {
            !is_data_prop_iri(plain[0], OWL_BOTTOM_DATA_PROPERTY_IRI, expand)
        }
        "DataPropertyDomain" if include_data && plain.len() == 2 => {
            if is_data_prop_iri(plain[0], OWL_BOTTOM_DATA_PROPERTY_IRI, expand)
                && !mentions_builtin(plain[1], expand, true)
            {
                return false;
            }
            if is_data_prop_iri(plain[0], OWL_TOP_DATA_PROPERTY_IRI, expand)
                && plain[1]
                    .as_atom()
                    .is_some_and(|c| expand(c) == crate::frontend::iri::OWL_THING_IRI)
            {
                return false;
            }
            true
        }
        "DataPropertyRange" if include_data && plain.len() == 2 => {
            if is_data_prop_iri(plain[0], OWL_BOTTOM_DATA_PROPERTY_IRI, expand)
                && !mentions_builtin(plain[1], expand, true)
            {
                return false;
            }
            if is_data_prop_iri(plain[0], OWL_TOP_DATA_PROPERTY_IRI, expand)
                && plain[1]
                    .as_atom()
                    .is_some_and(|d| expand(d) == RDFS_LITERAL_IRI)
            {
                return false;
            }
            true
        }
        "EquivalentDataProperties" if include_data && plain.len() >= 2 => {
            !(plain
                .iter()
                .all(|p| is_data_prop_iri(p, OWL_TOP_DATA_PROPERTY_IRI, expand))
                || plain
                    .iter()
                    .all(|p| is_data_prop_iri(p, OWL_BOTTOM_DATA_PROPERTY_IRI, expand)))
        }
        _ => true,
    }
}

impl ExcursionSpec {
    /// `None` when the source links anonymous individuals by assertions, uses
    /// `owl:topObjectProperty` or `owl:bottomObjectProperty` non-tautologically,
    /// has a fenced role chain, or fails to parse: the caller then falls back
    /// to exact probes.
    fn collect(
        text: &str,
        rbox: &[Vec<String>],
        role_short: &dyn Fn(&str) -> String,
        expand: &dyn Fn(&str) -> String,
    ) -> Option<ExcursionSpec> {
        fn signed(node: &Node<'_>, role_short: &dyn Fn(&str) -> String) -> Option<String> {
            match node {
                Node::Atom(r) => Some(role_short(r)),
                Node::List("ObjectInverseOf", args) => {
                    args.first().and_then(Node::as_atom).map(|r| format!("__inv__{}", role_short(r)))
                }
                _ => None,
            }
        }
        fn walk(
            node: &Node<'_>,
            spec: &mut ExcursionSpec,
            role_short: &dyn Fn(&str) -> String,
        ) {
            let Node::List(head, args) = node else { return };
            let plain: Vec<&Node<'_>> = args.iter().filter(|a| a.head() != Some("Annotation")).collect();
            let input = &mut spec.input;
            match *head {
                "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" if plain.len() >= 2 => {
                    if let Some(r) = signed(plain[0], role_short) {
                        if *head == "ObjectSomeValuesFrom" && plain[1].head() == Some("ObjectOneOf") {
                            input.nominal_roles.insert(r.clone());
                            input.named_roles.insert(r);
                            return;
                        }
                        input.gen_roles.insert(r);
                    }
                    walk(plain[1], spec, role_short);
                }
                "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" if plain.len() >= 2 => {
                    if let Some(r) = signed(plain[1], role_short) {
                        input.gen_roles.insert(r.clone());
                        input.merging_roles.insert(r.clone());
                        if plain.get(2).and_then(|f| f.head()) == Some("ObjectOneOf") {
                            input.nominal_roles.insert(r.clone());
                            input.named_roles.insert(r);
                        }
                    }
                    for filler in plain.iter().skip(2) {
                        walk(filler, spec, role_short);
                    }
                }
                "ObjectHasValue" if plain.len() >= 2 => {
                    if let Some(r) = signed(plain[0], role_short) {
                        input.nominal_roles.insert(r.clone());
                        input.named_roles.insert(r);
                    }
                }
                "ObjectHasSelf" if !plain.is_empty() => {
                    if let Some(r) = signed(plain[0], role_short) {
                        let base = r.strip_prefix("__inv__").unwrap_or(&r).to_string();
                        input.self_roles.insert(base.clone());
                        input.named_roles.insert(base);
                    }
                }
                "ObjectOneOf" => {
                    input.merge_into_named = true;
                }
                "FunctionalObjectProperty" if !plain.is_empty() => {
                    if let Some(r) = signed(plain[0], role_short) {
                        input.merging_roles.insert(r);
                    }
                }
                "InverseFunctionalObjectProperty" if !plain.is_empty() => {
                    if let Some(r) = signed(plain[0], role_short) {
                        let inv = match r.strip_prefix("__inv__") {
                            Some(base) => base.to_string(),
                            None => format!("__inv__{r}"),
                        };
                        input.merging_roles.insert(inv);
                    }
                }
                "ReflexiveObjectProperty" if !plain.is_empty() => {
                    if let Some(r) = signed(plain[0], role_short) {
                        let base = r.strip_prefix("__inv__").unwrap_or(&r).to_string();
                        input.self_roles.insert(base.clone());
                        input.named_roles.insert(base);
                    }
                }
                "ClassAssertion" => {
                    if let Some(c) = plain.first() {
                        walk(c, spec, role_short);
                    }
                }
                "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion" | "SameIndividual"
                | "DifferentIndividuals" => {
                    // An anonymous individual linked to others is part of
                    // the ABox graph, which the bound does not model; one
                    // with class assertions only is an isolated element.
                    if plain.iter().any(|a| a.as_atom().is_some_and(|t| t.starts_with("_:"))) {
                        spec.anonymous_links = true;
                    }
                }
                "Declaration" | "AnnotationAssertion" | "DataPropertyAssertion"
                | "NegativeDataPropertyAssertion" => {}
                _ => {
                    for a in plain {
                        walk(a, spec, role_short);
                    }
                }
            }
        }

        let mut fenced_chain = false;
        for row in rbox {
            if row.first().map(String::as_str) == Some("fenced")
                && row.get(1).map(String::as_str) == Some("role-chain")
            {
                fenced_chain = true;
            }
        }
        let mut spec = ExcursionSpec::default();
        if crate::frontend::parse::for_each_ontology_child(text, |node| {
            if axiom_has_nontaut_builtin_prop(node, expand, false) {
                spec.nontaut_builtin_prop = true;
            }
            walk(node, &mut spec, role_short);
            Ok(())
        })
        .is_err()
        {
            return None;
        }
        // Fail closed on anonymous ABox links, non-tautological uses of
        // `owl:topObjectProperty` / `owl:bottomObjectProperty`, or fenced role
        // chains. Keep the populated `spec.input` even when there are no
        // composite or merging roles: `excursion_roles` already returns empty
        // immediately for `excursion_spec` (`flag_named_self_and_nominal = false`),
        // while `fresh_spec` (`flag_named_self_and_nominal = true`) needs
        // `self_roles`, `nominal_roles`, and `merge_into_named` intact so bare
        // declared individuals do not miss tautological `HasSelf` / `HasValue`
        // / `ObjectOneOf` rows (OLDER-3).
        if spec.anonymous_links || spec.nontaut_builtin_prop || fenced_chain {
            return None;
        }
        spec.global = spec.input.merge_into_named || !spec.input.nominal_roles.is_empty();
        Some(spec)
    }
}

/// Upper bound on the edges between named elements `0..n` that a model can
/// add through anonymous elements, beyond the named edges of `edge_set`: for
/// every role of `excursion_roles`, every pair of named elements in one
/// component. Components follow the named edges of `edge_set` (an anonymous
/// tree hangs under one named individual and merges only with the named
/// neighbours of its root), and are one when a nominal edge or a merge into a
/// nominal lets an anonymous tree reach any nominal individual.
struct ExcursionBound {
    /// Roles (short names) that may hold between named individuals through
    /// an anonymous element.
    roles: Vec<String>,
    /// Component of each named element.
    comp: Vec<usize>,
    /// Number of named elements per component.
    comp_size: HashMap<usize, usize>,
}

impl ExcursionBound {
    fn compute(
        spec: &ExcursionSpec,
        rbox: &[Vec<String>],
        n: usize,
        edge_set: &HashSet<(usize, String, usize)>,
    ) -> ExcursionBound {
        let mut input = spec.input.clone();
        for (u, r, v) in edge_set {
            if *u < n && *v < n {
                input.named_roles.insert(r.clone());
            }
        }
        let roles: Vec<String> =
            crate::frontend::named_role_bound::excursion_roles(rbox, &input).into_iter().collect();
        let mut uf: Vec<usize> = (0..n).collect();
        fn find(uf: &mut [usize], mut x: usize) -> usize {
            while uf[x] != x {
                uf[x] = uf[uf[x]];
                x = uf[x];
            }
            x
        }
        if !roles.is_empty() {
            if spec.global {
                for x in 1..n {
                    uf[x] = 0;
                }
            } else {
                for (u, _, v) in edge_set {
                    if *u < n && *v < n {
                        let (ru, rv) = (find(&mut uf, *u), find(&mut uf, *v));
                        if ru != rv {
                            uf[ru.max(rv)] = ru.min(rv);
                        }
                    }
                }
            }
        }
        let comp: Vec<usize> = (0..n).map(|u| find(&mut uf, u)).collect();
        let mut comp_size: HashMap<usize, usize> = HashMap::new();
        for &c in &comp {
            *comp_size.entry(c).or_default() += 1;
        }
        ExcursionBound { roles, comp, comp_size }
    }

    /// Whether every candidate edge is already in `proved` (named part).
    fn all_proved(&self, proved: &HashSet<(usize, String, usize)>) -> bool {
        if self.roles.is_empty() {
            return true;
        }
        let n = self.comp.len();
        let mut count: HashMap<(&str, usize), usize> = HashMap::new();
        for (u, r, v) in proved {
            if *u < n && *v < n && self.comp[*u] == self.comp[*v] {
                *count.entry((r.as_str(), self.comp[*u])).or_default() += 1;
            }
        }
        self.roles.iter().all(|r| {
            self.comp_size
                .iter()
                .all(|(c, size)| count.get(&(r.as_str(), *c)).copied().unwrap_or(0) == size * size)
        })
    }
}


/// Walk ONLY OWL 2 DL individual positions in a top-level ontology child
/// (failing closed by recording all atoms on unknown heads). Under OWL 2 DL
/// punning, an IRI declared as both `Class` and `NamedIndividual` whose only
/// logical occurrences are in class/property/annotation positions (e.g.
/// `SubClassOf(:C :D)`) is unconstrained as an individual.
fn collect_individual_mentions_in_node(
    node: &Node<'_>,
    resolve_ind: &dyn Fn(&str) -> Option<String>,
    out: &mut HashSet<String>,
) {
    fn record_atom(
        node: &Node<'_>,
        resolve_ind: &dyn Fn(&str) -> Option<String>,
        out: &mut HashSet<String>,
    ) {
        if let Some(tok) = node.as_atom() {
            if let Some(p) = resolve_ind(tok) {
                out.insert(p);
            }
        } else {
            record_all_atoms(node, resolve_ind, out);
        }
    }
    fn record_all_atoms(
        node: &Node<'_>,
        resolve_ind: &dyn Fn(&str) -> Option<String>,
        out: &mut HashSet<String>,
    ) {
        match node {
            Node::Atom(tok) => {
                if let Some(p) = resolve_ind(tok) {
                    out.insert(p);
                }
            }
            Node::List("Annotation", _) => {}
            Node::List(_, args) => {
                for a in args {
                    record_all_atoms(a, resolve_ind, out);
                }
            }
        }
    }
    fn walk_class_expr(
        node: &Node<'_>,
        resolve_ind: &dyn Fn(&str) -> Option<String>,
        out: &mut HashSet<String>,
    ) {
        let Node::List(head, args) = node else {
            return;
        };
        let plain: Vec<&Node<'_>> = args
            .iter()
            .filter(|a| a.head() != Some("Annotation"))
            .collect();
        match *head {
            "ObjectOneOf" => {
                for a in plain {
                    record_atom(a, resolve_ind, out);
                }
            }
            "ObjectHasValue" if plain.len() == 2 => {
                record_atom(plain[1], resolve_ind, out);
            }
            "ObjectIntersectionOf" | "ObjectUnionOf" => {
                for a in plain {
                    walk_class_expr(a, resolve_ind, out);
                }
            }
            "ObjectComplementOf" if plain.len() == 1 => {
                walk_class_expr(plain[0], resolve_ind, out);
            }
            "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" if plain.len() == 2 => {
                walk_class_expr(plain[1], resolve_ind, out);
            }
            "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
                if plain.len() == 2 || plain.len() == 3 =>
            {
                if let Some(filler) = plain.get(2) {
                    walk_class_expr(filler, resolve_ind, out);
                }
            }
            "ObjectHasSelf"
            | "DataSomeValuesFrom"
            | "DataAllValuesFrom"
            | "DataHasValue"
            | "DataMinCardinality"
            | "DataMaxCardinality"
            | "DataExactCardinality" => {}
            _ => record_all_atoms(node, resolve_ind, out),
        }
    }

    let Node::List(head, args) = node else {
        return;
    };
    if matches!(
        *head,
        "Declaration"
            | "AnnotationAssertion"
            | "Annotation"
            | "Import"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "SubObjectPropertyOf"
            | "EquivalentObjectProperties"
            | "DisjointObjectProperties"
            | "InverseObjectProperties"
            | "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
            | "ReflexiveObjectProperty"
            | "IrreflexiveObjectProperty"
            | "SymmetricObjectProperty"
            | "AsymmetricObjectProperty"
            | "TransitiveObjectProperty"
            | "SubDataPropertyOf"
            | "EquivalentDataProperties"
            | "DisjointDataProperties"
            | "DataPropertyRange"
            | "FunctionalDataProperty"
            | "DatatypeDefinition"
    ) {
        return;
    }
    let plain: Vec<&Node<'_>> = args
        .iter()
        .filter(|a| a.head() != Some("Annotation"))
        .collect();
    match *head {
        "ClassAssertion" if plain.len() == 2 => {
            walk_class_expr(plain[0], resolve_ind, out);
            record_atom(plain[1], resolve_ind, out);
        }
        "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion" if plain.len() == 3 => {
            record_atom(plain[1], resolve_ind, out);
            record_atom(plain[2], resolve_ind, out);
        }
        "DataPropertyAssertion" | "NegativeDataPropertyAssertion" if plain.len() >= 3 => {
            record_atom(plain[1], resolve_ind, out);
        }
        "SameIndividual" | "DifferentIndividuals" => {
            for a in plain {
                record_atom(a, resolve_ind, out);
            }
        }
        "SubClassOf" | "EquivalentClasses" | "DisjointClasses" | "DisjointUnion" => {
            for a in plain {
                walk_class_expr(a, resolve_ind, out);
            }
        }
        "ObjectPropertyDomain" | "ObjectPropertyRange" | "DataPropertyDomain"
            if plain.len() == 2 =>
        {
            walk_class_expr(plain[1], resolve_ind, out);
        }
        "HasKey" if !plain.is_empty() => {
            walk_class_expr(plain[0], resolve_ind, out);
        }
        _ => record_all_atoms(node, resolve_ind, out),
    }
}

/// Axiom kinds that hold vacuously at a fresh bare element (which has no edges
/// and no assertions about it) whatever their arguments.
fn is_bare_edge_only_axiom(head: &str) -> bool {
    matches!(
        head,
        "SubObjectPropertyOf"
            | "EquivalentObjectProperties"
            | "DisjointObjectProperties"
            | "InverseObjectProperties"
            | "ObjectPropertyDomain"
            | "ObjectPropertyRange"
            | "FunctionalObjectProperty"
            | "InverseFunctionalObjectProperty"
            | "SymmetricObjectProperty"
            | "AsymmetricObjectProperty"
            | "IrreflexiveObjectProperty"
            | "TransitiveObjectProperty"
            | "SubDataPropertyOf"
            | "EquivalentDataProperties"
            | "DisjointDataProperties"
            | "DataPropertyDomain"
            | "DataPropertyRange"
            | "FunctionalDataProperty"
            | "DatatypeDefinition"
            | "ClassAssertion"
            | "ObjectPropertyAssertion"
            | "DataPropertyAssertion"
            | "NegativeObjectPropertyAssertion"
            | "NegativeDataPropertyAssertion"
            | "SameIndividual"
            | "DifferentIndividuals"
    )
}

fn eval_class_expr_at_bare(
    n: &Node,
    s_a: &BTreeSet<String>,
    expand: &dyn Fn(&str) -> String,
) -> Option<bool> {
    match n {
        Node::Atom(t) => {
            let iri = expand(t);
            if iri == crate::frontend::iri::OWL_THING_IRI {
                Some(true)
            } else if iri == crate::frontend::iri::OWL_NOTHING_IRI {
                Some(false)
            } else {
                Some(s_a.contains(&iri))
            }
        }
        Node::List(h, args) => {
            let args: Vec<&Node> = args
                .iter()
                .filter(|a| !matches!(a, Node::List("Annotation", _)))
                .collect();
            let num = |i: usize| {
                args.get(i)
                    .and_then(|a| a.as_atom())
                    .and_then(|a| a.parse::<u64>().ok())
            };
            match *h {
                "ObjectIntersectionOf" => {
                    let mut all = true;
                    for a in &args {
                        all &= eval_class_expr_at_bare(a, s_a, expand)?;
                    }
                    Some(all)
                }
                "ObjectUnionOf" => {
                    let mut any = false;
                    for a in &args {
                        any |= eval_class_expr_at_bare(a, s_a, expand)?;
                    }
                    Some(any)
                }
                "ObjectComplementOf" if args.len() == 1 => {
                    eval_class_expr_at_bare(args[0], s_a, expand).map(|b| !b)
                }
                "ObjectSomeValuesFrom"
                | "DataSomeValuesFrom"
                | "ObjectHasValue"
                | "DataHasValue"
                | "ObjectHasSelf"
                | "ObjectOneOf" => Some(false),
                "ObjectAllValuesFrom"
                | "DataAllValuesFrom"
                | "ObjectMaxCardinality"
                | "DataMaxCardinality" => Some(true),
                "ObjectMinCardinality"
                | "DataMinCardinality"
                | "ObjectExactCardinality"
                | "DataExactCardinality" => num(0).map(|n| n == 0),
                _ => None,
            }
        }
    }
}

fn eval_tbox_axiom_at_bare(
    head: &str,
    args: &[&Node],
    s_a: &BTreeSet<String>,
    expand: &dyn Fn(&str) -> String,
) -> bool {
    let vals = || -> Option<Vec<bool>> {
        args.iter()
            .map(|a| eval_class_expr_at_bare(a, s_a, expand))
            .collect()
    };
    match head {
        "SubClassOf" => match vals() {
            Some(v) if v.len() == 2 => !v[0] || v[1],
            _ => false,
        },
        "EquivalentClasses" => match vals() {
            Some(v) => v.windows(2).all(|w| w[0] == w[1]),
            None => false,
        },
        "DisjointClasses" => match vals() {
            Some(v) => v.iter().filter(|b| **b).count() <= 1,
            None => false,
        },
        _ => true,
    }
}

/// Whether every logical axiom in `text` holds at a fresh bare element with no
/// atomic classes (`S = ∅`), no outgoing/incoming object edges, and no data
/// values. When true, any individual occurring in no individual position can be
/// re-pointed to such a fresh element in every model of `O`, so it can have no
/// entailed VALUE rows.
fn empty_bare_element_is_model_safe(text: &str, expand: &dyn Fn(&str) -> String) -> bool {
    let empty: BTreeSet<String> = BTreeSet::new();
    let mut ok = true;
    let parsed = crate::frontend::parse::for_each_ontology_child(text, |node| {
        if !ok {
            return Ok(());
        }
        if axiom_has_nontaut_builtin_prop(node, expand, true) {
            ok = false;
            return Ok(());
        }
        let Node::List(head, raw_args) = node else {
            return Ok(());
        };
        match *head {
            "Declaration"
            | "AnnotationAssertion"
            | "Import"
            | "Annotation"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange" => {}
            "ReflexiveObjectProperty" | "HasKey" | "DLSafeRule" | "DisjointUnion" => {
                ok = false;
            }
            "SubClassOf" | "EquivalentClasses" | "DisjointClasses" => {
                let args: Vec<&Node> = raw_args
                    .iter()
                    .filter(|n| !matches!(n, Node::List("Annotation", _)))
                    .collect();
                if !eval_tbox_axiom_at_bare(head, &args, &empty, expand) {
                    ok = false;
                }
            }
            _ if is_bare_edge_only_axiom(head) => {}
            _ => {
                ok = false;
            }
        }
        Ok(())
    });
    parsed.is_ok() && ok
}

/// Public names of the individuals that occur only in declarations,
/// annotations and `ClassAssertion(A, a)` with a named `A`, and at which every
/// logical axiom holds for a bare element: atomic classes exactly the asserted
/// `A`s, no successors, no data values. Empty when the source uses the
/// universal role, reflexive roles, or a construct `eval_class_expr_at_bare`
/// does not evaluate.
fn bare_unconstrained_individuals(
    text: &str,
    ind_of: &dyn Fn(&str) -> Option<String>,
    expand: &dyn Fn(&str) -> String,
) -> HashSet<String> {
    let logical = |n: &Node| !matches!(n, Node::List("Annotation", _));
    let mut asserted: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut constrained: HashSet<String> = HashSet::new();
    let mut ok = true;
    let parsed = crate::frontend::parse::for_each_ontology_child(text, |node| {
        if !ok {
            return Ok(());
        }
        if axiom_has_nontaut_builtin_prop(node, expand, true) {
            ok = false;
            return Ok(());
        }
        let Some(head) = node.head() else {
            return Ok(());
        };
        let args: Vec<&Node> = match node {
            Node::List(_, a) => a.iter().filter(|n| logical(n)).collect(),
            _ => Vec::new(),
        };
        match head {
            "Declaration"
            | "AnnotationAssertion"
            | "Import"
            | "Annotation"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange" => return Ok(()),
            "ClassAssertion" if args.len() == 2 => {
                if let (Some(c), Some(i)) = (args[0].as_atom(), args[1].as_atom()) {
                    if let Some(p) = ind_of(i) {
                        asserted.entry(p).or_default().insert(expand(c));
                        return Ok(());
                    }
                }
            }
            "ReflexiveObjectProperty" | "HasKey" | "DLSafeRule" | "DisjointUnion" => {
                ok = false;
                return Ok(());
            }
            _ => {}
        }
        if !is_bare_edge_only_axiom(head)
            && !matches!(head, "SubClassOf" | "EquivalentClasses" | "DisjointClasses")
        {
            ok = false;
            return Ok(());
        }
        collect_individual_mentions_in_node(node, ind_of, &mut constrained);
        Ok(())
    });
    if parsed.is_err() || !ok {
        return HashSet::new();
    }
    let candidates: Vec<(String, BTreeSet<String>)> = asserted
        .into_iter()
        .filter(|(p, _)| !constrained.contains(p))
        .collect();
    if candidates.is_empty() {
        return HashSet::new();
    }
    // Evaluate all distinct asserted class sets `S_a` in a single pass over
    // `text` rather than re-parsing multi-megabyte ontologies per class set.
    let mut set_to_idx: HashMap<BTreeSet<String>, usize> = HashMap::new();
    let mut unique_sets: Vec<BTreeSet<String>> = Vec::new();
    let mut cand_idx: Vec<(String, usize)> = Vec::with_capacity(candidates.len());
    for (p, s_a) in candidates {
        let idx = if let Some(&existing) = set_to_idx.get(&s_a) {
            existing
        } else {
            let next = unique_sets.len();
            unique_sets.push(s_a.clone());
            set_to_idx.insert(s_a, next);
            next
        };
        cand_idx.push((p, idx));
    }
    let mut holds: Vec<bool> = vec![true; unique_sets.len()];
    let mut remaining = holds.len();
    let eval_ok = crate::frontend::parse::for_each_ontology_child(text, |node| {
        if remaining == 0 {
            return Ok(());
        }
        let Node::List(h, raw_args) = node else {
            return Ok(());
        };
        if !matches!(*h, "SubClassOf" | "EquivalentClasses" | "DisjointClasses") {
            return Ok(());
        }
        let args: Vec<&Node> = raw_args
            .iter()
            .filter(|n| !matches!(n, Node::List("Annotation", _)))
            .collect();
        for (i, s_a) in unique_sets.iter().enumerate() {
            if holds[i] && !eval_tbox_axiom_at_bare(h, &args, s_a, expand) {
                holds[i] = false;
                remaining -= 1;
            }
        }
        Ok(())
    });
    if eval_ok.is_err() {
        return HashSet::new();
    }
    #[cfg(debug_assertions)]
    {
        for (i, s_a) in unique_sets.iter().enumerate().take(16) {
            let mut single_ok = true;
            let _ = crate::frontend::parse::for_each_ontology_child(text, |node| {
                if !single_ok {
                    return Ok(());
                }
                let Node::List(h, raw_args) = node else {
                    return Ok(());
                };
                if !matches!(*h, "SubClassOf" | "EquivalentClasses" | "DisjointClasses") {
                    return Ok(());
                }
                let args: Vec<&Node> = raw_args
                    .iter()
                    .filter(|n| !matches!(n, Node::List("Annotation", _)))
                    .collect();
                if !eval_tbox_axiom_at_bare(h, &args, s_a, expand) {
                    single_ok = false;
                }
                Ok(())
            });
            debug_assert_eq!(
                holds[i], single_ok,
                "single-pass bare_unconstrained_individuals disagreed with per-set evaluation"
            );
        }
    }
    let mut out = HashSet::new();
    for (p, idx) in cand_idx {
        if holds[idx] {
            out.insert(p);
        }
    }
    out
}

fn add_card_qual_filler_roles(
    cardinalities: &[crate::json_io::CardMeta],
    canon_role: &dyn Fn(&str) -> (String, bool),
    canon_concept: &dyn Fn(&str) -> String,
    qual_filler_roles: &mut HashMap<String, Vec<(String, bool)>>,
) {
    for card in cardinalities {
        if !card.min {
            let (r_short, inv) = canon_role(&card.role);
            let f_c = canon_concept(&card.filler);
            if f_c != crate::frontend::iri::OWL_THING_IRI {
                let entry = qual_filler_roles.entry(f_c).or_default();
                let pair = (r_short, inv);
                if !entry.contains(&pair) {
                    entry.push(pair);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::config::Config;
    use super::super::realize::{classify_extended, TypeMode};
    use super::super::tmpfile::TempPath;
    use super::*;

    fn assert_model_abox_matches_probe_oracle(name: &str, ofn: &str) {
        let _test_env = crate::test_env::write();
        let _env = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "auto");
        std::env::set_var("KM_THREADS", "1");
        let path = TempPath::new(&format!("-{name}.ofn"));
        std::fs::write(path.path(), ofn).unwrap();
        let cfg = Config::from_env();

        let model_ext = classify_extended(
            &cfg,
            path.path(),
            Some(TypeMode::All),
            false,
            false,
            false,
            true,
            true,
        )
        .unwrap();

        let probe_ext = {
            let _g = crate::routing::EnvironmentGuard::capture();
            std::env::set_var("KM_ABOX_PROBES_ONLY", "1");
            classify_extended(
                &cfg,
                path.path(),
                Some(TypeMode::All),
                false,
                false,
                false,
                true,
                true,
            )
            .unwrap()
        };

        assert_eq!(
            model_ext.abox.values, probe_ext.abox.values,
            "VALUE mismatch on {name} (auto)"
        );
        assert_eq!(
            model_ext.abox.different, probe_ext.abox.different,
            "DIFFERENT mismatch on {name} (auto)"
        );

        if !ofn.contains("HasKey(") {
            let _g = crate::routing::EnvironmentGuard::capture();
            crate::routing::Route::HtBridge.apply_environment();
            std::env::set_var("KM_ROUTE", "ht_bridge");
            std::env::set_var("KM_REALIZE_ANY_ROUTE", "1");
            std::env::set_var("KM_THREADS", "1");
            let ht_cfg = Config::from_env();
            let ht_ext = classify_extended(
                &ht_cfg,
                path.path(),
                Some(TypeMode::All),
                false,
                false,
                false,
                true,
                true,
            )
            .unwrap();
            assert_eq!(
                ht_ext.abox.values, probe_ext.abox.values,
                "VALUE mismatch on {name} (ht_bridge)"
            );
            assert_eq!(
                ht_ext.abox.different, probe_ext.abox.different,
                "DIFFERENT mismatch on {name} (ht_bridge)"
            );
        }
    }

    #[test]
    fn abox_rows_extension_retains_merged_targets_on_adv_ofn() {
        let _test_env = crate::test_env::read();
        let adv = std::fs::read_to_string(
            "/mnt/data1/leechuck/km-work/v170/scratch/review/e9/adv.ofn",
        )
        .unwrap_or_else(|_| {
            include_str!("../../src/frontend/named_role_bound.rs")
                .split("const ADV_OFN: &str = r#\"")
                .nth(1)
                .unwrap()
                .split("\"#;")
                .next()
                .unwrap()
                .to_owned()
        });
        let (canon, individuals) = super::super::realize::canonical_individuals(&adv).unwrap();
        let roles = super::super::properties::canonical_properties(&canon).unwrap();
        let (_ext, abox_probes) = extension(&canon, &roles, &individuals, true, false);
        let has_probe_for = |role_iri: &str, ind_iri: &str| -> bool {
            let r_idx = abox_probes.roles.iter().position(|r| r == role_iri).unwrap();
            let b_idx = abox_probes
                .individuals
                .iter()
                .position(|i| i == ind_iri)
                .unwrap();
            abox_probes
                .probes
                .values()
                .any(|&p| p == Probe::Value(r_idx, b_idx))
        };
        assert!(has_probe_for("http://ex.org/s6", "http://ex.org/c6"));
        assert!(has_probe_for("http://ex.org/s12", "http://ex.org/c12"));
        assert!(has_probe_for("http://ex.org/t14", "http://ex.org/b14"));
        assert!(has_probe_for("http://ex.org/r10", "http://ex.org/a10"));
        assert!(!has_probe_for("http://ex.org/s6", "http://ex.org/z0"));
    }

    #[test]
    fn abox_rows_extension_retains_targets_across_16_adversarial_cases() {
        let _test_env = crate::test_env::read();
        let mut pad = String::new();
        for i in 0..8 {
            pad.push_str(&format!("Declaration(ObjectProperty(:pad{i}))\n"));
        }
        for i in 0..40 {
            pad.push_str(&format!("Declaration(NamedIndividual(:z{i}))\n"));
        }
        let cases: &[(&str, &str, &[&str])] = &[
            (
                "functional_role_chain_merge",
                r#"Declaration(ObjectProperty(:f1)) Declaration(ObjectProperty(:f2))
                   Declaration(ObjectProperty(:f3)) Declaration(ObjectProperty(:other))
                   FunctionalObjectProperty(:f1) FunctionalObjectProperty(:f2) FunctionalObjectProperty(:f3)
                   ObjectPropertyAssertion(:f1 :a :b1) ObjectPropertyAssertion(:f1 :a :b2)
                   ObjectPropertyAssertion(:f2 :b1 :c1) ObjectPropertyAssertion(:f2 :b2 :c2)
                   ObjectPropertyAssertion(:f3 :c1 :d1) ObjectPropertyAssertion(:f3 :c2 :d2)
                   ObjectPropertyAssertion(:other :x :d1)"#,
                &[":d1", ":d2"],
            ),
            (
                "functional_chain_with_has_value_merge",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:f1)) Declaration(ObjectProperty(:f2)) Declaration(ObjectProperty(:other))
                   FunctionalObjectProperty(:f1) FunctionalObjectProperty(:f2)
                   ObjectPropertyAssertion(:f1 :a :b1)
                   SubClassOf(:A ObjectHasValue(:f1 :b2)) ClassAssertion(:A :a)
                   ObjectPropertyAssertion(:f2 :b1 :c1) ObjectPropertyAssertion(:f2 :b2 :c2)
                   ObjectPropertyAssertion(:other :x :c1)"#,
                &[":c1", ":c2"],
            ),
            (
                "asserted_target_with_has_value_under_inverse",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:other))
                   InverseObjectProperties(:r :s) FunctionalObjectProperty(:r)
                   ObjectPropertyAssertion(:s :b :a)
                   SubClassOf(:A ObjectHasValue(:r :c)) ClassAssertion(:A :a)
                   ObjectPropertyAssertion(:other :d :b)"#,
                &[":b", ":c"],
            ),
            (
                "asserted_target_with_inverse_of_has_value",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:other))
                   InverseObjectProperties(:r :s) FunctionalObjectProperty(:r)
                   ObjectPropertyAssertion(:r :a :b)
                   SubClassOf(:A ObjectHasValue(ObjectInverseOf(:s) :c)) ClassAssertion(:A :a)
                   ObjectPropertyAssertion(:other :d :b)"#,
                &[":b", ":c"],
            ),
            (
                "inverse_has_value_source_merge",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:d))
                   InverseObjectProperties(:r :s) FunctionalObjectProperty(:r)
                   ObjectPropertyAssertion(:r :a :b)
                   SubClassOf(:A ObjectHasValue(:s :a)) ClassAssertion(:A :c)
                   ObjectPropertyAssertion(:other :d :b)"#,
                &[":b", ":c"],
            ),
            (
                "max_cardinality_1_on_inverse_role",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   SubClassOf(:A ObjectMaxCardinality(1 ObjectInverseOf(:r)))
                   ClassAssertion(:A :x)
                   ObjectPropertyAssertion(:r :a :x) ObjectPropertyAssertion(:r :b :x)
                   ObjectPropertyAssertion(:other :d :a)"#,
                &[":a", ":b"],
            ),
            (
                "exact_cardinality_1_on_inverse_role_with_has_value",
                r#"Declaration(Class(:A)) Declaration(Class(:B))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:x))
                   SubClassOf(:A ObjectExactCardinality(1 ObjectInverseOf(:r)))
                   ClassAssertion(:A :x)
                   ObjectPropertyAssertion(:r :a :x)
                   SubClassOf(:B ObjectHasValue(:r :x)) ClassAssertion(:B :b)
                   ObjectPropertyAssertion(:other :d :a)"#,
                &[":a", ":b"],
            ),
            (
                "merge_feeding_property_chain",
                r#"Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r1))
                   Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:other))
                   FunctionalObjectProperty(:f)
                   ObjectPropertyAssertion(:f :x :b1) ObjectPropertyAssertion(:f :x :b2)
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :other)
                   ObjectPropertyAssertion(:r1 :a :b1) ObjectPropertyAssertion(:r2 :b2 :c)"#,
                &[":c"],
            ),
            (
                "two_merges_feeding_property_chain",
                r#"Declaration(ObjectProperty(:f1)) Declaration(ObjectProperty(:f2))
                   Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:other))
                   FunctionalObjectProperty(:f1) InverseFunctionalObjectProperty(:f2)
                   ObjectPropertyAssertion(:f1 :u :b1) ObjectPropertyAssertion(:f1 :u :b2)
                   ObjectPropertyAssertion(:f2 :c1 :v) ObjectPropertyAssertion(:f2 :c2 :v)
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :other)
                   ObjectPropertyAssertion(:r1 :a :b1)
                   ObjectPropertyAssertion(:r2 :b2 :c1)"#,
                &[":c1", ":c2"],
            ),
            (
                "reflexive_and_has_self_in_chain_and_merge",
                r#"Declaration(Class(:B))
                   Declaration(ObjectProperty(:refl)) Declaration(ObjectProperty(:s))
                   Declaration(ObjectProperty(:fself)) Declaration(ObjectProperty(:other))
                   ReflexiveObjectProperty(:refl)
                   SubObjectPropertyOf(ObjectPropertyChain(:refl :s) :other)
                   ObjectPropertyAssertion(:s :a :b)
                   FunctionalObjectProperty(:fself)
                   SubClassOf(:B ObjectHasSelf(:fself)) ClassAssertion(:B :m1)
                   ObjectPropertyAssertion(:fself :m1 :m2)
                   ObjectPropertyAssertion(:other :d :m1)"#,
                &[":b", ":m1", ":m2"],
            ),
            (
                "symmetric_and_transitive_with_merge",
                r#"Declaration(ObjectProperty(:sym)) Declaration(ObjectProperty(:other))
                   Declaration(ObjectProperty(:f))
                   SymmetricObjectProperty(:sym) TransitiveObjectProperty(:other)
                   SubObjectPropertyOf(:sym :other) FunctionalObjectProperty(:f)
                   ObjectPropertyAssertion(:sym :b1 :a)
                   ObjectPropertyAssertion(:f :x :b1) ObjectPropertyAssertion(:f :x :b2)
                   ObjectPropertyAssertion(:other :b2 :c)"#,
                &[":a", ":b1", ":b2", ":c"],
            ),
            (
                "symmetric_with_has_value",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   SymmetricObjectProperty(:other)
                   SubClassOf(:A ObjectHasValue(:other :b)) ClassAssertion(:A :a)"#,
                &[":a", ":b"],
            ),
            (
                "equivalent_properties_with_inverses_and_merge",
                r#"Declaration(ObjectProperty(:p1)) Declaration(ObjectProperty(:p2))
                   Declaration(ObjectProperty(:p3)) Declaration(ObjectProperty(:other))
                   EquivalentObjectProperties(:p1 :p2)
                   InverseObjectProperties(:p2 :p3)
                   FunctionalObjectProperty(:p2)
                   ObjectPropertyAssertion(:p1 :a :b1)
                   ObjectPropertyAssertion(:p3 :b2 :a)
                   ObjectPropertyAssertion(:other :d :b1)"#,
                &[":b1", ":b2"],
            ),
            (
                "role_hierarchy_with_inverses_and_has_value",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))
                   Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:other))
                   SubObjectPropertyOf(:r ObjectInverseOf(:s))
                   SubObjectPropertyOf(ObjectInverseOf(:s) :t)
                   SubClassOf(:A ObjectHasValue(:r :b)) ClassAssertion(:A :a)
                   FunctionalObjectProperty(:t)
                   ObjectPropertyAssertion(:t :a :c)
                   ObjectPropertyAssertion(:other :d :b)"#,
                &[":b", ":c"],
            ),
            (
                "same_individual_chain_of_length_4",
                r#"Declaration(ObjectProperty(:other))
                   SameIndividual(:i1 :i2)
                   SameIndividual(:i2 :i3)
                   SameIndividual(:i3 :i4)
                   SameIndividual(:i4 :i5)
                   ObjectPropertyAssertion(:other :src :i1)"#,
                &[":i1", ":i2", ":i3", ":i4", ":i5"],
            ),
            (
                "nary_chain_with_has_value_and_same_individual",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:f))
                   Declaration(ObjectProperty(:other))
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3) :other)
                   SubClassOf(:A ObjectHasValue(:r1 :b1)) ClassAssertion(:A :a)
                   SameIndividual(:b1 :b2)
                   ObjectPropertyAssertion(:r2 :b2 :c1)
                   FunctionalObjectProperty(:f)
                   ObjectPropertyAssertion(:f :u :c1) ObjectPropertyAssertion(:f :u :c2)
                   ObjectPropertyAssertion(:r3 :c2 :d)"#,
                &[":d"],
            ),
            (
                "subproperty_of_functional_feeding_chain",
                r#"Declaration(ObjectProperty(:subf)) Declaration(ObjectProperty(:f))
                   Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:other))
                   SubObjectPropertyOf(:subf :f)
                   FunctionalObjectProperty(:f)
                   ObjectPropertyAssertion(:subf :u :b1) ObjectPropertyAssertion(:subf :u :b2)
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :other)
                   ObjectPropertyAssertion(:r1 :a :b1) ObjectPropertyAssertion(:r2 :b2 :c)"#,
                &[":c"],
            ),
        ];

        for (name, body, expected) in cases {
            let doc = format!("Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/{name}>\n{pad}{body}\n)");
            let (canon, individuals) = super::super::realize::canonical_individuals(&doc).unwrap();
            let roles = super::super::properties::canonical_properties(&canon).unwrap();
            assert!(roles.len() * individuals.len() >= 256);
            let (_ext, abox_probes) = extension(&canon, &roles, &individuals, true, false);
            let r_idx = abox_probes.roles.iter().position(|r| r == "http://ex.org/other").unwrap();
            for &exp in *expected {
                let full_exp = format!("http://ex.org/{}", exp.strip_prefix(':').unwrap_or(exp));
                let b_idx = abox_probes.individuals.iter().position(|i| i == &full_exp).unwrap();
                assert!(
                    abox_probes.probes.values().any(|&p| p == Probe::Value(r_idx, b_idx)),
                    "case {name}: missing probe for (http://ex.org/other, {full_exp})"
                );
            }
        }
    }

    #[test]
    fn abox_rows_extension_retains_targets_on_c4_c6_and_20_anonymous_routing_cases() {
        let _test_env = crate::test_env::read();
        let mut pad = String::new();
        for i in 0..10 {
            pad.push_str(&format!("Declaration(ObjectProperty(:pad{i}))\n"));
        }
        for i in 0..30 {
            pad.push_str(&format!("Declaration(NamedIndividual(:z{i}))\n"));
        }
        let cases: &[(&str, &str, &str, &[&str])] = &[
            (
                "c4_inv_func_anon_succ_inv_has_value",
                r#"Declaration(Class(:X4))
                   Declaration(ObjectProperty(:r4)) Declaration(ObjectProperty(:t4)) Declaration(ObjectProperty(:u4))
                   Declaration(NamedIndividual(:d4)) Declaration(NamedIndividual(:e4))
                   Declaration(NamedIndividual(:k4)) Declaration(NamedIndividual(:m4))
                   InverseFunctionalObjectProperty(:r4)
                   ClassAssertion(ObjectSomeValuesFrom(:r4 :X4) :d4)
                   SubClassOf(:X4 ObjectHasValue(ObjectInverseOf(:r4) :e4))
                   ObjectPropertyAssertion(:t4 :k4 :d4)
                   ObjectPropertyAssertion(:u4 :e4 :m4)"#,
                ":t4",
                &[":d4", ":e4"],
            ),
            (
                "c6_complement_min_cardinality_2_merge",
                r#"Declaration(ObjectProperty(:r6)) Declaration(ObjectProperty(:t6))
                   Declaration(NamedIndividual(:a6)) Declaration(NamedIndividual(:b6))
                   Declaration(NamedIndividual(:c6)) Declaration(NamedIndividual(:k6))
                   ClassAssertion(ObjectComplementOf(ObjectMinCardinality(2 :r6)) :a6)
                   ObjectPropertyAssertion(:r6 :a6 :b6)
                   ObjectPropertyAssertion(:r6 :a6 :c6)
                   ObjectPropertyAssertion(:t6 :k6 :b6)"#,
                ":t6",
                &[":b6", ":c6"],
            ),
            (
                "m01_inv_func_subrole_anon_succ_inv_has_value",
                r#"Declaration(Class(:X))
                   Declaration(ObjectProperty(:sub_r)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   SubObjectPropertyOf(:sub_r :r)
                   InverseFunctionalObjectProperty(:r)
                   ClassAssertion(ObjectSomeValuesFrom(:sub_r :X) :d)
                   SubClassOf(:X ObjectHasValue(ObjectInverseOf(:r) :e))
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
            (
                "m02_func_inv_existential_has_value",
                r#"Declaration(Class(:X))
                   Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   FunctionalObjectProperty(:f)
                   ClassAssertion(ObjectSomeValuesFrom(ObjectInverseOf(:f) :X) :d)
                   SubClassOf(:X ObjectHasValue(:f :e))
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
            (
                "m03_named_inv_prop_existential_func_has_value",
                r#"Declaration(Class(:X))
                   Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:inv_f)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   FunctionalObjectProperty(:f)
                   InverseObjectProperties(:f :inv_f)
                   ClassAssertion(ObjectSomeValuesFrom(:inv_f :X) :d)
                   SubClassOf(:X ObjectHasValue(:f :e))
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
            (
                "m04_min_card_anon_succ_max_card_inv_merge",
                r#"Declaration(Class(:A))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   SubClassOf(:A ObjectMaxCardinality(1 ObjectInverseOf(:r)))
                   ClassAssertion(ObjectMinCardinality(1 :r ObjectIntersectionOf(:A ObjectHasValue(ObjectInverseOf(:r) :e))) :d)
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
            (
                "m05_neg_min_card_2_inv_anon_merge",
                r#"Declaration(Class(:X))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   SubClassOf(:X ObjectComplementOf(ObjectMinCardinality(2 ObjectInverseOf(:r))))
                   SubClassOf(:X ObjectHasValue(ObjectInverseOf(:r) :e))
                   ClassAssertion(ObjectSomeValuesFrom(:r :X) :d)
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
            (
                "m06_subrole_anon_merge_with_asserted_superrole_target",
                r#"Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   FunctionalObjectProperty(:f)
                   SubObjectPropertyOf(:other :f)
                   ObjectPropertyAssertion(:f :a :b)
                   ClassAssertion(ObjectSomeValuesFrom(:other owl:Thing) :a)"#,
                ":other",
                &[":b"],
            ),
            (
                "m07_subrole_anon_merge_cascading_to_inv_func",
                r#"Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:k))
                   FunctionalObjectProperty(:f)
                   SubObjectPropertyOf(:r :f)
                   InverseFunctionalObjectProperty(:r)
                   ObjectPropertyAssertion(:f :b :c)
                   ObjectPropertyAssertion(:r :a :c)
                   ClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :b)
                   ObjectPropertyAssertion(:other :k :a)"#,
                ":other",
                &[":a", ":b"],
            ),
            (
                "m08_cascade_two_functional_roles_over_anon_witness",
                r#"Declaration(ObjectProperty(:f1)) Declaration(ObjectProperty(:f2)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   Declaration(NamedIndividual(:c1)) Declaration(NamedIndividual(:c2)) Declaration(NamedIndividual(:k))
                   FunctionalObjectProperty(:f1) FunctionalObjectProperty(:f2)
                   ObjectPropertyAssertion(:f1 :a :b)
                   ClassAssertion(ObjectSomeValuesFrom(:f1 ObjectHasValue(:f2 :c1)) :a)
                   ObjectPropertyAssertion(:f2 :b :c2)
                   ObjectPropertyAssertion(:other :k :c1)"#,
                ":other",
                &[":c1", ":c2"],
            ),
            (
                "m09_cascade_three_level_anon_functional_chain",
                r#"Declaration(ObjectProperty(:f1)) Declaration(ObjectProperty(:f2))
                   Declaration(ObjectProperty(:f3)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))
                   Declaration(NamedIndividual(:d1)) Declaration(NamedIndividual(:d2)) Declaration(NamedIndividual(:k))
                   FunctionalObjectProperty(:f1) FunctionalObjectProperty(:f2) FunctionalObjectProperty(:f3)
                   ObjectPropertyAssertion(:f1 :a :b)
                   ObjectPropertyAssertion(:f2 :b :c)
                   ObjectPropertyAssertion(:f3 :c :d2)
                   ClassAssertion(ObjectSomeValuesFrom(:f1 ObjectSomeValuesFrom(:f2 ObjectHasValue(:f3 :d1))) :a)
                   ObjectPropertyAssertion(:other :k :d1)"#,
                ":other",
                &[":d1", ":d2"],
            ),
            (
                "m10_chain_over_two_anon_middle_elements_with_nested_has_value",
                r#"Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:c))
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3) :other)
                   ClassAssertion(ObjectSomeValuesFrom(:r1 ObjectSomeValuesFrom(:r2 ObjectHasValue(:r3 :c))) :a)"#,
                ":other",
                &[":c"],
            ),
            (
                "m11_chain_over_anon_middle_via_named_inverse_existential",
                r#"Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   InverseObjectProperties(:r2 :s)
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :other)
                   ClassAssertion(ObjectSomeValuesFrom(:s ObjectHasValue(ObjectInverseOf(:r1) :a)) :b)"#,
                ":other",
                &[":b"],
            ),
            (
                "m12_chain_into_functional_merging_anon_leaf_with_named",
                r#"Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   SubObjectPropertyOf(:r2 :f)
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :other)
                   FunctionalObjectProperty(:f)
                   ClassAssertion(ObjectSomeValuesFrom(:r1 ObjectIntersectionOf(ObjectSomeValuesFrom(:r2 owl:Thing) ObjectHasValue(:f :b))) :a)"#,
                ":other",
                &[":b"],
            ),
            (
                "m13_chain_into_functional_cascading_to_inv_func_merge",
                r#"Declaration(Class(:X1)) Declaration(Class(:X2))
                   Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:f_sub1))
                   Declaration(ObjectProperty(:f_sub2)) Declaration(ObjectProperty(:g)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   Declaration(NamedIndividual(:k)) Declaration(NamedIndividual(:m))
                   FunctionalObjectProperty(:f)
                   SubObjectPropertyOf(:f_sub1 :f)
                   SubObjectPropertyOf(:f_sub2 :f)
                   InverseFunctionalObjectProperty(:g)
                   SubClassOf(:X1 ObjectHasValue(ObjectInverseOf(:f_sub1) :k))
                   SubClassOf(:X2 ObjectHasValue(ObjectInverseOf(:f_sub2) :k))
                   ClassAssertion(ObjectSomeValuesFrom(:g :X1) :a)
                   ClassAssertion(ObjectSomeValuesFrom(:g :X2) :b)
                   ObjectPropertyAssertion(:other :m :a)"#,
                ":other",
                &[":a", ":b"],
            ),
            (
                "m14_anon_witness_merged_by_inv_func_feeds_chain_middle",
                r#"Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))
                   Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:c))
                   Declaration(NamedIndividual(:k)) Declaration(NamedIndividual(:m))
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3) :other)
                   InverseFunctionalObjectProperty(:f)
                   ClassAssertion(ObjectSomeValuesFrom(:r1 ObjectSomeValuesFrom(:r2 ObjectHasValue(:f :k))) :a)
                   ObjectPropertyAssertion(:f :m :k)
                   ObjectPropertyAssertion(:r3 :m :c)"#,
                ":other",
                &[":c"],
            ),
            (
                "m15_tree_folding_across_two_functional_subroles",
                r#"Declaration(ObjectProperty(:f)) Declaration(ObjectProperty(:r1))
                   Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:inv_r2)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a))
                   FunctionalObjectProperty(:f)
                   SubObjectPropertyOf(:r1 :f)
                   SubObjectPropertyOf(:r2 :f)
                   InverseObjectProperties(:r2 :inv_r2)
                   SubObjectPropertyOf(ObjectPropertyChain(:r1 :inv_r2) :other)
                   ClassAssertion(ObjectIntersectionOf(ObjectSomeValuesFrom(:r1 owl:Thing) ObjectSomeValuesFrom(:r2 owl:Thing)) :a)"#,
                ":other",
                &[":a"],
            ),
            (
                "m16_inv_func_parent_merge_in_anon_tree_self_loop",
                r#"Declaration(ObjectProperty(:g)) Declaration(ObjectProperty(:f1))
                   Declaration(ObjectProperty(:f2)) Declaration(ObjectProperty(:inv_f2)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a))
                   InverseFunctionalObjectProperty(:g)
                   SubObjectPropertyOf(:f1 :g)
                   SubObjectPropertyOf(:f2 :g)
                   InverseObjectProperties(:f2 :inv_f2)
                   SubObjectPropertyOf(ObjectPropertyChain(:f1 :inv_f2) :other)
                   ClassAssertion(ObjectSomeValuesFrom(:f1 ObjectSomeValuesFrom(:inv_f2 owl:Thing)) :a)"#,
                ":other",
                &[":a"],
            ),
            (
                "m17_symmetric_func_anon_succ_has_value_merge",
                r#"Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   SymmetricObjectProperty(:r)
                   FunctionalObjectProperty(:r)
                   ClassAssertion(ObjectSomeValuesFrom(:r ObjectHasValue(:r :e)) :d)
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
            (
                "m18_transitive_role_over_two_anon_steps_and_func_merge",
                r#"Declaration(ObjectProperty(:other)) Declaration(ObjectProperty(:f))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))
                   Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:k))
                   TransitiveObjectProperty(:other)
                   FunctionalObjectProperty(:f)
                   ClassAssertion(ObjectSomeValuesFrom(:other ObjectSomeValuesFrom(:other ObjectHasValue(ObjectInverseOf(:f) :k))) :a)
                   ObjectPropertyAssertion(:f :k :b)
                   ObjectPropertyAssertion(:other :b :c)"#,
                ":other",
                &[":b", ":c"],
            ),
            (
                "m19_anon_has_self_on_inv_func_subrole_self_loop_and_merge",
                r#"Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:k))
                   InverseFunctionalObjectProperty(:r)
                   SubObjectPropertyOf(:s :r)
                   ClassAssertion(ObjectSomeValuesFrom(:r ObjectHasSelf(:s)) :a)
                   ObjectPropertyAssertion(:r :b :a)
                   ObjectPropertyAssertion(:other :k :a)"#,
                ":other",
                &[":a", ":b"],
            ),
            (
                "m20_neg_all_values_anon_witness_with_nested_has_value_merge",
                r#"Declaration(Class(:X))
                   Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:other))
                   Declaration(NamedIndividual(:d)) Declaration(NamedIndividual(:e)) Declaration(NamedIndividual(:k))
                   InverseFunctionalObjectProperty(:r)
                   SubClassOf(:X ObjectHasValue(ObjectInverseOf(:r) :e))
                   ClassAssertion(ObjectComplementOf(ObjectAllValuesFrom(:r ObjectComplementOf(:X))) :d)
                   ObjectPropertyAssertion(:other :k :d)"#,
                ":other",
                &[":d", ":e"],
            ),
        ];

        for (name, body, role, expected) in cases {
            let doc = format!("Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/{name}>\n{pad}{body}\n)");
            let (canon, individuals) = super::super::realize::canonical_individuals(&doc).unwrap();
            let roles = super::super::properties::canonical_properties(&canon).unwrap();
            assert!(roles.len() * individuals.len() >= 256);
            let (_ext, abox_probes) = extension(&canon, &roles, &individuals, true, false);
            let full_role = format!("http://ex.org/{}", role.strip_prefix(':').unwrap_or(role));
            let r_idx = abox_probes.roles.iter().position(|r| r == &full_role).unwrap();
            for &exp in *expected {
                let full_exp = format!("http://ex.org/{}", exp.strip_prefix(':').unwrap_or(exp));
                let b_idx = abox_probes.individuals.iter().position(|i| i == &full_exp).unwrap();
                assert!(
                    abox_probes.probes.values().any(|&p| p == Probe::Value(r_idx, b_idx)),
                    "case {name}: missing probe for ({full_role}, {full_exp})"
                );
            }
        }
    }

    #[test]
    fn d1_and_d2_supervisor_repros_and_adversarial_cases_match_exact_oracle() {
        let _test_env = crate::test_env::write();

        // Supervisor repro d1.ofn: merged individual triggers A ⊓ B ⊓ D ⊑ C with DisjointClasses(C, D)
        let d1 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/d1>\n\
            Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
            ClassAssertion(:A :a) ClassAssertion(:D :a) ClassAssertion(:B :b) ClassAssertion(:B :c) ClassAssertion(:A :c)\n\
            SubClassOf(ObjectIntersectionOf(:A :B :D) :C)\n\
            DisjointClasses(:C :D)\n)";
        assert_model_abox_matches_probe_oracle("d1", d1);

        // Supervisor repro d2.ofn: merged individual gets r-successor and s-successor with ∃r.⊤ ⊓ ∃s.⊤ ⊑ ⊥
        let d2 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/d2>\n\
            Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y))\n\
            ObjectPropertyAssertion(:r :a :x) ObjectPropertyAssertion(:s :b :y)\n\
            SubClassOf(ObjectIntersectionOf(ObjectSomeValuesFrom(:r owl:Thing) ObjectSomeValuesFrom(:s owl:Thing)) owl:Nothing)\n)";
        assert_model_abox_matches_probe_oracle("d2", d2);

        // Adversarial 1: FunctionalObjectProperty + disjoint classes on successors
        let adv1 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv1>\n\
            Declaration(Class(:C)) Declaration(Class(:D)) Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y))\n\
            FunctionalObjectProperty(:r)\n\
            ObjectPropertyAssertion(:r :a :x) ObjectPropertyAssertion(:r :b :y)\n\
            ClassAssertion(:C :x) ClassAssertion(:D :y)\n\
            DisjointClasses(:C :D)\n)";
        assert_model_abox_matches_probe_oracle("adv1-func-role", adv1);

        // Adversarial 2: InverseFunctionalObjectProperty + DifferentIndividuals on sources
        let adv2 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv2>\n\
            Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y))\n\
            InverseFunctionalObjectProperty(:r)\n\
            ObjectPropertyAssertion(:r :x :a) ObjectPropertyAssertion(:r :y :b)\n\
            DifferentIndividuals(:x :y)\n)";
        assert_model_abox_matches_probe_oracle("adv2-inv-func", adv2);

        // Adversarial 3: HasKey forcing individual merge + disjointness propagation
        let adv3 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv3>\n\
            Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:E)) Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:k))\n\
            HasKey(:C (:r) ())\n\
            ClassAssertion(:C :a) ClassAssertion(:C :b)\n\
            ObjectPropertyAssertion(:r :a :k) ObjectPropertyAssertion(:r :b :k)\n\
            ClassAssertion(:D :a) ClassAssertion(:E :c)\n\
            DisjointClasses(:D :E)\n)";
        assert_model_abox_matches_probe_oracle("adv3-haskey", adv3);

        // Adversarial 4: Nominals (ObjectOneOf) + ObjectAllValuesFrom
        let adv4 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv4>\n\
            Declaration(Class(:B)) Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y))\n\
            ObjectPropertyAssertion(:r :a :x)\n\
            ClassAssertion(:B :b)\n\
            SubClassOf(:B ObjectAllValuesFrom(:r ObjectOneOf(:y)))\n\
            DifferentIndividuals(:x :y)\n)";
        assert_model_abox_matches_probe_oracle("adv4-nominals-forall", adv4);

        // Adversarial 5: NegativeObjectPropertyAssertion + SubObjectPropertyOf
        let adv5 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv5>\n\
            Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x))\n\
            SubObjectPropertyOf(:r1 :r2)\n\
            ObjectPropertyAssertion(:r1 :a :x)\n\
            NegativeObjectPropertyAssertion(:r2 :b :x)\n)";
        assert_model_abox_matches_probe_oracle("adv5-neg-opa-subrole", adv5);

        // Adversarial 6: FunctionalDataProperty with equal vs unequal lexical literals
        let adv6 = "Prefix(:=<http://ex.org/>)\n\
            Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
            Ontology(<http://ex.org/adv6>\n\
            Declaration(DataProperty(:dp))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
            FunctionalDataProperty(:dp)\n\
            DataPropertyAssertion(:dp :a \"1\"^^xsd:integer)\n\
            DataPropertyAssertion(:dp :b \"01\"^^xsd:int)\n\
            DataPropertyAssertion(:dp :c \"2\"^^xsd:integer)\n)";
        assert_model_abox_matches_probe_oracle("adv6-func-data", adv6);

        // Adversarial 7: Qualified ObjectMaxCardinality(1, r, C)
        let adv7 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv7>\n\
            Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y))\n\
            SubClassOf(:A ObjectMaxCardinality(1 :r :C))\n\
            ClassAssertion(:A :a)\n\
            ObjectPropertyAssertion(:r :a :x) ObjectPropertyAssertion(:r :b :y)\n\
            ClassAssertion(:C :x) ClassAssertion(:C :y)\n\
            DifferentIndividuals(:x :y)\n)";
        assert_model_abox_matches_probe_oracle("adv7-qual-max1", adv7);

        // Adversarial 8: ObjectMaxCardinality(2, r, owl:Thing) pigeonhole clash on merge
        let adv8 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv8>\n\
            Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
            Declaration(NamedIndividual(:x1)) Declaration(NamedIndividual(:x2)) Declaration(NamedIndividual(:x3))\n\
            SubClassOf(owl:Thing ObjectMaxCardinality(2 :r owl:Thing))\n\
            ObjectPropertyAssertion(:r :a :x1) ObjectPropertyAssertion(:r :a :x2)\n\
            ObjectPropertyAssertion(:r :b :x3)\n\
            DifferentIndividuals(:x1 :x2 :x3)\n)";
        assert_model_abox_matches_probe_oracle("adv8-max2-pigeonhole", adv8);

        // Adversarial 9: Asymmetric / Irreflexive simple role (merging a and b creates self-loop s(a,a))
        let adv9 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv9>\n\
            Declaration(ObjectProperty(:s)) Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:c))\n\
            IrreflexiveObjectProperty(:s)\n\
            SubObjectPropertyOf(:s :r)\n\
            TransitiveObjectProperty(:r)\n\
            ObjectPropertyAssertion(:s :a :b)\n\
            ObjectPropertyAssertion(:r :b :c)\n)";
        assert_model_abox_matches_probe_oracle("adv9-irrefl-subrole", adv9);

        // Adversarial 10: ObjectPropertyChain + ObjectAllValuesFrom clash on merge
        let adv10 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv10>\n\
            Declaration(Class(:B)) Declaration(Class(:C))\n\
            Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) Declaration(ObjectProperty(:r3))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:m)) Declaration(NamedIndividual(:x))\n\
            SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :r3)\n\
            ObjectPropertyAssertion(:r1 :a :m) ObjectPropertyAssertion(:r2 :m :x)\n\
            ClassAssertion(:B :b)\n\
            SubClassOf(:B ObjectAllValuesFrom(:r3 :C))\n\
            ClassAssertion(ObjectComplementOf(:C) :x)\n)";
        assert_model_abox_matches_probe_oracle("adv10-chain-forall", adv10);

        // Adversarial 11: Disjunctive TBox where both branches are disjoint with D
        let adv11 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv11>\n\
            Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
            SubClassOf(:A ObjectUnionOf(:B :C))\n\
            DisjointClasses(:B :D)\n\
            DisjointClasses(:C :D)\n\
            ClassAssertion(:A :a) ClassAssertion(:D :b)\n)";
        assert_model_abox_matches_probe_oracle("adv11-disj-both-clash", adv11);

        // Adversarial 12: Disjunctive TBox where only one branch is disjoint with D (a and b are NOT different)
        let adv12 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv12>\n\
            Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
            SubClassOf(:A ObjectUnionOf(:B :C))\n\
            DisjointClasses(:B :D)\n\
            ClassAssertion(:A :a) ClassAssertion(:D :b)\n)";
        assert_model_abox_matches_probe_oracle("adv12-disj-one-branch-sat", adv12);

        // Adversarial 13: VALUE entailed via existential into singleton nominal class (A ⊑ ∃r.C, C ⊑ {b})
        let adv13 = "Prefix(:=<http://ex.org/>)\n\
            Ontology(<http://ex.org/adv13>\n\
            Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))\n\
            Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
            ClassAssertion(:A :a)\n\
            SubClassOf(:A ObjectSomeValuesFrom(:r :C))\n\
            SubClassOf(:C ObjectOneOf(:b))\n)";
        assert_model_abox_matches_probe_oracle("adv13-nominal-absorption-value", adv13);
    }

    /// `--values` without `--realize` (no individual probes, so the model
    /// path reads an elided or EL-canonical model) against the exact probe
    /// oracle, plus the HermiT rows each case must contain. With `pad`, 40
    /// filler individuals and 6 filler roles switch on `NamedRoleBound`.
    fn assert_values_without_realize(name: &str, axioms: &str, expect: &[[&str; 3]], pad: bool) {
        let mut toks: BTreeSet<String> = BTreeSet::new();
        let mut cur = String::new();
        let mut in_tok = false;
        for ch in axioms.chars() {
            if ch == ':' {
                in_tok = true;
                cur.clear();
            } else if in_tok && ch.is_ascii_alphanumeric() {
                cur.push(ch);
            } else if in_tok {
                in_tok = false;
                toks.insert(cur.clone());
            }
        }
        let is_ind = |t: &str| matches!(t, "a" | "b" | "d" | "e");
        let mut decls = String::new();
        for t in &toks {
            if t == "Thing" {
                continue;
            } else if is_ind(t) {
                decls.push_str(&format!("Declaration(NamedIndividual(:{t}))\n"));
            } else if t.starts_with(|c: char| c.is_ascii_uppercase()) {
                decls.push_str(&format!("Declaration(Class(:{t}))\n"));
            } else {
                decls.push_str(&format!("Declaration(ObjectProperty(:{t}))\n"));
            }
        }
        let mut extra = String::new();
        if pad {
            for i in 0..40 {
                decls.push_str(&format!("Declaration(NamedIndividual(:z{i}))\n"));
            }
            for i in 0..6 {
                decls.push_str(&format!("Declaration(ObjectProperty(:p{i}))\n"));
            }
            extra.push_str("ObjectPropertyAssertion(:p0 :z0 :z1)\n");
        }
        let ofn = format!(
            "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(<http://ex.org/{name}>\n{decls}{axioms}\n{extra})\n"
        );
        let _test_env = crate::test_env::write();
        let _env = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "auto");
        std::env::set_var("KM_THREADS", "1");
        let path = TempPath::new(&format!("-{name}.ofn"));
        std::fs::write(path.path(), &ofn).unwrap();
        let cfg = Config::from_env();
        let model_ext = classify_extended(&cfg, path.path(), None, false, false, false, true, false).unwrap();
        let probe_ext = {
            let _g = crate::routing::EnvironmentGuard::capture();
            std::env::set_var("KM_ABOX_PROBES_ONLY", "1");
            classify_extended(&cfg, path.path(), None, false, false, false, true, false).unwrap()
        };
        let short = |s: &str| s.rsplit([':', '/', '#']).next().unwrap_or(s).to_string();
        let rows: BTreeSet<[String; 3]> = model_ext
            .abox
            .values
            .clone()
            .unwrap_or_default()
            .into_iter()
            .map(|[r, a, b]| [short(&r), short(&a), short(&b)])
            .collect();
        for [r, a, b] in expect {
            assert!(
                rows.contains(&[r.to_string(), a.to_string(), b.to_string()]),
                "{name}: missing VALUE {r} {a} {b}; got {rows:?}"
            );
        }
        assert_eq!(model_ext.abox.values, probe_ext.abox.values, "VALUE mismatch on {name}");
    }

    /// Values between named individuals derived through an anonymous
    /// individual by a role chain or a transitive role (the `f9002_44` shape
    /// and its siblings). The expected rows are HermiT's.
    #[test]
    fn values_through_anonymous_excursions_without_realize() {
        let cases: &[(&str, &str, &[[&str; 3]])] = &[
            (
                "f9002_44_chain_anon",
                "SubObjectPropertyOf(ObjectInverseOf(:s3) :s1)\nSymmetricObjectProperty(:s1)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:s3) :B))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:s1 :s3) :c1)\nClassAssertion(:B :a)",
                &[["c1", "a", "a"]],
            ),
            (
                "chain3_around_abox_edge",
                "ObjectPropertyAssertion(:r :a :b)\nClassAssertion(:B :b)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:s owl:Thing))\n\
                 SubObjectPropertyOf(ObjectInverseOf(:s) :t)\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r :s :t) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "transitive_symmetric_loop",
                "TransitiveObjectProperty(:t)\nSymmetricObjectProperty(:t)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:t owl:Thing))",
                &[["t", "a", "a"]],
            ),
            (
                "transitive_with_inverse_subrole",
                "TransitiveObjectProperty(:t)\nInverseObjectProperties(:t :ti)\nSubObjectPropertyOf(:ti :t)\n\
                 ClassAssertion(:B :a)\nSubClassOf(:B ObjectSomeValuesFrom(:t :B))",
                &[["t", "a", "a"], ["ti", "a", "a"]],
            ),
            (
                "chain_with_inverse_step_self_loop",
                "SubObjectPropertyOf(ObjectPropertyChain(:r ObjectInverseOf(:r)) :c)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:r owl:Thing))",
                &[["c", "a", "a"]],
            ),
            (
                "nested_chains",
                "SubObjectPropertyOf(ObjectPropertyChain(:p :s) :c)\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:q1 :q2) :p)\n\
                 SubObjectPropertyOf(ObjectInverseOf(:q2) :s1)\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:s1 :s2) :s)\n\
                 SubObjectPropertyOf(ObjectInverseOf(:q1) :s2)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:q1 ObjectSomeValuesFrom(:q2 owl:Thing)))",
                &[["c", "a", "a"]],
            ),
            (
                "transitive_composed_with_abox",
                "TransitiveObjectProperty(:t)\nSubObjectPropertyOf(ObjectInverseOf(:u) :t)\n\
                 SubObjectPropertyOf(:u :t)\nObjectPropertyAssertion(:k :a :b)\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:k :t) :c)\nClassAssertion(:B :b)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:u owl:Thing))",
                &[["c", "a", "b"], ["t", "b", "b"]],
            ),
            (
                "same_individual_with_anonymous_loop",
                "SameIndividual(:a :b)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:r owl:Thing))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r ObjectInverseOf(:r)) :c)",
                &[["c", "a", "a"], ["c", "a", "b"], ["c", "b", "a"], ["c", "b", "b"]],
            ),
            (
                "functional_merge_feeding_chain",
                "FunctionalObjectProperty(:f)\nObjectPropertyAssertion(:f :a :b)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:f ObjectSomeValuesFrom(:s owl:Thing)))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:f :s ObjectInverseOf(:s)) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "max_cardinality_merge_feeding_chain",
                "ObjectPropertyAssertion(:f :a :b)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectMaxCardinality(1 :f))\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:f ObjectSomeValuesFrom(:s owl:Thing)))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:f :s ObjectInverseOf(:s)) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "inverse_functional_merge_feeding_chain",
                "InverseFunctionalObjectProperty(:f)\nObjectPropertyAssertion(:f :b :a)\nClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:f) ObjectSomeValuesFrom(:s owl:Thing)))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:f) :s ObjectInverseOf(:s)) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "chain_ending_at_nominal",
                "ClassAssertion(:B :a)\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s ObjectOneOf(:b))))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r :s) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "chain_through_three_anonymous_levels_to_has_value",
                "ClassAssertion(:B :a)\nSubClassOf(:B ObjectSomeValuesFrom(:r :D))\n\
                 SubClassOf(:D ObjectSomeValuesFrom(:r :E))\nSubClassOf(:E ObjectSomeValuesFrom(:r :F))\n\
                 SubClassOf(:F ObjectHasValue(:s :b))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r :r :r :s) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "domain_existential_before_abox_edge",
                "ObjectPropertyDomain(:k ObjectSomeValuesFrom(:r owl:Thing))\nObjectPropertyAssertion(:k :a :b)\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r ObjectInverseOf(:r) :k) :c)",
                &[["c", "a", "b"]],
            ),
            (
                "complex_class_assertion_excursion",
                "ClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :a)\nObjectPropertyAssertion(:k :b :a)\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:k :r ObjectInverseOf(:r)) :c)",
                &[["c", "b", "a"]],
            ),
            (
                "disjunctive_excursion",
                "ClassAssertion(:B :a)\nSubClassOf(:B ObjectUnionOf(:D :E))\n\
                 SubClassOf(:D ObjectSomeValuesFrom(:r owl:Thing))\nSubClassOf(:E ObjectSomeValuesFrom(:r owl:Thing))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r ObjectInverseOf(:r)) :c)",
                &[["c", "a", "a"]],
            ),
            (
                "inverse_pair_under_transitive_role",
                "InverseObjectProperties(:l :r)\nSubObjectPropertyOf(:l :p)\nSubObjectPropertyOf(:r :p)\n\
                 TransitiveObjectProperty(:p)\nSubClassOf(:B ObjectSomeValuesFrom(:l owl:Thing))\nClassAssertion(:B :a)\n\
                 ObjectPropertyAssertion(:k :b :b)",
                &[["p", "a", "a"]],
            ),
            (
                "fresh_individual_has_self_from_top",
                "SubClassOf(ObjectComplementOf(:E) :E)\nSubClassOf(:E ObjectHasSelf(:s))\nClassAssertion(:B :a)\n\
                 Declaration(NamedIndividual(:e))",
                &[["s", "a", "a"], ["s", "e", "e"]],
            ),
            (
                "fresh_individual_excursion_loop",
                "SubClassOf(owl:Thing ObjectSomeValuesFrom(:r owl:Thing))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r ObjectInverseOf(:r)) :c)\nClassAssertion(:B :a)\n\
                 Declaration(NamedIndividual(:e))",
                &[["c", "a", "a"], ["c", "e", "e"]],
            ),
            (
                "fresh_individual_functional_self",
                "SubObjectPropertyOf(ObjectInverseOf(:s0) :s0)\nInverseFunctionalObjectProperty(:s0)\n\
                 SubClassOf(ObjectMaxCardinality(1 :s0) :D)\nSubClassOf(:D ObjectHasSelf(:s1))\n\
                 ObjectPropertyAssertion(:k :a :b)\nDeclaration(NamedIndividual(:e))",
                &[["s1", "a", "a"], ["s1", "e", "e"]],
            ),
        ];
        let _test_env = crate::test_env::write();
        for (name, axioms, expect) in cases {
            assert_values_without_realize(name, axioms, expect, false);
            assert_values_without_realize(&format!("{name}_pad"), axioms, expect, true);
        }
    }

    /// Regressions from the DIFFERENT soundness work (2026-11-21). The model
    /// path must equal the exact probe path, with and without `--realize`:
    /// `g7001_0022` (a reused Skolem witness gave both functions of
    /// `≥ 2 s0.D` one element, and every merge with `a2` "clashed"),
    /// `g7002_0026` (domain `{a1}` forces `a0 = a1`) and `f4104_41`
    /// (`⊤ ⊑ =1 s3` with domain `{a0}` makes every individual `a0`).
    #[test]
    fn model_plan_matches_probes_on_skolem_witness_and_nominal_merge_cases() {
        let cases: &[(&str, &str)] = &[
            ("g7001_0022", G7001_0022),
            ("g7002_0026", G7002_0026),
            ("f4104_41", F4104_41),
            ("bare_individual", BARE_INDIVIDUAL),
            ("bare_but_constrained", BARE_BUT_CONSTRAINED),
            ("g8301_366", G8301_366),
            ("nc8302_0001", NC8302_0001),
        ];
        let _test_env = crate::test_env::write();
        let _env = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_ROUTE", "auto");
        std::env::set_var("KM_THREADS", "1");
        let cfg = Config::from_env();
        let short = |s: &str| s.rsplit([':', '/', '#']).next().unwrap_or(s).to_string();
        for (name, ofn) in cases {
            let path = TempPath::new(&format!("-{name}.ofn"));
            std::fs::write(path.path(), ofn).unwrap();
            for mode in [None, Some(TypeMode::All)] {
                let model_ext =
                    classify_extended(&cfg, path.path(), mode, false, false, false, true, true).unwrap();
                let probe_ext = {
                    let _g = crate::routing::EnvironmentGuard::capture();
                    std::env::set_var("KM_ABOX_PROBES_ONLY", "1");
                    classify_extended(&cfg, path.path(), mode, false, false, false, true, true).unwrap()
                };
                assert_eq!(model_ext.abox.values, probe_ext.abox.values, "VALUE on {name} {mode:?}");
                assert_eq!(model_ext.abox.different, probe_ext.abox.different, "DIFFERENT on {name} {mode:?}");
                let values = model_ext.abox.values.clone().unwrap_or_default();
                let different = model_ext.abox.different.clone().unwrap_or_default();
                match *name {
                    "g7001_0022" => assert!(different.is_empty(), "{name}: {different:?}"),
                    "g7002_0026" => assert!(values
                        .iter()
                        .any(|[r, a, b]| short(r) == "t0" && short(a) == "a1" && short(b) == "a0")),
                    "f4104_41" => assert_eq!(values.len(), 6480, "{name}"),
                    "g8301_366" => assert!(
                        different.iter().any(|[a, b]| short(a) == "a2" && short(b) == "a4"),
                        "{name}: {different:?}"
                    ),
                    "nc8302_0001" => assert!(
                        !different.iter().any(|[a, b]| short(a) == "a0" && short(b) == "a8"),
                        "{name}: {different:?}"
                    ),
                    "bare_individual" => {
                        assert!(values.iter().any(|[r, a, b]| short(r) == "p" && short(a) == "a" && short(b) == "a"));
                        assert!(values.iter().all(|[_, a, b]| short(a) != "x" && short(b) != "x"), "{values:?}");
                    }
                    _ => assert!(values.iter().any(|[r, a, b]| short(r) == "p" && short(a) == "x" && short(b) == "x")),
                }
            }
        }
    }

    /// `x` is bare (only `S(x)`, and `S` constrains nothing): no rows, no
    /// probes. `p(a, a)` comes from an excursion through `l` and `r = l⁻`.
    const BARE_INDIVIDUAL: &str = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(<http://ex.org/bare>\n\
        Declaration(Class(:B)) Declaration(Class(:S)) Declaration(ObjectProperty(:l)) Declaration(ObjectProperty(:r))\n\
        Declaration(ObjectProperty(:p)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:x))\n\
        InverseObjectProperties(:l :r) SubObjectPropertyOf(:l :p) SubObjectPropertyOf(:r :p) TransitiveObjectProperty(:p)\n\
        SubClassOf(:B ObjectSomeValuesFrom(:l owl:Thing)) ClassAssertion(:B :a) ClassAssertion(:S :x)\n)";
    /// Same, but `S ⊑ ∃l.⊤` makes `x` not bare, so `p(x, x)` must be found.
    const BARE_BUT_CONSTRAINED: &str = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(<http://ex.org/bare2>\n\
        Declaration(Class(:B)) Declaration(Class(:S)) Declaration(ObjectProperty(:l)) Declaration(ObjectProperty(:r))\n\
        Declaration(ObjectProperty(:p)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:x))\n\
        InverseObjectProperties(:l :r) SubObjectPropertyOf(:l :p) SubObjectPropertyOf(:r :p) TransitiveObjectProperty(:p)\n\
        SubClassOf(:B ObjectSomeValuesFrom(:l owl:Thing)) SubClassOf(:S ObjectSomeValuesFrom(:l owl:Thing))\n\
        ClassAssertion(:B :a) ClassAssertion(:S :x)\n)";
    /// `a2 = a4` forces `a7` into the class (`≤ 1 r1` at `a4`), and
    /// `a7 != a2` is asserted: `DIFFERENT a2 a4` is entailed (HermiT agrees).
    const G8301_366: &str = r#"Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/f>
Declaration(ObjectProperty(:r0))
Declaration(ObjectProperty(:r1))
Declaration(ObjectProperty(:r2))
Declaration(ObjectProperty(:r3))
Declaration(NamedIndividual(:a0))
Declaration(NamedIndividual(:a1))
Declaration(NamedIndividual(:a2))
Declaration(NamedIndividual(:a3))
Declaration(NamedIndividual(:a4))
Declaration(NamedIndividual(:a5))
Declaration(NamedIndividual(:a6))
Declaration(NamedIndividual(:a7))
Declaration(NamedIndividual(:a8))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:D))
Declaration(Class(:E))
Declaration(Class(:F))
SubClassOf(:A :F)
ObjectPropertyDomain(:r1 ObjectIntersectionOf(:E :A))
SubClassOf(:F ObjectAllValuesFrom(:r0 :F))
SubClassOf(ObjectUnionOf(:D :F) :E)
SubObjectPropertyOf(:r1 ObjectInverseOf(:r1))
SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r1) :A) :F)
SubClassOf(:E ObjectMaxCardinality(1 :r1))
DifferentIndividuals(:a7 :a2)
ClassAssertion(:D :a5)
DifferentIndividuals(:a2 :a8)
ObjectPropertyAssertion(:r1 :a2 :a2)
ObjectPropertyAssertion(:r2 :a4 :a4)
ClassAssertion(:A :a0)
ObjectPropertyAssertion(:r2 :a1 :a2)
ObjectPropertyAssertion(:r1 :a7 :a4)
ObjectPropertyAssertion(:r3 :a0 :a7)
ObjectPropertyAssertion(:r1 :a8 :a1)
ClassAssertion(:D :a1)
ObjectPropertyAssertion(:r2 :a4 :a7)
ClassAssertion(ObjectSomeValuesFrom(:r2 ObjectHasValue(:r0 :a1)) :a7)
ClassAssertion(:E :a4)
)
"#;
    /// `⊤ ⊑ {a8, a9}`: the exported model puts `a0` into the element of `a9`
    /// and `a8` with `a3`; `a9 != a3` is asserted, but `a0 != a8` is not
    /// entailed (HermiT: `O + SameIndividual(a0 a8)` is consistent).
    const NC8302_0001: &str = r#"Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/nc1>
Declaration(Class(:B))
Declaration(Class(:C))
Declaration(Class(:V0))
Declaration(Class(:V1))
Declaration(Class(:V2))
Declaration(Class(:V3))
Declaration(ObjectProperty(:s0))
Declaration(ObjectProperty(:s1))
Declaration(ObjectProperty(:s2))
Declaration(ObjectProperty(:s3))
Declaration(ObjectProperty(:c0))
Declaration(ObjectProperty(:c1))
Declaration(NamedIndividual(:a0))
Declaration(NamedIndividual(:a1))
Declaration(NamedIndividual(:a2))
Declaration(NamedIndividual(:a3))
Declaration(NamedIndividual(:a4))
Declaration(NamedIndividual(:a5))
Declaration(NamedIndividual(:a6))
Declaration(NamedIndividual(:a7))
Declaration(NamedIndividual(:a8))
Declaration(NamedIndividual(:a9))
EquivalentClasses(:V1 ObjectHasValue(:s1 :a9))
ClassAssertion(:C :a8)
ObjectPropertyAssertion(:s1 :a2 :a6)
ClassAssertion(ObjectHasValue(ObjectInverseOf(:s2) :a0) :a2)
ObjectPropertyAssertion(:c0 :a4 :a8)
SubClassOf(owl:Thing ObjectOneOf(:a8 :a9))
EquivalentClasses(:V0 ObjectHasValue(:s1 :a5))
DifferentIndividuals(:a9 :a3)
SubObjectPropertyOf(ObjectPropertyChain(:s1 :s1) :c0)
ObjectPropertyAssertion(:c1 :a2 :a7)
ClassAssertion(ObjectMinCardinality(1 ObjectInverseOf(:s3) ObjectMinCardinality(1 :s0)) :a0)
EquivalentClasses(:V2 ObjectHasValue(:s1 :a4))
SubClassOf(ObjectMinCardinality(3 ObjectInverseOf(:s0) ObjectAllValuesFrom(:s3 :B)) :C)
EquivalentClasses(:V3 ObjectHasValue(:s1 :a2))
)
"#;
    const G7001_0022: &str = r#"Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/g>
Declaration(ObjectProperty(:s0))
Declaration(ObjectProperty(:s1))
Declaration(ObjectProperty(:s2))
Declaration(ObjectProperty(:s3))
Declaration(ObjectProperty(:t0))
Declaration(ObjectProperty(:t1))
Declaration(ObjectProperty(:ti))
Declaration(ObjectProperty(:c0))
Declaration(ObjectProperty(:c1))
Declaration(ObjectProperty(:c2))
Declaration(NamedIndividual(:a0))
Declaration(NamedIndividual(:a1))
Declaration(NamedIndividual(:a2))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:D))
Declaration(Class(:E))
InverseObjectProperties(:t0 :ti)
ObjectPropertyDomain(:s3 :B)
SubObjectPropertyOf(ObjectInverseOf(:s3) :c0)
SubObjectPropertyOf(:s0 :c1)
SubClassOf(:A ObjectUnionOf(ObjectComplementOf(:E) ObjectMinCardinality(2 ObjectInverseOf(:s1) :E)))
SubClassOf(:E ObjectComplementOf(:B))
ObjectPropertyAssertion(:s1 :a1 :a0)
ClassAssertion(:E :a0)
ClassAssertion(ObjectMinCardinality(2 :s0 :D) :a2)
ClassAssertion(ObjectMaxCardinality(1 :s3) :a2)
)
"#;
    const G7002_0026: &str = r#"Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/g>
Declaration(ObjectProperty(:s0))
Declaration(ObjectProperty(:s1))
Declaration(ObjectProperty(:s2))
Declaration(ObjectProperty(:s3))
Declaration(ObjectProperty(:t0))
Declaration(ObjectProperty(:t1))
Declaration(ObjectProperty(:ti))
Declaration(ObjectProperty(:c0))
Declaration(ObjectProperty(:c1))
Declaration(ObjectProperty(:c2))
Declaration(NamedIndividual(:a0))
Declaration(NamedIndividual(:a1))
Declaration(NamedIndividual(:a2))
Declaration(NamedIndividual(:a3))
Declaration(NamedIndividual(:a4))
Declaration(NamedIndividual(:a5))
Declaration(NamedIndividual(:a6))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:D))
Declaration(Class(:E))
SymmetricObjectProperty(:s0)
ObjectPropertyDomain(:ti ObjectSomeValuesFrom(:t1 :D))
SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:s2) :s1) :c0)
ObjectPropertyDomain(:t1 ObjectOneOf(:a1))
SubClassOf(ObjectUnionOf(:A :A) :A)
SubClassOf(:A :E)
SubClassOf(:E :A)
EquivalentClasses(:E ObjectIntersectionOf(:E :A))
DifferentIndividuals(:a2 :a6)
ObjectPropertyAssertion(:s1 :a5 :a4)
ObjectPropertyAssertion(:t0 :a0 :a1)
ObjectPropertyAssertion(:s0 :a2 :a6)
ObjectPropertyAssertion(:s1 :a1 :a5)
ObjectPropertyAssertion(:t1 :a0 :a3)
)
"#;
    const F4104_41: &str = r#"Prefix(:=<http://ex.org/>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/f>
Declaration(ObjectProperty(:s0))
Declaration(ObjectProperty(:s1))
Declaration(ObjectProperty(:s2))
Declaration(ObjectProperty(:s3))
Declaration(ObjectProperty(:c0))
Declaration(ObjectProperty(:c1))
Declaration(ObjectProperty(:p0))
Declaration(ObjectProperty(:p1))
Declaration(ObjectProperty(:p2))
Declaration(ObjectProperty(:p3))
Declaration(ObjectProperty(:p4))
Declaration(ObjectProperty(:p5))
Declaration(ObjectProperty(:p6))
Declaration(ObjectProperty(:p7))
Declaration(ObjectProperty(:p8))
Declaration(ObjectProperty(:p9))
Declaration(NamedIndividual(:a0))
Declaration(NamedIndividual(:a1))
Declaration(NamedIndividual(:a2))
Declaration(NamedIndividual(:a3))
Declaration(NamedIndividual(:a4))
Declaration(NamedIndividual(:a5))
Declaration(NamedIndividual(:z0))
Declaration(NamedIndividual(:z1))
Declaration(NamedIndividual(:z2))
Declaration(NamedIndividual(:z3))
Declaration(NamedIndividual(:z4))
Declaration(NamedIndividual(:z5))
Declaration(NamedIndividual(:z6))
Declaration(NamedIndividual(:z7))
Declaration(NamedIndividual(:z8))
Declaration(NamedIndividual(:z9))
Declaration(NamedIndividual(:z10))
Declaration(NamedIndividual(:z11))
Declaration(NamedIndividual(:z12))
Declaration(NamedIndividual(:z13))
Declaration(NamedIndividual(:z14))
Declaration(NamedIndividual(:z15))
Declaration(NamedIndividual(:z16))
Declaration(NamedIndividual(:z17))
Declaration(NamedIndividual(:z18))
Declaration(NamedIndividual(:z19))
Declaration(NamedIndividual(:z20))
Declaration(NamedIndividual(:z21))
Declaration(NamedIndividual(:z22))
Declaration(NamedIndividual(:z23))
Declaration(NamedIndividual(:z24))
Declaration(NamedIndividual(:z25))
Declaration(NamedIndividual(:z26))
Declaration(NamedIndividual(:z27))
Declaration(NamedIndividual(:z28))
Declaration(NamedIndividual(:z29))
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:D))
ObjectPropertyAssertion(:c0 :a5 :a1)
ObjectPropertyAssertion(:c1 :a5 :a4)
ObjectPropertyDomain(:s3 ObjectOneOf(:a0))
InverseObjectProperties(:s1 :s0)
ClassAssertion(ObjectMaxCardinality(1 :s0) :a5)
SubClassOf(owl:Thing ObjectExactCardinality(1 :s3))
TransitiveObjectProperty(:c0)
SubClassOf(:B :D)
FunctionalObjectProperty(:s2)
ClassAssertion(ObjectHasValue(:s2 :a0) :a5)
ObjectPropertyAssertion(:p0 :z0 :z1)
)
"#;

    fn meta_from_ofn(ofn: &str) -> super::super::frontend_run::Meta {
        let _guard = crate::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_NO_SEPARABLE_ABOX_ELISION", "1");
        std::env::set_var("KM_NO_FAST_SEPARABLE_ABOX_PARSE", "1");
        std::env::set_var("KM_NOMINALS", "1");
        std::env::set_var("KM_CARDS", "1");
        std::env::set_var("KM_DATATYPES", "1");
        std::env::set_var("KM_ROUTE", "auto");
        let f_res = crate::frontend::ofn_to_clauses_for_classifier(ofn).unwrap();
        let mut meta = super::super::frontend_run::Meta::default();
        meta.iri_map = f_res.iri_map;
        meta.named = f_res.named;
        meta.declared = f_res.declared;
        meta.rbox = f_res.rbox;
        meta.data_roles = f_res.data_roles;
        meta
    }

    fn empty_raw_ht() -> super::super::model_export::RawModel {
        super::super::model_export::RawModel {
            route: "ht-bridge",
            contexts: Vec::new(),
            labels: Vec::new(),
            edges: Vec::new(),
            blocked: Vec::new(),
            witness_exact: false,
            witness_exact_by_class: BTreeMap::new(),
            witnesses: BTreeMap::new(),
            extra_witnesses: Vec::new(),
            closure: "closed",
            partial_reason: None,
            extra_values: Vec::new(),
            base_labels: Vec::new(),
            base_edges: Vec::new(),
            base_blocked: Vec::new(),
            abox_elided: false,
        }
    }

    fn consistent_cls() -> Classification {
        Classification {
            consistent: true,
            subsumptions: Vec::new(),
            unsatisfiable: Vec::new(),
            dropped: 0,
            approximate: None,
        }
    }

    fn empty_realization() -> Realization {
        Realization {
            classification: consistent_cls(),
            types: Vec::new(),
            same: Vec::new(),
        }
    }

    #[test]
    fn round4_excursion_spec_tautological_vs_nontaut_builtin_props_and_older3() {
        let _test_env = crate::test_env::write();
        let pfx = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n";
        let prefixes = prefix_bindings(&format!("{pfx}Ontology(<http://ex.org/o>)")).unwrap();
        let expand = |tok: &str| resolved_name(tok, &prefixes);
        let role_short = |tok: &str| resolved_name(tok, &prefixes);

        // Tautological uses MUST NOT abort the fast plan (BLOCKER-1: ore_ont_6934, RO).
        for (label, body) in [
            ("sub_top", "SubObjectPropertyOf(:r owl:topObjectProperty)"),
            ("sub_inv_top", "SubObjectPropertyOf(ObjectInverseOf(:r) owl:topObjectProperty)"),
            ("sub_chain_top", "SubObjectPropertyOf(ObjectPropertyChain(:r :s) owl:topObjectProperty)"),
            ("bot_sub_r", "SubObjectPropertyOf(owl:bottomObjectProperty :r)"),
            ("chain_bot_sub_r", "SubObjectPropertyOf(ObjectPropertyChain(:r owl:bottomObjectProperty) :s)"),
            ("refl_top", "ReflexiveObjectProperty(owl:topObjectProperty)"),
            ("sym_bot", "SymmetricObjectProperty(owl:bottomObjectProperty)"),
            ("assert_top", "ObjectPropertyAssertion(owl:topObjectProperty :a :b)"),
            ("neg_assert_bot", "NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :b)"),
            ("dom_bot", "ObjectPropertyDomain(owl:bottomObjectProperty :A)"),
            ("dom_top_thing", "ObjectPropertyDomain(owl:topObjectProperty owl:Thing)"),
            ("decl_top", "Declaration(ObjectProperty(owl:topObjectProperty))"),
            ("annot_substr", "AnnotationAssertion(rdfs:comment :a \"topObjectProperty\")"),
        ] {
            let ofn = format!("{pfx}Ontology(<http://ex.org/o>\nDeclaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s)) Declaration(Class(:A)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n{body}\n)");
            let spec = ExcursionSpec::collect(&ofn, &[], &role_short, &expand);
            assert!(spec.is_some(), "tautological case {label} must keep ExcursionSpec");
        }

        // Non-tautological uses and anonymous ABox links MUST decline even without composite/merging roles (A49_M11).
        for (label, extra_pfx, body) in [
            ("top_sub_r", "", "SubObjectPropertyOf(owl:topObjectProperty :r)"),
            ("r_sub_bot", "", "SubObjectPropertyOf(:r owl:bottomObjectProperty)"),
            ("exists_top", "", "SubClassOf(:A ObjectSomeValuesFrom(owl:topObjectProperty :A))"),
            ("func_top", "", "FunctionalObjectProperty(owl:topObjectProperty)"),
            ("irrefl_top", "", "IrreflexiveObjectProperty(owl:topObjectProperty)"),
            ("refl_bot", "", "ReflexiveObjectProperty(owl:bottomObjectProperty)"),
            ("dom_top_cls", "", "ObjectPropertyDomain(owl:topObjectProperty :A)"),
            ("custom_pfx_top", "Prefix(u:=<http://www.w3.org/2002/07/owl#>)\n", "SubObjectPropertyOf(u:topObjectProperty :r)"),
            ("anon_link", "", "ObjectPropertyAssertion(:r _:b0 :a)"),
        ] {
            let full_pfx = format!("{pfx}{extra_pfx}");
            let ofn = format!("{full_pfx}Ontology(<http://ex.org/o>\nDeclaration(ObjectProperty(:r)) Declaration(Class(:A)) Declaration(NamedIndividual(:a))\n{body}\n)");
            let pf = prefix_bindings(&ofn).unwrap();
            let exp = |tok: &str| resolved_name(tok, &pf);
            let rs = |tok: &str| resolved_name(tok, &pf);
            let spec = ExcursionSpec::collect(&ofn, &[], &rs, &exp);
            assert!(spec.is_none(), "non-tautological/anon case {label} must decline ExcursionSpec");
        }

        // OLDER-3: without composite or merging roles, ExcursionSpec MUST still preserve
        // `nominal_roles`, `self_roles`, and `merge_into_named` for bare declared individuals.
        let has_val = format!(
            "{pfx}Ontology(<http://ex.org/o>\n\
             Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:bare))\n\
             SubClassOf(ObjectUnionOf(:A ObjectComplementOf(:A)) ObjectHasValue(:r :a))\n\
             ClassAssertion(:A :a)\n)"
        );
        let spec_hv = ExcursionSpec::collect(&has_val, &[], &role_short, &expand).unwrap();
        assert!(spec_hv.input.nominal_roles.contains("http://ex.org/r"), "{spec_hv:?}");

        let has_self = format!(
            "{pfx}Ontology(<http://ex.org/o>\n\
             Declaration(Class(:A)) Declaration(ObjectProperty(:r)) Declaration(NamedIndividual(:bare))\n\
             SubClassOf(ObjectUnionOf(:A ObjectComplementOf(:A)) ObjectHasSelf(:r))\n)"
        );
        let spec_hs = ExcursionSpec::collect(&has_self, &[], &role_short, &expand).unwrap();
        assert!(spec_hs.input.self_roles.contains("http://ex.org/r"), "{spec_hs:?}");
    }

    #[test]
    fn round4_synthetic_model_guards_kill_m01_m05_m06_m09() {
        let _test_env = crate::test_env::write();
        let pfx = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

        // A49_M01: duplicate nominal across distinct model elements must fail closed (`None`).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m01>\n\
                 Declaration(Class(:A)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 ClassAssertion(:A :a) ClassAssertion(:A :b)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".to_string()],
                vec!["__nom__http://ex.org/a".to_string(), "__nom__http://ex.org/b".to_string()],
            ];
            let plan = from_exported_model(
                &ofn,
                &[],
                &[":a".into(), ":b".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            );
            assert!(plan.is_none(), "M01: duplicate nominal across two elements must return None");
        }

        // A49_M05: `SameIndividual(:a :b)` mapped to distinct model elements must fail closed (`None`).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m05>\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 SameIndividual(:a :b)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".to_string()],
                vec!["__nom__http://ex.org/b".to_string()],
            ];
            let plan = from_exported_model(
                &ofn,
                &[],
                &[":a".into(), ":b".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            );
            assert!(plan.is_none(), "M05: unmerged SameIndividual pair must return None");
        }

        // A49_M06: mentioned stand-in individual missing from model must fail closed on `--different` alone,
        // while a punned Class+NamedIndividual occurring ONLY in class position keeps the plan (MINOR-2).
        {
            let ofn_mentioned = format!(
                "{pfx}Ontology(<http://ex.org/m06>\n\
                 Declaration(Class(:A)) Declaration(Class(:B)) DisjointClasses(:A :B)\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 ClassAssertion(:A :a) ClassAssertion(:B :b)\n)"
            );
            let meta = meta_from_ofn(&ofn_mentioned);
            let mut raw = empty_raw_ht();
            raw.labels = vec![vec!["__nom__http://ex.org/a".to_string()]];
            let plan = from_exported_model(
                &ofn_mentioned,
                &[],
                &[":a".into(), ":b".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            );
            assert!(plan.is_none(), "M06: mentioned stand-in must return None for --different");

            let ofn_punned = format!(
                "{pfx}Ontology(<http://ex.org/m06_pun>\n\
                 Declaration(Class(:A)) Declaration(Class(:Radar))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:Radar))\n\
                 SubClassOf(:Radar :A)\n\
                 ClassAssertion(:A :a)\n)"
            );
            let meta_p = meta_from_ofn(&ofn_punned);
            let mut raw_p = empty_raw_ht();
            raw_p.labels = vec![vec!["__nom__http://ex.org/a".to_string()]];
            let plan_p = from_exported_model(
                &ofn_punned,
                &[],
                &[":a".into(), ":Radar".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw_p,
                &meta_p,
            );
            assert!(
                plan_p.is_some(),
                "MINOR-2: bare punned NamedIndividual occurring only as Class must keep model_plan"
            );
        }

        // Out-of-bounds `active_blocked` entry (`b >= model_len`) must fail closed
        // (`return None`), and an in-bounds blocked anonymous node merged via a
        // functional role must route `(a, b)` to `residual_different_pairs`.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m09>\n\
                 Declaration(Class(:A)) Declaration(Class(:C)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 SubClassOf(:A ObjectSomeValuesFrom(:r :C))\n\
                 ClassAssertion(:A :a)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".to_string(), "http://ex.org/A".to_string()],
                vec!["__nom__http://ex.org/b".to_string()],
            ];
            raw.blocked = vec![(2, 2)];
            let plan = from_exported_model(
                &ofn,
                &[":r".into()],
                &[":a".into(), ":b".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            );
            assert!(
                plan.is_none(),
                "OOB active_blocked entry >= model_len must fail closed (return None): {plan:?}"
            );

            // In-bounds blocked anonymous node `2` (`model_len = 3`) linked to `a`
            // via a functional role `:r` with `b` also linked to `a` forces `b` to
            // merge with blocked node `2` under `test_graph_merge`, so `(a, b)`
            // must go to residual probes.
            let ofn_in = format!(
                "{pfx}Ontology(<http://ex.org/m09_in>\n\
                 Declaration(Class(:C)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
                 Declaration(NamedIndividual(:c))\n\
                 FunctionalObjectProperty(:r)\n\
                 ObjectPropertyAssertion(:r :a :b)\n)"
            );
            let meta_in = meta_from_ofn(&ofn_in);
            let r_s = meta_in
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/r").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/r".into());
            let mut raw_in = empty_raw_ht();
            raw_in.labels = vec![
                vec!["__nom__http://ex.org/a".to_string()],
                vec!["__nom__http://ex.org/b".to_string()],
                vec!["__nom__http://ex.org/c".to_string()],
                vec!["http://ex.org/C".to_string()],
            ];
            raw_in.edges = vec![(0, r_s.clone(), 1), (2, r_s, 3)];
            raw_in.blocked = vec![(3, 3)];
            let plan_in = from_exported_model(
                &ofn_in,
                &[":r".into()],
                &[":a".into(), ":b".into(), ":c".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw_in,
                &meta_in,
            )
            .expect("in-bounds blocked plan should be built");
            assert!(
                plan_in.residual_different_pairs.contains(&(0, 2)),
                "Merging a (0) and c (2) forces functional merge with blocked node 3 -> residual: {plan_in:?}"
            );
        }

        // BLOCKER-1 / ore_ont_6934: when `use_base == true` (`raw.base_labels` non-empty
        // on `ht-bridge`), `raw.contexts` is indexed by `raw.labels` and MUST NOT be
        // chained onto `raw.base_labels[u]` (which otherwise creates spurious duplicate
        // `__nom__` conflicts and aborts `from_exported_model`).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/use_base_ctx>\n\
                 Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 ObjectPropertyAssertion(:r :a :b)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let r_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/r").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/r".into());
            let mut raw = empty_raw_ht();
            raw.base_labels = vec![
                vec!["__nom__http://ex.org/a".to_string()],
                vec!["__nom__http://ex.org/b".to_string()],
            ];
            raw.base_edges = vec![(0, r_short.clone(), 1)];
            // Shifted `raw.labels` / `raw.contexts` (like after adjoining witness roots):
            raw.labels = vec![
                vec!["__nom__http://ex.org/b".to_string()],
                vec!["__nom__http://ex.org/a".to_string()],
                vec![],
            ];
            raw.contexts = vec![
                "__nom__http://ex.org/b".to_string(),
                "__nom__http://ex.org/a".to_string(),
                String::new(),
            ];
            raw.edges = vec![(1, r_short, 0)];
            let plan = from_exported_model(
                &ofn,
                &[":r".into()],
                &[":a".into(), ":b".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("use_base must ignore raw.contexts indexed by raw.labels");
            assert!(
                plan.proved_values.contains(&[
                    "http://ex.org/r".into(),
                    "http://ex.org/a".into(),
                    "http://ex.org/b".into(),
                ]),
                "{plan:?}"
            );
            assert!(plan.residual_value_targets.is_empty(), "{plan:?}");
        }

        // FNS-H / OCCO / OLDER-3: `empty_bare_element_is_model_safe` skips `fresh_inds`
        // when a bare element satisfies every TBox axiom (e.g. `EquivalentClasses(C {a})`),
        // but keeps `fresh_inds` when a tautology forces a role edge (`A ⊔ ¬A ⊑ ∃r.{a}`).
        {
            let ofn_safe = format!(
                "{pfx}Ontology(<http://ex.org/bare_safe>\n\
                 Declaration(Class(:C)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:bare))\n\
                 EquivalentClasses(:C ObjectOneOf(:a))\n\
                 ClassAssertion(:C :a)\n)"
            );
            let meta_s = meta_from_ofn(&ofn_safe);
            let mut raw_s = empty_raw_ht();
            raw_s.labels = vec![vec![
                "__nom__http://ex.org/a".to_string(),
                "http://ex.org/C".to_string(),
            ]];
            let plan_s = from_exported_model(
                &ofn_safe,
                &[":r".into()],
                &[":a".into(), ":bare".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw_s,
                &meta_s,
            )
            .expect("safe bare plan");
            assert!(
                plan_s.residual_value_targets.is_empty(),
                "empty bare element satisfies C ≡ {{a}}, so bare individual needs no value probe: {plan_s:?}"
            );

            let ofn_taut = format!(
                "{pfx}Ontology(<http://ex.org/bare_taut>\n\
                 Declaration(Class(:A)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:bare))\n\
                 SubClassOf(ObjectUnionOf(:A ObjectComplementOf(:A)) ObjectHasValue(:r :a))\n\
                 ClassAssertion(:A :a)\n)"
            );
            let meta_t = meta_from_ofn(&ofn_taut);
            let mut raw_t = empty_raw_ht();
            raw_t.labels = vec![vec![
                "__nom__http://ex.org/a".to_string(),
                "http://ex.org/A".to_string(),
            ]];
            let plan_t = from_exported_model(
                &ofn_taut,
                &[":r".into()],
                &[":a".into(), ":bare".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw_t,
                &meta_t,
            )
            .expect("taut bare plan");
            assert!(
                !plan_t.residual_value_targets.is_empty(),
                "OLDER-3: A ⊔ ¬A ⊑ ∃r.{{a}} must keep bare individual in residual_value_targets: {plan_t:?}"
            );
        }
    }

    #[test]
    fn round4_direct_model_plan_kills_m02_m03_m04_m07_m08_m10() {
        let _test_env = crate::test_env::write();
        let pfx = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

        // A49_M02: `DisjointObjectProperties(:r ObjectInverseOf(:r))` must populate `asym_roles`.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m02>\n\
                 Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 DisjointObjectProperties(:r ObjectInverseOf(:r))\n\
                 ObjectPropertyAssertion(:r :a :b)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let r_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/r").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/r".into());
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into()],
                vec!["__nom__http://ex.org/b".into()],
            ];
            raw.edges = vec![(0, r_short, 1)];
            let plan = from_exported_model(
                &ofn,
                &[":r".into()],
                &[":a".into(), ":b".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("m02 plan");
            assert!(
                plan.proved_different
                    .contains(&["http://ex.org/a".into(), "http://ex.org/b".into()]),
                "M02: Disjoint(r, inv r) must prove DIFFERENT(a, b): {plan:?}"
            );
            assert!(plan.residual_different_pairs.is_empty(), "{plan:?}");
        }

        // A49_M03: `SubClassOf(owl:Thing ObjectMaxCardinality(1 ObjectInverseOf(:r)))` must populate
        // `inv_func_obj_roles` so `(D5)` propagates `DIFFERENT` across a >32-hop chain.
        {
            let hops = 35usize;
            let mut body = String::from(
                "Declaration(ObjectProperty(:r))\n\
                 SubClassOf(owl:Thing ObjectMaxCardinality(1 ObjectInverseOf(:r)))\n\
                 DifferentIndividuals(:a0 :b0)\n",
            );
            let mut inds = Vec::new();
            let mut labels = Vec::new();
            for i in 0..=hops {
                body.push_str(&format!(
                    "Declaration(NamedIndividual(:a{i})) Declaration(NamedIndividual(:b{i}))\n"
                ));
                inds.push(format!(":a{i}"));
                inds.push(format!(":b{i}"));
                labels.push(vec![format!("__nom__http://ex.org/a{i}")]);
                labels.push(vec![format!("__nom__http://ex.org/b{i}")]);
            }
            for i in 0..hops {
                body.push_str(&format!(
                    "ObjectPropertyAssertion(:r :a{i} :a{})\nObjectPropertyAssertion(:r :b{i} :b{})\n",
                    i + 1,
                    i + 1
                ));
            }
            let ofn = format!("{pfx}Ontology(<http://ex.org/m03>\n{body})");
            let meta = meta_from_ofn(&ofn);
            let r_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/r").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/r".into());
            let mut raw = empty_raw_ht();
            raw.labels = labels;
            for i in 0..hops {
                raw.edges.push((2 * i, r_short.clone(), 2 * (i + 1)));
                raw.edges.push((2 * i + 1, r_short.clone(), 2 * (i + 1) + 1));
            }
            let plan = from_exported_model(
                &ofn,
                &[":r".into()],
                &inds,
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("m03 plan");
            assert!(
                plan.proved_different.contains(&[
                    format!("http://ex.org/a{hops}"),
                    format!("http://ex.org/b{hops}"),
                ]),
                "M03: max-1 on ObjectInverseOf(:r) must propagate DIFFERENT over 35 hops via (D5)"
            );
            assert!(
                !plan.residual_different_pairs.contains(&(2 * hops, 2 * hops + 1)),
                "M03: (a{hops}, b{hops}) should be proved directly by (D5), not left residual"
            );
        }

        // Inverse domain/range soundness check via `role_rules` + `saturate_horn_in_place`:
        // `ObjectPropertyDomain(ObjectInverseOf(:r) :C)` applies `:C` to `:b` (NOT `:a`).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m04>\n\
                 Declaration(Class(:C)) Declaration(Class(:X)) Declaration(Class(:Y))\n\
                 Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:s))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:d))\n\
                 DisjointClasses(:X :Y)\n\
                 ObjectPropertyDomain(ObjectInverseOf(:r) :C)\n\
                 SubClassOf(:C ObjectHasValue(:s :d))\n\
                 ObjectPropertyAssertion(:r :a :b)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let short_of = |iri: &str| {
                meta.iri_map
                    .iter()
                    .find_map(|(k, v)| (v == iri).then(|| k.clone()))
                    .unwrap_or_else(|| iri.into())
            };
            let r_short = short_of("http://ex.org/r");
            let s_short = short_of("http://ex.org/s");
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into()],
                vec!["__nom__http://ex.org/b".into()],
                vec!["__nom__http://ex.org/d".into()],
            ];
            raw.edges = vec![(0, r_short, 1), (1, s_short, 2)];
            let plan = from_exported_model(
                &ofn,
                &[":r".into(), ":s".into()],
                &[":a".into(), ":b".into(), ":d".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("m04 plan");
            assert!(
                plan.proved_values.contains(&[
                    "http://ex.org/s".into(),
                    "http://ex.org/b".into(),
                    "http://ex.org/d".into(),
                ]),
                "M04: domain(inv r) = C with C ⊑ ∃s.{{d}} must prove s(b, d) directly: {plan:?}"
            );
            assert!(
                !plan.proved_values.contains(&[
                    "http://ex.org/s".into(),
                    "http://ex.org/a".into(),
                    "http://ex.org/d".into(),
                ]),
                "M04: domain(inv r) = C must NOT apply C to source a: {plan:?}"
            );
            assert!(plan.residual_value_targets.is_empty(), "{plan:?}");
        }

        // A49_M07: pure `TransitiveObjectProperty(:t)` (rbox row len == 2, no chains).
        // Merging `(b, b2)` triggers `a -t-> (b=b2) -t-> c`, deriving `t(a, c)` which
        // witnesses `E ⊑ ∃t.C` on `a` (where `a` gains `E` via `∃t.B ⊑ E`) so
        // `test_graph_merge(b, b2, false)` proves `NotDifferent` instead of leaving
        // `(b, b2)` residual.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m07>\n\
                 Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:E))\n\
                 Declaration(ObjectProperty(:t))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
                 Declaration(NamedIndividual(:b2)) Declaration(NamedIndividual(:c))\n\
                 TransitiveObjectProperty(:t)\n\
                 SubClassOf(ObjectSomeValuesFrom(:t :B) :E)\n\
                 SubClassOf(:E ObjectSomeValuesFrom(:t :C))\n\
                 ObjectPropertyAssertion(:t :a :b)\n\
                 ObjectPropertyAssertion(:t :b2 :c)\n\
                 ClassAssertion(:B :b2)\n\
                 ClassAssertion(:C :c)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let t_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/t").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/t".into());
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into()],
                vec!["__nom__http://ex.org/b".into()],
                vec!["__nom__http://ex.org/b2".into(), "http://ex.org/B".into()],
                vec!["__nom__http://ex.org/c".into(), "http://ex.org/C".into()],
            ];
            raw.edges = vec![(0, t_short.clone(), 1), (2, t_short, 3)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into()],
                &[":a".into(), ":b".into(), ":b2".into(), ":c".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("m07 plan");
            assert!(
                !plan.residual_different_pairs.contains(&(1, 2)),
                "M07: pure TransitiveObjectProperty must derive t(a, c) on b=b2 to witness E ⊑ ∃t.C: {plan:?}"
            );
            assert!(
                !plan
                    .proved_different
                    .contains(&["http://ex.org/b".into(), "http://ex.org/b2".into()]),
                "{plan:?}"
            );
        }

        // A49_M08: 4-step chain re-closure deriving `(x, q, y)` where neither `x` nor
        // `y` is a 1-hop neighbour of `b` or `b2`. Marking `x` blocked (`raw.blocked`)
        // forces `test_graph_merge(b, b2, false)` to return `Undecided` (leaving
        // `(b, b2)` in `residual_different_pairs`) ONLY when RBox re-closure inserts
        // the derived edge's endpoint `e.0` (`x`) into `all_dirty_elems`.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/m08>\n\
                 Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) \
                 Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:r4)) \
                 Declaration(ObjectProperty(:q))\n\
                 Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:a)) \
                 Declaration(NamedIndividual(:b)) Declaration(NamedIndividual(:b2)) \
                 Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:y))\n\
                 SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3 :r4) :q)\n\
                 ObjectPropertyAssertion(:r1 :x :a)\n\
                 ObjectPropertyAssertion(:r2 :a :b)\n\
                 ObjectPropertyAssertion(:r3 :b2 :c)\n\
                 ObjectPropertyAssertion(:r4 :c :y)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let short_of = |iri: &str| {
                meta.iri_map
                    .iter()
                    .find_map(|(k, v)| (v == iri).then(|| k.clone()))
                    .unwrap_or_else(|| iri.into())
            };
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/x".into()],
                vec!["__nom__http://ex.org/a".into()],
                vec!["__nom__http://ex.org/b".into()],
                vec!["__nom__http://ex.org/b2".into()],
                vec!["__nom__http://ex.org/c".into()],
                vec!["__nom__http://ex.org/y".into()],
            ];
            raw.edges = vec![
                (0, short_of("http://ex.org/r1"), 1),
                (1, short_of("http://ex.org/r2"), 2),
                (3, short_of("http://ex.org/r3"), 4),
                (4, short_of("http://ex.org/r4"), 5),
            ];
            raw.blocked = vec![(0, 0)];
            let plan = from_exported_model(
                &ofn,
                &[":r1".into(), ":r2".into(), ":r3".into(), ":r4".into(), ":q".into()],
                &[
                    ":x".into(),
                    ":a".into(),
                    ":b".into(),
                    ":b2".into(),
                    ":c".into(),
                    ":y".into(),
                ],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("m08 plan");
            assert!(
                plan.residual_different_pairs.contains(&(2, 3)),
                "M08: 4-step chain re-closure must dirty blocked endpoint x (0) so (b, b2) goes to residual probes: {plan:?}"
            );
        }
    }

    #[test]
    fn v8_delta_trans_and_blocked_oneof_values_fast_path() {
        let _test_env = crate::test_env::write();
        let pfx = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

        // Part 1: `use_delta_trans` chains a newly derived `has_value_rules` transitive
        // edge `(b=b2, t, d)` with base edge `(a, t, b)` to derive `(a, t, d)`, and closes
        // it under `InverseObjectProperties(:t :tinv)` so `d` derives `∃tinv.A ⊑ E ⊥ F`,
        // proving `DIFFERENT(:b, :b2)` directly.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/v8_dt>\n\
                 Declaration(Class(:A)) Declaration(Class(:B1)) Declaration(Class(:B2)) \
                 Declaration(Class(:E)) Declaration(Class(:F))\n\
                 Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:tinv))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
                 Declaration(NamedIndividual(:b2)) Declaration(NamedIndividual(:d))\n\
                 TransitiveObjectProperty(:t)\n\
                 InverseObjectProperties(:t :tinv)\n\
                 SubClassOf(ObjectIntersectionOf(:B1 :B2) ObjectHasValue(:t :d))\n\
                 SubClassOf(ObjectSomeValuesFrom(:tinv :A) :E)\n\
                 DisjointClasses(:E :F)\n\
                 ClassAssertion(:A :a)\n\
                 ClassAssertion(:B1 :b)\n\
                 ClassAssertion(:B2 :b2)\n\
                 ClassAssertion(:F :d)\n\
                 ObjectPropertyAssertion(:t :a :b)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let t_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/t").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/t".into());
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into(), "http://ex.org/A".into()],
                vec!["__nom__http://ex.org/b".into(), "http://ex.org/B1".into()],
                vec!["__nom__http://ex.org/b2".into(), "http://ex.org/B2".into()],
                vec!["__nom__http://ex.org/d".into(), "http://ex.org/F".into()],
            ];
            raw.edges = vec![(0, t_short, 1)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into(), ":tinv".into()],
                &[":a".into(), ":b".into(), ":b2".into(), ":d".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("v8_dt plan");
            assert!(
                plan.proved_different
                    .contains(&["http://ex.org/b".into(), "http://ex.org/b2".into()]),
                "v8 delta_trans + inverse must prove DIFFERENT(b, b2): {plan:?}"
            );
            assert!(
                !plan.residual_different_pairs.contains(&(1, 2)),
                "v8 delta_trans should prove (b, b2) directly without leaving residual: {plan:?}"
            );
        }

        // Part 2 (R4_M08): On a genuine exported model (`!reconstructed`) with `ObjectOneOf`,
        // `TransitiveObjectProperty`, and a blocked anonymous node whose blocker reaches a named
        // individual, `blocked_nom_comp_hazard` must prevent the `--values` fast path from
        // skipping `saturate_horn_in_place` and dropping `t(a, b)`.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/v8_blk_oneof>\n\
                 Declaration(Class(:A)) Declaration(Class(:B))\n\
                 Declaration(ObjectProperty(:t))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 TransitiveObjectProperty(:t)\n\
                 SubClassOf(:A ObjectSomeValuesFrom(:t :B))\n\
                 SubClassOf(:B ObjectSomeValuesFrom(:t ObjectOneOf(:b)))\n\
                 ClassAssertion(:A :a)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let t_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/t").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/t".into());
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into(), "http://ex.org/A".into()],
                vec!["__nom__http://ex.org/b".into()],
                vec!["http://ex.org/B".into()],
                vec!["http://ex.org/B".into()],
            ];
            raw.edges = vec![(0, t_short.clone(), 3), (2, t_short, 1)];
            raw.blocked = vec![(3, 2)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into()],
                &[":a".into(), ":b".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("v8_blk_oneof plan");
            assert!(
                plan.proved_values.contains(&[
                    "http://ex.org/t".into(),
                    "http://ex.org/a".into(),
                    "http://ex.org/b".into(),
                ]),
                "R4_M08: blocked_nom_comp_hazard must preserve t(a, b) via saturate_horn_in_place: {plan:?}"
            );
        }

        // Part 3: `has_unproved_edge_merge` rejects the `--values` fast path when a named
        // edge touches an unproved-merged element (preventing unsound `r(c, d)`), while
        // allowing the fast path when no named edge touches the unproved-merged element (FNS-H).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/v9_unproved_edge_merge>\n\
                 Declaration(Class(:E))\n\
                 Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
                 Declaration(NamedIndividual(:c)) Declaration(NamedIndividual(:d))\n\
                 EquivalentClasses(:E ObjectOneOf(:a :b))\n\
                 EquivalentClasses(:E ObjectOneOf(:a :b :c))\n\
                 ObjectPropertyAssertion(:r :a :d)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let r_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/r").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/r".into());
            let mut raw = empty_raw_ht();
            // Exported model merges `:a` and `:c` on element 0 (unproved disjunctive merge).
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into(), "__nom__http://ex.org/c".into()],
                vec!["__nom__http://ex.org/b".into()],
                vec!["__nom__http://ex.org/d".into()],
            ];
            raw.edges = vec![(0, r_short, 2)];
            let plan = from_exported_model(
                &ofn,
                &[":r".into()],
                &[":a".into(), ":b".into(), ":c".into(), ":d".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("v9_unproved_edge_merge plan");
            assert!(
                plan.proved_values.contains(&[
                    "http://ex.org/r".into(),
                    "http://ex.org/a".into(),
                    "http://ex.org/d".into(),
                ]),
                "r(a, d) must be proved: {plan:?}"
            );
            assert!(
                !plan.proved_values.contains(&[
                    "http://ex.org/r".into(),
                    "http://ex.org/c".into(),
                    "http://ex.org/d".into(),
                ]),
                "r(c, d) must NOT be proved from unproved disjunctive merge a=c: {plan:?}"
            );
        }
    }

    #[test]
    fn round5_blockers_and_a53_mutant_kills() {
        let _test_env = crate::test_env::write();
        let pfx = "Prefix(:=<http://ex.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

        // A53_M01: ObjectPropertyAssertion(owl:bottomObjectProperty, a, b) is NON-tautological,
        // whereas ObjectPropertyAssertion(owl:topObjectProperty, a, b) IS tautological.
        {
            let bot_ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_m01_bot>\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 ObjectPropertyAssertion(owl:bottomObjectProperty :a :b)\n)"
            );
            let top_ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_m01_top>\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 ObjectPropertyAssertion(owl:topObjectProperty :a :b)\n)"
            );
            let prefixes = prefix_bindings(&bot_ofn).unwrap();
            let expand = |t: &str| resolved_name(t, &prefixes);
            assert!(
                ExcursionSpec::collect(&bot_ofn, &[], &|r| r.to_string(), &expand).is_none(),
                "A53_M01: ObjectPropertyAssertion(bottomObjectProperty) must be non-tautological"
            );
            assert!(
                ExcursionSpec::collect(&top_ofn, &[], &|r| r.to_string(), &expand).is_some(),
                "ObjectPropertyAssertion(topObjectProperty) must remain tautological"
            );
        }

        // A53_M02 (MINOR-01): `use_delta_trans` second direction (`in_d & bit != 0 && out_k & bit != 0`).
        // Mirror of `A49_M07`: `keep = 1 (:b)` has outgoing `(1, t, 3)` (`out_k`) and `B`;
        // `drop_el = 2 (:b2)` has incoming `(0, t, 2)` (`in_d`). Merging `(1, 2)` gives `a`
        // class `E` (`∃t.B ⊑ E`), which requires a physical `(0, t, 3)` edge in `active_edges`
        // to witness `E ⊑ ∃t.C` and prove `NotDifferent` instead of leaving `(1, 2)` residual.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_m02>\n\
                 Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:E))\n\
                 Declaration(ObjectProperty(:t))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
                 Declaration(NamedIndividual(:b2)) Declaration(NamedIndividual(:c))\n\
                 TransitiveObjectProperty(:t)\n\
                 SubClassOf(ObjectSomeValuesFrom(:t :B) :E)\n\
                 SubClassOf(:E ObjectSomeValuesFrom(:t :C))\n\
                 ObjectPropertyAssertion(:t :b :c)\n\
                 ObjectPropertyAssertion(:t :a :b2)\n\
                 ClassAssertion(:B :b)\n\
                 ClassAssertion(:C :c)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let t_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/t").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/t".into());
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/a".into()],
                vec!["__nom__http://ex.org/b".into(), "http://ex.org/B".into()],
                vec!["__nom__http://ex.org/b2".into()],
                vec!["__nom__http://ex.org/c".into(), "http://ex.org/C".into()],
            ];
            raw.edges = vec![(1, t_short.clone(), 3), (0, t_short, 2)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into()],
                &[":a".into(), ":b".into(), ":b2".into(), ":c".into()],
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("r5_m02 plan");
            assert!(
                !plan.residual_different_pairs.contains(&(1, 2)),
                "A53_M02: drop->keep transitive direction must derive t(a, c) to witness E ⊑ ∃t.C: {plan:?}"
            );
        }

        // A53_M03 (MINOR-02): `use_delta_trans` unary closure (`one_step_rbox_rows`) lifting
        // newly derived transitive edge `(b2_{k+1}, t, c_k)` to super-role `(b2_{k+1}, sup, c_k)`
        // in the same saturation step. Without the immediate unary closure in `use_delta_trans`,
        // `RoleHeadAction::AddRole` delays `sup` by 1 iteration per level, turning a 12-level
        // cascade from 25 iterations (<= 32, `NotDifferent`) into 36 iterations (> 32, `Undecided`).
        {
            const LEVELS: usize = 12;
            let mut body = String::new();
            body.push_str("Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:sup))\n");
            body.push_str("TransitiveObjectProperty(:t)\nSubObjectPropertyOf(:t :sup)\n");
            for k in 0..=LEVELS {
                body.push_str(&format!(
                    "Declaration(NamedIndividual(:b{k})) Declaration(NamedIndividual(:b2_{k}))\n"
                ));
            }
            for k in 0..LEVELS {
                body.push_str(&format!(
                    "Declaration(Class(:A{k})) Declaration(Class(:C{k})) Declaration(NamedIndividual(:c{k}))\n\
                     SubClassOf(ObjectIntersectionOf(:A{k} ObjectSomeValuesFrom(:sup :C{k})) ObjectOneOf(:b{next}))\n\
                     ObjectPropertyAssertion(:t :b2_{next} :b{k})\n\
                     ObjectPropertyAssertion(:t :b2_{k} :c{k})\n\
                     ClassAssertion(:A{k} :b2_{next})\n\
                     ClassAssertion(:C{k} :c{k})\n",
                    next = k + 1
                ));
            }
            let ofn = format!("{pfx}Ontology(<http://ex.org/r5_m03>\n{body})");
            let meta = meta_from_ofn(&ofn);
            let t_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/t").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/t".into());
            let sup_short = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/sup").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/sup".into());
            let mut raw = empty_raw_ht();
            let mut inds: Vec<String> = Vec::with_capacity(3 * LEVELS + 2);
            for k in 0..=LEVELS {
                inds.push(format!(":b{k}"));
                raw.labels.push(vec![format!("__nom__http://ex.org/b{k}")]);
            }
            for k in 0..=LEVELS {
                inds.push(format!(":b2_{k}"));
                let mut lbl = vec![format!("__nom__http://ex.org/b2_{k}")];
                if k >= 1 {
                    lbl.push(format!("http://ex.org/A{}", k - 1));
                }
                raw.labels.push(lbl);
            }
            for k in 0..LEVELS {
                inds.push(format!(":c{k}"));
                raw.labels.push(vec![
                    format!("__nom__http://ex.org/c{k}"),
                    format!("http://ex.org/C{k}"),
                ]);
            }
            let b2_off = LEVELS + 1;
            let c_off = 2 * (LEVELS + 1);
            for k in 0..LEVELS {
                raw.edges.push((b2_off + k + 1, t_short.clone(), k));
                raw.edges.push((b2_off + k + 1, sup_short.clone(), k));
                raw.edges.push((b2_off + k, t_short.clone(), c_off + k));
                raw.edges.push((b2_off + k, sup_short.clone(), c_off + k));
            }
            let plan = from_exported_model(
                &ofn,
                &[":t".into(), ":sup".into()],
                &inds,
                false,
                true,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("r5_m03 plan");
            assert!(
                !plan.residual_different_pairs.contains(&(0, b2_off)),
                "A53_M03: use_delta_trans unary closure must saturate 12-level cascade within 32 steps: {plan:?}"
            );
        }

        // A53_M04 (MINOR-03): `add_card_qual_filler_roles` populates `qual_filler_roles`
        // for `!card.min` qualified at-most cardinalities while ignoring `min: true` and `owl:Thing`.
        {
            let cards = vec![
                crate::json_io::CardMeta {
                    marker: "Q0".into(),
                    min: false,
                    n: 2,
                    role: "__inv__r".into(),
                    filler: "http://ex.org/D".into(),
                },
                crate::json_io::CardMeta {
                    marker: "Q1".into(),
                    min: true,
                    n: 2,
                    role: "s".into(),
                    filler: "http://ex.org/E".into(),
                },
                crate::json_io::CardMeta {
                    marker: "Q2".into(),
                    min: false,
                    n: 1,
                    role: "r".into(),
                    filler: crate::frontend::iri::OWL_THING_IRI.into(),
                },
            ];
            let mut map: HashMap<String, Vec<(String, bool)>> = HashMap::new();
            let cr = |r: &str| {
                if let Some(b) = r.strip_prefix("__inv__") {
                    (b.to_string(), true)
                } else {
                    (r.to_string(), false)
                }
            };
            let cc = |c: &str| c.to_string();
            add_card_qual_filler_roles(&cards, &cr, &cc, &mut map);
            assert_eq!(
                map.get("http://ex.org/D"),
                Some(&vec![("r".to_string(), true)]),
                "A53_M04: !card.min qualified cardinality must populate qual_filler_roles: {map:?}"
            );
            assert!(!map.contains_key("http://ex.org/E"));
            assert!(!map.contains_key(crate::frontend::iri::OWL_THING_IRI));
        }

        // A53_M05: `eval_class_expr_at_bare` evaluates `ObjectAllValuesFrom` to `Some(true)`
        // at a bare element with zero outgoing edges.
        {
            let ofn_empty = format!(
                "{pfx}Ontology(<http://ex.org/r5_m05_empty>\n\
                 Declaration(Class(:B)) Declaration(ObjectProperty(:r))\n\
                 SubClassOf(owl:Thing ObjectAllValuesFrom(:r :B))\n)"
            );
            let prefixes = prefix_bindings(&ofn_empty).unwrap();
            let expand = |t: &str| resolved_name(t, &prefixes);
            assert!(
                empty_bare_element_is_model_safe(&ofn_empty, &expand),
                "A53_M05: ObjectAllValuesFrom must hold at an empty bare element"
            );
            let ofn_bare = format!(
                "{pfx}Ontology(<http://ex.org/r5_m05_bare>\n\
                 Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a))\n\
                 SubClassOf(:A ObjectAllValuesFrom(:r :B))\n\
                 ClassAssertion(:A :a)\n)"
            );
            let ind_of = |t: &str| {
                let full = resolved_name(t, &prefixes);
                (full == "http://ex.org/a").then_some(full)
            };
            let bare = bare_unconstrained_individuals(&ofn_bare, &ind_of, &expand);
            assert!(
                bare.contains("http://ex.org/a"),
                "A53_M05: bare_unconstrained_individuals must accept ObjectAllValuesFrom: {bare:?}"
            );
        }

        // A53_M06 (MINOR-04): `collect_individual_mentions_in_node` must record `ObjectHasValue`
        // targets so a stand-in individual mentioned only inside `ObjectHasValue(:r :b)` declines.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_m06>\n\
                 Declaration(Class(:A)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
                 SubClassOf(:A ObjectHasValue(:r :b))\n\
                 ClassAssertion(:A :a)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let mut raw = empty_raw_ht();
            // Materialize only `:a`, leaving `:b` as a stand-in.
            raw.labels = vec![vec!["__nom__http://ex.org/a".into(), "http://ex.org/A".into()]];
            let plan = from_exported_model(
                &ofn,
                &[":r".into()],
                &[":a".into(), ":b".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            );
            assert!(
                plan.is_none(),
                "A53_M06: stand-in individual mentioned in ObjectHasValue target must decline: {plan:?}"
            );
            // Punned property `:r` appearing ONLY in property position of `ObjectHasValue(:r :b)`
            // must NOT be recorded as an individual mention.
            let ofn_pun = format!(
                "{pfx}Ontology(<http://ex.org/r5_m06_pun>\n\
                 Declaration(Class(:A)) Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b)) \
                 Declaration(NamedIndividual(:r))\n\
                 SubClassOf(:A ObjectHasValue(:r :b))\n\
                 ClassAssertion(:A :a)\n)"
            );
            let meta_pun = meta_from_ofn(&ofn_pun);
            let r_s = meta_pun
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/r").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/r".into());
            let mut raw_pun = empty_raw_ht();
            raw_pun.labels = vec![
                vec!["__nom__http://ex.org/a".into(), "http://ex.org/A".into()],
                vec!["__nom__http://ex.org/b".into()],
            ];
            raw_pun.edges = vec![(0, r_s, 1)];
            let plan_pun = from_exported_model(
                &ofn_pun,
                &[":r".into()],
                &[":a".into(), ":b".into(), ":r".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw_pun,
                &meta_pun,
            );
            assert!(
                plan_pun.is_some(),
                "A53_M06: punned ObjectHasValue property name must not be treated as individual mention"
            );
        }

        // BLOCKER-01 + BLOCKER-02 + A53_M07 (MINOR-05):
        // (a) `use_base == true` with shifted post-prune `raw.blocked` vs pre-prune `raw.base_blocked`
        //     must read `base_blocked` and queue residual probes for incoming/outgoing blocked
        //     composite components (and decline the `--values` fast path).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_b12>\n\
                 Declaration(Class(:B1)) Declaration(Class(:B2))\n\
                 Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:sup)) \
                 Declaration(ObjectProperty(:tinv))\n\
                 Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:b0))\n\
                 TransitiveObjectProperty(:t)\n\
                 SubObjectPropertyOf(:t :sup)\n\
                 InverseObjectProperties(:t :tinv)\n\
                 SubClassOf(:B1 ObjectSomeValuesFrom(:t :B2))\n\
                 ClassAssertion(:B1 :z0)\n\
                 ClassAssertion(:B1 :b0)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let short_of = |iri: &str| {
                meta.iri_map
                    .iter()
                    .find_map(|(k, v)| (v == iri).then(|| k.clone()))
                    .unwrap_or_else(|| iri.into())
            };
            let t_s = short_of("http://ex.org/t");
            let mut raw = empty_raw_ht();
            // Pre-prune base model: 0=z0, 1=b0, 2=pruned_dummy, 3=blocked_child, 4=blocker
            // Incoming edge `(1=b0, t, 4=blocker)` + `(3=blocked_child, t, 0=z0)` with `base_blocked=[(3, 4)]`.
            raw.base_labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
                vec![],
                vec!["http://ex.org/B1".into()],
                vec!["http://ex.org/B1".into()],
            ];
            raw.base_edges = vec![(3, t_s.clone(), 0), (1, t_s, 4)];
            raw.base_blocked = vec![(3, 4)];
            // Post-prune shifted labels/blocked (elem 2 pruned; blocker shifts 4 -> 3, no edges at 3!).
            raw.labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
                vec!["http://ex.org/B1".into()],
                vec!["http://ex.org/B1".into()],
            ];
            raw.contexts = vec![
                "__nom__http://ex.org/z0".into(),
                "__nom__http://ex.org/b0".into(),
                "__ht_node_1".into(),
                "__ht_node_2".into(),
            ];
            raw.blocked = vec![(2, 3)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into(), ":sup".into(), ":tinv".into()],
                &[":z0".into(), ":b0".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("r5_b12 plan");
            // Both `:t` (0), super-role `:sup` (1), and inverse `:tinv` (2) must be queued for
            // residual probes across `(z0=0, b0=1)`.
            assert!(
                plan.residual_value_targets.contains(&(0, 0))
                    && plan.residual_value_targets.contains(&(1, 0))
                    && plan.residual_value_targets.contains(&(2, 1)),
                "BLOCKER-01/02: base_blocked + incoming edge must queue t, sup, tinv residuals: {plan:?}"
            );
            assert!(
                plan.residual_value_sources.contains(&0) && plan.residual_value_sources.contains(&1),
                "{plan:?}"
            );
        }

        // (a2) Incoming edge `(b0, t, blocker)` with pure `TransitiveObjectProperty(:t)` and
        //      NO `InverseObjectProperties` (kills R5_M12 dropping incoming `adj[v].push(...)`).
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_b12_no_inv>\n\
                 Declaration(Class(:B1)) Declaration(Class(:B2))\n\
                 Declaration(ObjectProperty(:t))\n\
                 Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:b0))\n\
                 TransitiveObjectProperty(:t)\n\
                 SubClassOf(:B1 ObjectSomeValuesFrom(:t :B2))\n\
                 ClassAssertion(:B1 :z0)\n\
                 ClassAssertion(:B1 :b0)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let t_s = meta
                .iri_map
                .iter()
                .find_map(|(k, v)| (v == "http://ex.org/t").then(|| k.clone()))
                .unwrap_or_else(|| "http://ex.org/t".into());
            let mut raw = empty_raw_ht();
            raw.base_labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
                vec!["http://ex.org/B1".into()],
                vec!["http://ex.org/B1".into()],
            ];
            raw.base_edges = vec![(2, t_s.clone(), 0), (1, t_s, 3)];
            raw.base_blocked = vec![(2, 3)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into()],
                &[":z0".into(), ":b0".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("r5_b12_no_inv plan");
            assert!(
                plan.residual_value_targets.contains(&(0, 1))
                    && plan.residual_value_sources.contains(&1),
                "R5_M12: incoming edge (b0, t, blocker) without inverse must reach b0 in G_comp: {plan:?}"
            );
        }

        // (c) MIAPA regression: unrelated sibling `:sib ⊑ :top_r` under shared super-property
        //     of `:t` (`Transitive(:t)`, `:t ⊑ :top_r`) must NOT pull `:sib` into
        //     `comp_body_roles` or `comp_derived_roles`.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_miapa_sib>\n\
                 Declaration(Class(:B1)) Declaration(Class(:B2))\n\
                 Declaration(ObjectProperty(:t)) Declaration(ObjectProperty(:top_r)) \
                 Declaration(ObjectProperty(:sib))\n\
                 Declaration(NamedIndividual(:z0))\n\
                 TransitiveObjectProperty(:t)\n\
                 SubObjectPropertyOf(:t :top_r)\n\
                 SubObjectPropertyOf(:sib :top_r)\n\
                 SubClassOf(:B1 ObjectSomeValuesFrom(:sib :B2))\n\
                 ClassAssertion(:B1 :z0)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let short_of = |iri: &str| {
                meta.iri_map
                    .iter()
                    .find_map(|(k, v)| (v == iri).then(|| k.clone()))
                    .unwrap_or_else(|| iri.into())
            };
            let sib_s = short_of("http://ex.org/sib");
            let top_s = short_of("http://ex.org/top_r");
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/z0".into(), "http://ex.org/B1".into()],
                vec!["http://ex.org/B2".into()],
                vec!["http://ex.org/B2".into()],
            ];
            raw.edges = vec![(0, sib_s, 1), (0, top_s, 1), (1, short_of("http://ex.org/sib"), 2)];
            raw.blocked = vec![(2, 1)];
            let plan = from_exported_model(
                &ofn,
                &[":t".into(), ":top_r".into(), ":sib".into()],
                &[":z0".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("r5_miapa_sib plan");
            assert!(
                plan.residual_value_targets.is_empty(),
                "MIAPA: blocked component with only non-composite sibling/super roles must queue 0 probes: {plan:?}"
            );
        }

        // (b) Blocked node + 2-step `ObjectPropertyChain` and 3-step `chain-n` (kills A53_M07 / MINOR-05).
        for (tag, chain_ax, roles_list) in [
            (
                "chain2",
                "SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2) :q)",
                vec![":r1".to_string(), ":r2".to_string(), ":q".to_string()],
            ),
            (
                "chain3",
                "SubObjectPropertyOf(ObjectPropertyChain(:r1 :r2 :r3) :q)",
                vec![
                    ":r1".to_string(),
                    ":r2".to_string(),
                    ":r3".to_string(),
                    ":q".to_string(),
                ],
            ),
        ] {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_{tag}>\n\
                 Declaration(ObjectProperty(:r1)) Declaration(ObjectProperty(:r2)) \
                 Declaration(ObjectProperty(:r3)) Declaration(ObjectProperty(:q))\n\
                 Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:b0))\n\
                 {chain_ax}\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let short_of = |iri: &str| {
                meta.iri_map
                    .iter()
                    .find_map(|(k, v)| (v == iri).then(|| k.clone()))
                    .unwrap_or_else(|| iri.into())
            };
            let mut raw = empty_raw_ht();
            raw.labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
                vec![],
                vec![],
            ];
            raw.edges = vec![
                (0, short_of("http://ex.org/r1"), 2),
                (3, short_of("http://ex.org/r2"), 1),
            ];
            raw.blocked = vec![(2, 3)];
            let plan = from_exported_model(
                &ofn,
                &roles_list,
                &[":z0".into(), ":b0".into()],
                true,
                false,
                &consistent_cls(),
                &empty_realization(),
                &raw,
                &meta,
            )
            .expect("chain blocked plan");
            let q_idx = roles_list.len() - 1;
            assert!(
                plan.residual_value_targets.contains(&(q_idx, 1)),
                "A53_M07 ({tag}): blocked composite chain component must queue head role :q: {plan:?}"
            );
        }

        // (c) External-blocker sentinel `(b, b)`, named-blocked `(0, 3)`, and non-tautological
        //     `SubObjectPropertyOf(owl:topObjectProperty :r)` on `!reconstructed` must all decline.
        {
            let ofn = format!(
                "{pfx}Ontology(<http://ex.org/r5_decl>\n\
                 Declaration(ObjectProperty(:t))\n\
                 Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:b0))\n\
                 TransitiveObjectProperty(:t)\n)"
            );
            let meta = meta_from_ofn(&ofn);
            let mut raw_ext = empty_raw_ht();
            raw_ext.labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
                vec![],
            ];
            raw_ext.blocked = vec![(2, 2)];
            assert!(
                from_exported_model(
                    &ofn,
                    &[":t".into()],
                    &[":z0".into(), ":b0".into()],
                    true,
                    false,
                    &consistent_cls(),
                    &empty_realization(),
                    &raw_ext,
                    &meta,
                )
                .is_none(),
                "external-blocker sentinel (b, b) must decline --values plan"
            );

            let mut raw_named = empty_raw_ht();
            raw_named.labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
                vec![],
            ];
            raw_named.blocked = vec![(0, 2)];
            assert!(
                from_exported_model(
                    &ofn,
                    &[":t".into()],
                    &[":z0".into(), ":b0".into()],
                    true,
                    false,
                    &consistent_cls(),
                    &empty_realization(),
                    &raw_named,
                    &meta,
                )
                .is_none(),
                "named blocked element must decline --values plan"
            );

            let ofn_top = format!(
                "{pfx}Ontology(<http://ex.org/r5_decl_top>\n\
                 Declaration(ObjectProperty(:r))\n\
                 Declaration(NamedIndividual(:z0)) Declaration(NamedIndividual(:b0))\n\
                 SubObjectPropertyOf(owl:topObjectProperty :r)\n)"
            );
            let meta_top = meta_from_ofn(&ofn_top);
            let mut raw_top = empty_raw_ht();
            raw_top.labels = vec![
                vec!["__nom__http://ex.org/z0".into()],
                vec!["__nom__http://ex.org/b0".into()],
            ];
            assert!(
                from_exported_model(
                    &ofn_top,
                    &[":r".into()],
                    &[":z0".into(), ":b0".into()],
                    true,
                    false,
                    &consistent_cls(),
                    &empty_realization(),
                    &raw_top,
                    &meta_top,
                )
                .is_none(),
                "non-tautological SubObjectPropertyOf(topObjectProperty :r) must decline --values plan"
            );
        }
    }
}
