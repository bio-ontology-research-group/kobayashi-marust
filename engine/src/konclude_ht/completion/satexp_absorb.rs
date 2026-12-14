//! Satisfiable-cached absorption of generating and merging concepts
//! (docs/HYBRID-CB-HT.md section 23).
//!
//! A node that the satisfiable expander cache marks `PRF_SATISFIABLECACHED`
//! keeps running its own rules; Konclude only defers two kinds of concepts on
//! it, recording them for a later reapplication if the cache status is lost:
//!
//! * a generating concept (`∃`, `≥n`) whose successor the cache entry stands
//!   for (`applySOMERule`, cpp 14388-14393, guarded by
//!   `isGeneratingConceptSatisfiableCachedAbsorpable`, cpp 14217-14253);
//! * a merging at-most restriction (`applyATMOSTRule`, cpp 14938-14941).
//!
//! Two of Konclude's rule paths reach neither absorption, and the port took
//! both into it:
//!
//! 1. An unqualified `≤1 R` goes to `applyFUNCTIONALRule` (cpp 14933-14935)
//!    before the at-most absorption test, so it is never absorbed: it merges
//!    the node's `R`-neighbours and registers itself in the node's role
//!    reapply queue (cpp 14868-14871), which is what
//!    `isGeneratingConceptSatisfiableCachedAbsorpable` later reads to refuse
//!    absorbing an `∃R.C` whose successor would have to be merged into the
//!    ancestor.
//! 2. An `∃R.{a}` with a single positive nominal operand is answered by the
//!    VALUE shortcut of `applySOMERule` (cpp 14316-14380), which links the
//!    node to the nominal and returns before the absorption test.
//!
//! Two further port deviations meet the same cache: the existential test
//! read only the role reapply queue (`label_restricts_role_cardinality`),
//! and the replay of an entry skipped the AND rule
//! (`expanded_concept_skip_function`).
//!
//! `KM_HT_SATEXP_ABSORB_LEGACY=1` restores the port's former behaviour for
//! all of them (negative control); production never sets it.

use smallvec::SmallVec;

use super::super::model::op::{CCATLEAST, CCATMOST, CCBOTTOM, CCNOMINAL, CCTOP};
use super::super::model::ontology::OntologyArenas;
use super::super::model::substrate::{Cint64, NegLink};
use super::super::model::{ConceptId, RoleId};
use super::super::process::context::ProcessContext;
use super::super::process::{ConDescId, NodeId};

/// `KM_HT_SATEXP_ABSORB_LEGACY` (diagnostic): `1` or `all` restores every
/// arm; a comma list of `functional`, `top`, `value`, `label`, `replay`, `self`
/// restores those arms (`top`: the `⊤` qualifier of `atmost_is_functional_rule`;
/// `self`: omit `CCSELF` from satisfiable-branch relevance and compatibility).
fn parse_legacy_arm(arm: &str) -> bool {
    match super::satexp_absorb_legacy_value() {
        None => false,
        Some(v) => v == "1" || v == "all" || v.split(',').any(|a| a.trim() == arm),
    }
}

fn legacy_arm_functional() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| parse_legacy_arm("functional"))
}

fn legacy_arm_top() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| parse_legacy_arm("top"))
}

fn legacy_arm_value() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| parse_legacy_arm("value"))
}

fn legacy_arm_self() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| parse_legacy_arm("self"))
}

fn legacy_arm_replay() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| parse_legacy_arm("replay"))
}

fn legacy_arm_label() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| parse_legacy_arm("label"))
}

/// `true` when the diagnostic switch disables the `CCSELF` branch-relevance
/// and ancestor-compatibility checks of the satisfiable expander cache.
pub(crate) fn self_satexp_compat_disabled() -> bool {
    legacy_arm_self()
}

/// `true` when the at-most concept `concept` (negated: `¬≥n`) is Konclude's
/// functional `≤1 R`, which `applyATMOSTRule` sends to `applyFUNCTIONALRule`
/// (cpp 14924, 14933) and so never absorbs on a satisfiable-cached node:
/// cardinality 1 and no qualifier operand. A `⊤` qualifier counts as none:
/// Konclude's builder drops it (`CConcreteOntologyUpdateBuilder.cpp`
/// 1197-1199), while the bridge keeps it for `≤1 R` written with `owl:Thing`
/// (`SubClassOf(owl:Thing ObjectMaxCardinality(1 :r))`, seeds `nn1348min`,
/// `nn1116`). The bridge's concept stays as it is; only its absorption
/// follows Konclude's functional rule.
pub(crate) fn atmost_is_functional_rule(
    onto: &OntologyArenas,
    concept: ConceptId,
    negate: bool,
) -> bool {
    if legacy_arm_functional() {
        return false;
    }
    let c = onto.concept(concept);
    let cardinality: Cint64 = c.get_parameter() - Cint64::from(negate);
    if cardinality != 1 {
        return false;
    }
    match c.get_operand_list() {
        [] => true,
        [only] if !legacy_arm_top() => {
            let code = onto.concept(only.target).get_operator_code();
            (code == CCTOP && !only.negated) || (code == CCBOTTOM && only.negated)
        }
        _ => false,
    }
}

/// The cached-ancestor blocks that a successor created for a VALUE-shortcut
/// existential does not inherit: Konclude creates no successor there (it
/// links the node to the nominal), so nothing between the node and the
/// nominal is ever blocked by the node's cache status. Clearing a block only
/// lets the successor be processed (its nominal concept merges it into the
/// nominal), so it cannot change a correct verdict.
pub(crate) const VALUE_SHORTCUT_CLEARED_ANCESTOR_FLAGS: Cint64 =
    super::super::process::node::IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
        | super::super::process::node::IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED
        | super::super::process::node::IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED;

/// `true` when `parent_flags` denotes a live saturation-cached parent (itself
/// `PRF_SATURATIONBLOCKINGCACHED` and not `PRF_ANCESTORSATURATIONBLOCKINGCACHED`)
/// and the diagnostic `KM_HT_SATEXP_ABSORB_LEGACY=value` arm is not active.
pub(crate) fn parent_is_live_sat_cached(parent_flags: Cint64) -> bool {
    use super::super::process::node::IndividualProcessNode as N;
    !legacy_arm_value()
        && parent_flags & N::PRF_SATURATIONBLOCKINGCACHED != 0
        && parent_flags & N::PRF_ANCESTORSATURATIONBLOCKINGCACHED == 0
}

/// Precomputed per-role summary for deciding whether an unabsorbed successor
/// created from a live `PRF_SATURATIONBLOCKINGCACHED` parent must drop
/// `PRF_ANCESTORSATURATIONBLOCKINGCACHED`.
///
/// Built lazily once per ontology shape `(concept_count, role_count)` so:
/// 1. ontologies that never invoke unabsorbed-successor checks pay zero cost;
/// 2. unrestricted roles (e.g. `part_of`, `has_part`) resolve in O(1) with zero
///    heap allocations and zero concept-label scans;
/// 3. forward-only unqualified functional roles (`Functional(S)` / `≤1 S.⊤`
///    without any inverse-functional super-role or qualified/non-unit at-most)
///    only unblock a freshly created `∃`-successor eagerly when `parent`
///    already has `> 1` neighbors on that functional role (so `succ` could
///    merge with an ancestor or sibling). When `succ` is the sole neighbor of
///    `parent`, `apply_functional_rule` cannot fire any merge or clash without
///    reading `succ`'s label, while later reusing `succ`
///    (`try_extend_functional_successor_individual`) or merging two nodes
///    (`merge_individual_node_into`, or `apply_atmost_rule` once `links.len() > 1`)
///    abolishes `PRF_ANCESTORSATURATIONBLOCKINGCACHED`.
#[derive(Clone, Debug)]
struct RoleUnblockEntry {
    /// `role` or a forward super-role is functional (`≤1 S.⊤` on `parent`).
    forward_functional: bool,
    /// A forward-functional constraint came from a negated super-role
    /// (`role ⊑ S⁻`) whose inverse is not guaranteed to be installed as a
    /// forward role bucket on `parent`; always unblock eagerly in that case.
    forward_functional_untracked: bool,
    /// `role` or a forward super-role is inverse-functional, or an inverse
    /// super-role is functional (`≤1 S⁻.⊤` on `succ`).
    reverse_functional: bool,
    /// Positive forward roles in `{role} ∪ forward_super_roles(role)` that are
    /// functional or carry an unqualified `≤1 S.⊤` concept in the ontology.
    /// Checked for `link_count > 1` on `parent` in `should_clear_for_some`.
    forward_functional_roles: SmallVec<[RoleId; 2]>,
    /// Roles in `{role} ∪ forward_super_roles(role)` that occur in at least one
    /// non-functional (`n != 1` or qualified) at-most / negated at-least concept
    /// anywhere in the ontology.
    forward_non_functional_atmost_roles: SmallVec<[RoleId; 2]>,
    /// Roles in `{role} ∪ forward_super_roles(role)` that occur in any at-most
    /// or at-least concept anywhere in the ontology (used by `apply_atleast_rule`
    /// where `cardinality >= 2`).
    forward_all_atmost_roles: SmallVec<[RoleId; 2]>,
    /// Roles in `{inv(role)} ∪ inverse_super_roles(role)` that occur in any
    /// at-most or at-least concept anywhere in the ontology.
    reverse_atmost_roles: SmallVec<[RoleId; 2]>,
}

#[derive(Clone, Debug)]
pub(crate) struct RoleAtmostUnblockIndex {
    concept_count: usize,
    role_count: usize,
    role_has_any_atmost: Vec<bool>,
    entries: Vec<RoleUnblockEntry>,
}

impl RoleAtmostUnblockIndex {
    pub(crate) fn build(onto: &OntologyArenas) -> Self {
        let concept_count = onto.concept_count() as usize;
        let role_count = onto.role_count() as usize;
        let mut role_has_any_atmost = vec![false; role_count];
        let mut role_has_non_functional_atmost = vec![false; role_count];
        let mut role_has_functional_atmost = vec![false; role_count];
        for cid_raw in 0..onto.concept_count() {
            let cid = ConceptId::new(cid_raw);
            let c = onto.concept(cid);
            let code = c.get_operator_code();
            if code == CCATMOST || code == CCATLEAST {
                let r = c.get_role();
                if r.is_some() && r.index() < role_count {
                    role_has_any_atmost[r.index()] = true;
                    let is_func = if code == CCATMOST {
                        atmost_is_functional_rule(onto, cid, false)
                    } else {
                        atmost_is_functional_rule(onto, cid, true)
                    };
                    if is_func {
                        role_has_functional_atmost[r.index()] = true;
                    } else {
                        role_has_non_functional_atmost[r.index()] = true;
                    }
                }
            }
        }
        let mut entries = Vec::with_capacity(role_count);
        let push_role_unique = |vec: &mut SmallVec<[RoleId; 2]>, r: RoleId| {
            if r.is_some() && r.index() < role_count && !vec.contains(&r) {
                vec.push(r);
            }
        };
        for rid_raw in 0..onto.role_count() {
            let role = RoleId::new(rid_raw);
            let r_obj = onto.role(role);
            let mut forward_functional = r_obj.is_functional();
            let mut forward_functional_untracked = false;
            let mut reverse_functional = r_obj.is_inverse_functional();
            let mut forward_functional_roles: SmallVec<[RoleId; 2]> = SmallVec::new();
            let mut forward_non_functional_atmost_roles: SmallVec<[RoleId; 2]> = SmallVec::new();
            let mut forward_all_atmost_roles: SmallVec<[RoleId; 2]> = SmallVec::new();
            let mut reverse_atmost_roles: SmallVec<[RoleId; 2]> = SmallVec::new();

            let record_forward =
                |r: RoleId,
                 positive_installed: bool,
                 all_atmost: &mut SmallVec<[RoleId; 2]>,
                 non_func_atmost: &mut SmallVec<[RoleId; 2]>,
                 func_roles: &mut SmallVec<[RoleId; 2]>,
                 untracked: &mut bool| {
                    if r.is_some() && r.index() < role_count {
                        if role_has_any_atmost[r.index()] {
                            push_role_unique(all_atmost, r);
                        }
                        if role_has_non_functional_atmost[r.index()] {
                            push_role_unique(non_func_atmost, r);
                        }
                        if role_has_functional_atmost[r.index()] {
                            if positive_installed {
                                push_role_unique(func_roles, r);
                            } else {
                                *untracked = true;
                            }
                        }
                    }
                };
            let record_reverse = |r: RoleId, rev_atmost: &mut SmallVec<[RoleId; 2]>| {
                if r.is_some() && r.index() < role_count && role_has_any_atmost[r.index()] {
                    push_role_unique(rev_atmost, r);
                }
            };

            if r_obj.is_functional() {
                push_role_unique(&mut forward_functional_roles, role);
            }
            record_forward(
                role,
                true,
                &mut forward_all_atmost_roles,
                &mut forward_non_functional_atmost_roles,
                &mut forward_functional_roles,
                &mut forward_functional_untracked,
            );
            let inv = r_obj.get_inverse_role();
            if inv.is_some() {
                let inv_obj = onto.role(inv);
                if inv_obj.is_functional() {
                    reverse_functional = true;
                }
                if inv_obj.is_inverse_functional() {
                    forward_functional = true;
                    push_role_unique(&mut forward_functional_roles, role);
                }
                record_reverse(inv, &mut reverse_atmost_roles);
            }
            let mut positive_super_roles: SmallVec<[RoleId; 4]> = SmallVec::new();
            positive_super_roles.push(role);
            for sr in r_obj.get_indirect_super_role_list() {
                if !sr.negated && sr.target.is_some() && !positive_super_roles.contains(&sr.target)
                {
                    positive_super_roles.push(sr.target);
                }
            }
            for sr in r_obj.get_indirect_super_role_list() {
                if !sr.negated {
                    let sr_obj = onto.role(sr.target);
                    if sr_obj.is_functional() {
                        forward_functional = true;
                        push_role_unique(&mut forward_functional_roles, sr.target);
                    }
                    if sr_obj.is_inverse_functional() {
                        reverse_functional = true;
                    }
                    record_forward(
                        sr.target,
                        true,
                        &mut forward_all_atmost_roles,
                        &mut forward_non_functional_atmost_roles,
                        &mut forward_functional_roles,
                        &mut forward_functional_untracked,
                    );
                    let sr_inv = sr_obj.get_inverse_role();
                    if sr_inv.is_some() {
                        let sr_inv_obj = onto.role(sr_inv);
                        if sr_inv_obj.is_functional() {
                            reverse_functional = true;
                        }
                        if sr_inv_obj.is_inverse_functional() {
                            forward_functional = true;
                            push_role_unique(&mut forward_functional_roles, sr.target);
                        }
                        record_reverse(sr_inv, &mut reverse_atmost_roles);
                    }
                } else {
                    // `role ⊑ sr.target⁻`: `sr.target` functional constrains
                    // `succ` (`reverse_functional`), while `sr.target`
                    // inverse-functional makes `sr.target⁻` functional on
                    // `parent` (`forward_functional`). When `sr.target`'s
                    // inverse is also a positive super-role of `role`, every
                    // `role`-edge installs that inverse on `parent`, so we
                    // track it in `forward_functional_roles`; otherwise mark
                    // it untracked.
                    let sr_obj = onto.role(sr.target);
                    let sr_inv = sr_obj.get_inverse_role();
                    let sr_inv_tracked =
                        sr_inv.is_some() && positive_super_roles.contains(&sr_inv);
                    if sr_obj.is_functional() {
                        reverse_functional = true;
                    }
                    if sr_obj.is_inverse_functional() {
                        forward_functional = true;
                        if sr_inv_tracked {
                            push_role_unique(&mut forward_functional_roles, sr_inv);
                        } else {
                            forward_functional_untracked = true;
                        }
                    }
                    record_reverse(sr.target, &mut reverse_atmost_roles);
                    if sr_inv.is_some() {
                        let sr_inv_obj = onto.role(sr_inv);
                        if sr_inv_obj.is_functional() {
                            forward_functional = true;
                            if sr_inv_tracked {
                                push_role_unique(&mut forward_functional_roles, sr_inv);
                            } else {
                                forward_functional_untracked = true;
                            }
                        }
                        if sr_inv_obj.is_inverse_functional() {
                            reverse_functional = true;
                        }
                        record_forward(
                            sr_inv,
                            sr_inv_tracked,
                            &mut forward_all_atmost_roles,
                            &mut forward_non_functional_atmost_roles,
                            &mut forward_functional_roles,
                            &mut forward_functional_untracked,
                        );
                    }
                }
            }
            entries.push(RoleUnblockEntry {
                forward_functional,
                forward_functional_untracked,
                reverse_functional,
                forward_functional_roles,
                forward_non_functional_atmost_roles,
                forward_all_atmost_roles,
                reverse_atmost_roles,
            });
        }
        Self {
            concept_count,
            role_count,
            role_has_any_atmost,
            entries,
        }
    }

    #[inline]
    pub(crate) fn matches(&self, onto: &OntologyArenas) -> bool {
        self.concept_count == onto.concept_count() as usize
            && self.role_count == onto.role_count() as usize
    }

    #[inline]
    pub(crate) fn has_any_atmost_on_role(&self, role: RoleId) -> bool {
        role.is_some()
            && self
                .role_has_any_atmost
                .get(role.index())
                .copied()
                .unwrap_or(false)
    }

    /// Returns `true` if `is_generating_concept_satisfiable_cached_absorpable`
    /// can possibly return `false` for a generating concept on `role`.
    ///
    /// Exact invariant (verified by `debug_assert!` in `u03.rs`): every `return false`
    /// inside `is_generating_concept_satisfiable_cached_absorpable` requires either an
    /// inverse-functional negated super-role (`entry.forward_functional`), a functional
    /// forward/inverse-negated super-role (`entry.forward_functional`), or an at-most /
    /// at-least concept in the ontology on a forward/inverse-negated super-role
    /// (`!entry.forward_all_atmost_roles.is_empty()`). Fails closed (`true`) if `role`
    /// is out of range.
    #[inline]
    pub(crate) fn role_can_fail_sat_cache_absorption(&self, role: RoleId) -> bool {
        match self.entries.get(role.index()) {
            Some(entry) => entry.forward_functional || !entry.forward_all_atmost_roles.is_empty(),
            None => true,
        }
    }

    pub(crate) fn should_clear_for_some(
        &self,
        pc: &ProcessContext,
        onto: &OntologyArenas,
        parent: NodeId,
        succ: NodeId,
        role: RoleId,
    ) -> bool {
        let Some(entry) = self.entries.get(role.index()) else {
            return false;
        };
        if entry.reverse_functional || entry.forward_functional_untracked {
            return true;
        }
        if node_has_multiple_role_successors(pc, parent, &entry.forward_functional_roles) {
            return true;
        }
        if entry.forward_non_functional_atmost_roles.is_empty()
            && entry.reverse_atmost_roles.is_empty()
        {
            return false;
        }
        label_has_atmost_for_roles(
            pc,
            onto,
            parent,
            &entry.forward_non_functional_atmost_roles,
            true,
        ) || label_has_atmost_for_roles(pc, onto, succ, &entry.reverse_atmost_roles, false)
    }

    pub(crate) fn should_clear_for_atleast(
        &self,
        pc: &ProcessContext,
        onto: &OntologyArenas,
        parent: NodeId,
        succ: NodeId,
        role: RoleId,
    ) -> bool {
        let Some(entry) = self.entries.get(role.index()) else {
            return false;
        };
        if entry.reverse_functional || entry.forward_functional {
            return true;
        }
        if entry.forward_all_atmost_roles.is_empty() && entry.reverse_atmost_roles.is_empty() {
            return false;
        }
        label_has_atmost_for_roles(pc, onto, parent, &entry.forward_all_atmost_roles, false)
            || label_has_atmost_for_roles(pc, onto, succ, &entry.reverse_atmost_roles, false)
    }
}

/// `true` when `node`'s role-successor hash holds `> 1` neighbors on any role
/// in `roles` (so a freshly installed successor is NOT the sole neighbor and
/// could trigger a functional merge with an ancestor or sibling).
fn node_has_multiple_role_successors(pc: &ProcessContext, node: NodeId, roles: &[RoleId]) -> bool {
    if node.is_none() || roles.is_empty() {
        return false;
    }
    let rsh = pc.node(node).use_reapply_role_succ_hash;
    if rsh.is_none() {
        return false;
    }
    let hash = &pc.role_succ_hash(rsh).role_successor_data_hash;
    roles
        .iter()
        .any(|r| hash.get(r).is_some_and(|d| d.link_count > 1))
}

/// `true` when `node`'s concept label holds an at-most restriction (`≤n S.C` or
/// `¬≥n S.C`) on any role in `roles`. When `non_functional_only` is true,
/// unqualified `≤1 S` (`atmost_is_functional_rule`) is skipped because it is
/// handled by the sole-neighbor check and deferred merge unblocking.
fn label_has_atmost_for_roles(
    pc: &ProcessContext,
    onto: &OntologyArenas,
    node: NodeId,
    roles: &[RoleId],
    non_functional_only: bool,
) -> bool {
    if node.is_none() || roles.is_empty() {
        return false;
    }
    let ls = pc.node(node).use_reapply_con_label_set;
    if ls.is_none() {
        return false;
    }
    let mut it = pc.label_set(ls).get_concept_label_set_iterator(true, false, false);
    while it.has_next() {
        let cd: ConDescId = it.next(true, pc);
        if cd.is_none() {
            break;
        }
        let des = pc.con_desc(cd);
        let cid = des.get_concept();
        let concept = onto.concept(cid);
        let code = concept.get_operator_code();
        if ((code == CCATMOST && !des.is_negated()) || (code == CCATLEAST && des.is_negated()))
            && roles.contains(&concept.get_role())
            && (!non_functional_only || !atmost_is_functional_rule(onto, cid, des.is_negated()))
        {
            return true;
        }
    }
    false
}

/// `true` when an `∃` (or `≥1`) with these operands is answered by Konclude's
/// VALUE shortcut in `applySOMERule` and so never reaches the
/// satisfiable-cached absorption: one operand, positive after `negate`, whose
/// operator is `CCNOMINAL` (cpp 14316-14318; the saturation-integrated
/// nominal arm needs a saturation node with an integrated nominal, which the
/// port does not consult here, so that arm keeps the absorption test).
pub(crate) fn some_is_value_shortcut(
    onto: &OntologyArenas,
    operands: &[NegLink<ConceptId>],
    negate: bool,
) -> bool {
    if legacy_arm_value() || operands.len() != 1 {
        return false;
    }
    let operand = operands[0];
    !(operand.negated ^ negate) && onto.concept(operand.target).get_operator_code() == CCNOMINAL
}

/// The skip function for a concept replayed from a satisfiable expander cache
/// entry (`expandCachedConcepts`, cpp 6482): Konclude passes `applyANDRule`,
/// because an entry is written only after direct rule preprocessing has
/// applied every AND-family concept (AND, SUB, EQ, TOP, IMPLTRIG,
/// BRANCHTRIG, priority 13, above the immediate-processing limit 8) to the
/// label, so their operands are in the entry and replayed with them. The
/// port runs most terminologies without direct rule preprocessing, so an
/// entry can be written while such a concept still waits in the queue (seen
/// on `m53tiny`: `{GO_0005518, Continuant}` expanded to `GO_0003674` before
/// `GO_0003674 ⊑ Function` was applied, and a later replay added
/// `GO_0003674` without its operand, hiding the clash with `¬Function`).
/// The replay therefore queues AND-family concepts as well; their rule only
/// re-adds operands, so this can cost a rule application, never an answer.
/// `KM_HT_SATEXP_ABSORB_LEGACY=replay` restores Konclude's skip.
pub(crate) fn expanded_concept_skip_function() -> super::algorithm::TableauRuleFunction {
    if legacy_arm_replay() {
        super::u04::TABLEAU_RULE_APPLY_AND
    } else {
        super::super::model::substrate::INVALID
    }
}

/// `true` when the label of `node` holds a cardinality restriction on `role`
/// (`≤n role.C`, or `¬≥n role.C`), processed or still queued.
///
/// `isGeneratingConceptSatisfiableCachedAbsorpable` (cpp 14217-14253) refuses
/// to absorb `∃R.C` on a satisfiable-cached node whose link to its ancestor
/// carries a super role `S` of `R` with an at-most or at-least restriction in
/// the node's role reapply queue. A restriction enters that queue when its
/// rule runs, so the test depends on the order in which the node's queue
/// pops the existential and the restriction. Konclude gives an unqualified
/// `≤1 S` priority 5.5, above `∃` (4), so that restriction is registered
/// first; a qualified `≤n S.C` has priority 3 plus an offset, below `∃`, and
/// is not. The port reaches the second case for every `≤1 S.⊤` the bridge
/// builds with a `⊤` operand (`SubClassOf(owl:Thing ObjectMaxCardinality(1 :r))`,
/// seed `nn1348min`), where Konclude's builder drops the operand. Reading
/// the label as well makes the refusal independent of the queue order. It
/// can only refuse more absorptions, which runs the ordinary rule
/// (docs/HYBRID-CB-HT.md section 23); `KM_HT_SATEXP_ABSORB_LEGACY=label`
/// restores the reapply-queue-only test.
pub(crate) fn label_restricts_role_cardinality(
    pc: &ProcessContext,
    onto: &OntologyArenas,
    node: NodeId,
    role: RoleId,
) -> bool {
    if legacy_arm_label() || node.is_none() {
        return false;
    }
    let ls = pc.node(node).use_reapply_con_label_set;
    if ls.is_none() {
        return false;
    }
    let mut it = pc.label_set(ls).get_concept_label_set_iterator(true, false, false);
    while it.has_next() {
        let cd: ConDescId = it.next(true, pc);
        if cd.is_none() {
            break;
        }
        let des = pc.con_desc(cd);
        let concept = onto.concept(des.get_concept());
        let code = concept.get_operator_code();
        if ((code == CCATMOST && !des.is_negated()) || (code == CCATLEAST && des.is_negated()))
            && concept.get_role() == role
        {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::model::role::Role;
    use super::super::super::process::node::IndividualProcessNode;
    use super::super::super::model::substrate::Id;

    #[test]
    fn role_atmost_unblock_index_defers_sole_forward_functional_and_unblocks_multi_or_reverse() {
        use super::super::super::process::satellites::{
            ReapplyRoleSuccessorData, ReapplyRoleSuccessorHash,
        };

        let mut onto = OntologyArenas::new();
        let mut f_role = Role::new();
        f_role.set_functional(true);
        let f = onto.alloc_role(f_role);

        let mut r1_role = Role::new();
        r1_role.add_indirect_super_role_linker(NegLink {
            target: f,
            negated: false,
        });
        let r1 = onto.alloc_role(r1_role);

        let mut rev_f_role = Role::new();
        rev_f_role.set_inverse_functional(true);
        let rev_f = onto.alloc_role(rev_f_role);

        let unrestricted = onto.alloc_role(Role::new());

        let mut pc = ProcessContext::new();
        let parent = pc.alloc_node(IndividualProcessNode::new(Id::NONE));
        let succ = pc.alloc_node(IndividualProcessNode::new(Id::NONE));
        let rsh = pc.alloc_role_succ_hash(ReapplyRoleSuccessorHash::new(0));
        pc.node_mut(parent).use_reapply_role_succ_hash = rsh;
        pc.role_succ_hash_mut(rsh)
            .role_successor_data_hash
            .insert(
                f,
                ReapplyRoleSuccessorData {
                    link_count: 1,
                    ..Default::default()
                },
            );

        let idx = RoleAtmostUnblockIndex::build(&onto);
        assert!(
            !idx.should_clear_for_some(&pc, &onto, parent, succ, f),
            "sole forward-only functional successor defers unblock"
        );
        assert!(
            !idx.should_clear_for_some(&pc, &onto, parent, succ, r1),
            "sole sub-role of forward-only functional role defers unblock"
        );
        assert!(
            idx.should_clear_for_atleast(&pc, &onto, parent, succ, f),
            "at-least (>=2) on forward-functional role still unblocks eagerly"
        );
        assert!(
            idx.should_clear_for_some(&pc, &onto, parent, succ, rev_f),
            "inverse-functional role always unblocks eagerly"
        );
        assert!(
            !idx.should_clear_for_some(&pc, &onto, parent, succ, unrestricted),
            "unrestricted role without functional or at-most super-roles stays O(1) false"
        );

        // Once parent has > 1 neighbor on `f` (e.g. an ancestor + fresh succ),
        // unblock eagerly.
        pc.role_succ_hash_mut(rsh)
            .role_successor_data_hash
            .get_mut(&f)
            .unwrap()
            .link_count = 2;
        assert!(
            idx.should_clear_for_some(&pc, &onto, parent, succ, f),
            "multi-neighbor forward-functional role must unblock eagerly"
        );
        assert!(
            idx.should_clear_for_some(&pc, &onto, parent, succ, r1),
            "multi-neighbor sub-role of forward-functional role must unblock eagerly"
        );
    }

    #[test]
    fn role_atmost_unblock_index_tracks_paired_inverse_functional_super_role() {
        use super::super::super::process::satellites::{
            ReapplyRoleSuccessorData, ReapplyRoleSuccessorHash,
        };

        let mut onto = OntologyArenas::new();
        let f = onto.alloc_role(Role::new());
        let inv_f = onto.alloc_role(Role::new());
        let g = onto.alloc_role(Role::new());
        let inv_g = onto.alloc_role(Role::new());

        onto.role_mut(f).set_functional(true).set_inverse_role(inv_f);
        onto.role_mut(inv_f)
            .set_inverse_functional(true)
            .set_inverse_role(f);
        onto.role_mut(g)
            .set_inverse_functional(true)
            .set_inverse_role(inv_g);
        onto.role_mut(inv_g)
            .set_functional(true)
            .set_inverse_role(g);

        // Bridge-style symmetric super-role list for `f ≡ g⁻`.
        for (target, negated) in [(f, false), (inv_f, true), (inv_g, false), (g, true)] {
            onto.role_mut(f)
                .add_indirect_super_role_linker(NegLink { target, negated });
        }

        let mut pc = ProcessContext::new();
        let parent = pc.alloc_node(IndividualProcessNode::new(Id::NONE));
        let succ = pc.alloc_node(IndividualProcessNode::new(Id::NONE));
        let rsh = pc.alloc_role_succ_hash(ReapplyRoleSuccessorHash::new(0));
        pc.node_mut(parent).use_reapply_role_succ_hash = rsh;
        for r in [f, inv_g] {
            pc.role_succ_hash_mut(rsh)
                .role_successor_data_hash
                .insert(
                    r,
                    ReapplyRoleSuccessorData {
                        link_count: 1,
                        ..Default::default()
                    },
                );
        }

        let idx = RoleAtmostUnblockIndex::build(&onto);
        assert!(
            !idx.should_clear_for_some(&pc, &onto, parent, succ, f),
            "paired Functional(f)/InverseFunctional(g) with tracked inv_g defers sole successor"
        );
        pc.role_succ_hash_mut(rsh)
            .role_successor_data_hash
            .get_mut(&inv_g)
            .unwrap()
            .link_count = 2;
        assert!(
            idx.should_clear_for_some(&pc, &onto, parent, succ, f),
            "second neighbor on tracked inv_g must unblock eagerly"
        );
    }
}
