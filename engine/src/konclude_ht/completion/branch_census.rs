//! Diagnostic (`KM_HT_BRANCH_CENSUS=<n>`): which rule opened the branches of a
//! class probe and what state the nodes of its graph are in, printed for every
//! probe whose graph has at least `n` nodes. Read-only.

use std::cell::RefCell;
use std::collections::HashMap;

use super::super::model::substrate::{Cint64, Id};
use super::super::process::node::IndividualProcessNode as N;
use super::super::process::NodeId;

#[derive(Default)]
struct Census {
    /// disjunction, at-most merge, at-most choose, expansion reuse, native rule
    kinds: [u64; 5],
    disjunctions: HashMap<Cint64, u64>,
    max_depth: usize,
    /// Disjunctions left open for two free disjuncts.
    left: u64,
    /// Role propagation (`ROLE_NAMES`).
    role: [u64; 9],
}

/// Conjunctions of automaton states applied; transitions applied; those
/// without a target; neighbours read; targets; operands already present;
/// operands added; restricted (one link) transitions; restricted transitions
/// passed over because the link has another role.
const ROLE_NAMES: [&str; 9] =
    ["states", "transitions", "no-target", "neighbours", "targets", "present", "added", "one-link", "passed-over"];
pub(crate) const ROLE_STATE: usize = 0;
pub(crate) const ROLE_TRANSITION: usize = 1;
pub(crate) const ROLE_NO_TARGET: usize = 2;
pub(crate) const ROLE_NEIGHBOUR: usize = 3;
pub(crate) const ROLE_TARGET: usize = 4;
pub(crate) const ROLE_PRESENT: usize = 5;
pub(crate) const ROLE_ADDED: usize = 6;
pub(crate) const ROLE_ONE_LINK: usize = 7;
pub(crate) const ROLE_PASSED_OVER: usize = 8;

thread_local! {
    static CENSUS: RefCell<Census> = RefCell::new(Census::default());
}

pub(crate) const KIND_DISJUNCTION: usize = 0;
pub(crate) const KIND_MERGE: usize = 1;
pub(crate) const KIND_CHOOSE: usize = 2;
pub(crate) const KIND_REUSE: usize = 3;
pub(crate) const KIND_NATIVE_RULE: usize = 4;

fn threshold() -> Option<usize> {
    static LIMIT: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| std::env::var("KM_HT_BRANCH_CENSUS").ok()?.trim().parse().ok())
}

/// One branch opened by `kind`; `concept_tag` names the disjunction.
pub(crate) fn note(kind: usize, concept_tag: Option<Cint64>, depth: usize) {
    if threshold().is_none() {
        return;
    }
    CENSUS.with(|c| {
        let mut c = c.borrow_mut();
        c.kinds[kind] += 1;
        c.max_depth = c.max_depth.max(depth);
        if let Some(tag) = concept_tag {
            *c.disjunctions.entry(tag).or_default() += 1;
        }
    });
}

/// `n` events of role propagation.
#[inline]
pub(crate) fn note_role(kind: usize, n: u64) {
    if threshold().is_some() {
        CENSUS.with(|c| c.borrow_mut().role[kind] += n);
    }
}

/// One disjunction left without a branch (two free disjuncts).
pub(crate) fn note_left_disjunction() {
    if threshold().is_some() {
        CENSUS.with(|c| c.borrow_mut().left += 1);
    }
}

/// Print and reset the census of the probe that just ended.
pub(crate) fn report(
    subject: &str,
    seconds: f64,
    names: &dyn Fn(Cint64) -> String,
    ctx: &super::context::CalculationAlgorithmContextBase,
) {
    let Some(limit) = threshold() else { return };
    let census = CENSUS.with(|c| std::mem::take(&mut *c.borrow_mut()));
    let pc = ctx.process_context();
    if pc.node_count() < limit {
        return;
    }
    let states: [(&str, Cint64); 10] = [
        ("direct-blocked", N::PRF_DIRECTBLOCKED),
        ("processing-blocked", N::PRF_PROCESSINGBLOCKED),
        ("indirect-blocked", N::PRF_INDIRECTBLOCKED),
        ("purged", N::PRF_PURGEDBLOCKED),
        ("satcache", N::PRF_SATISFIABLECACHED),
        ("below-satcache", N::PRF_ANCESTORSATISFIABLECACHED),
        ("sigblock", N::PRF_SIGNATUREBLOCKINGCACHED | N::PRF_ANCESTORSIGNATUREBLOCKINGCACHED),
        ("satnode", N::PRF_SATURATIONBLOCKINGCACHED),
        ("below-satnode", N::PRF_ANCESTORSATURATIONBLOCKINGCACHED),
        ("satnode-refused", N::PRF_SATURATIONBLOCKINGCACHEDINVALIDATED),
    ];
    let mut first = [0usize; 10];
    let (mut expanded, mut merged, mut nominal) = (0usize, 0usize, 0usize);
    let mut depth: HashMap<Cint64, usize> = HashMap::new();
    let mut inits: HashMap<Cint64, (usize, usize)> = HashMap::new();
    for i in 0..pc.node_count() {
        let node = pc.node(NodeId::new(i as Cint64));
        if node.has_merged_into_individual_node_id() {
            merged += 1;
            continue;
        }
        nominal += usize::from(node.is_nominal_individual_node());
        *depth.entry(node.individual_ancestor_depth()).or_default() += 1;
        let hit = states
            .iter()
            .position(|(_, flag)| node.has_partial_processing_restriction_flags(*flag));
        match hit {
            Some(k) => first[k] += 1,
            None => expanded += 1,
        }
        let init = node.individual_initialization_concept();
        if init != Id::NONE {
            let tag = ctx
                .ontology_arenas()
                .concept(pc.con_desc(init).get_concept())
                .get_concept_tag();
            let e = inits.entry(tag).or_default();
            e.0 += 1;
            e.1 += usize::from(hit.is_none());
        }
    }
    let mut line = format!(
        "BRIDGE-BRANCH-CENSUS {subject} {seconds:.1}s nodes={} merged={merged} nominal={nominal} expanded={expanded}",
        pc.node_count()
    );
    for ((name, _), n) in states.iter().zip(first) {
        line.push_str(&format!(" {name}={n}"));
    }
    line.push_str(&format!(
        " distinct={} branches: or={} merge={} choose={} reuse={} rule={} left={} max-depth={}",
        pc.distinct_hash_count(),
        census.kinds[0], census.kinds[1], census.kinds[2], census.kinds[3], census.kinds[4],
        census.left,
        census.max_depth
    ));
    eprintln!("{line}");
    let role: Vec<String> = ROLE_NAMES.iter().zip(census.role).map(|(name, n)| format!("{name}={n}")).collect();
    eprintln!("BRIDGE-BRANCH-CENSUS-ROLE {subject} {}", role.join(" "));
    let mut seen = std::collections::HashSet::new();
    ctx.processing_data_box().indi_process_vector.retained_bytes(&mut seen);
    let table: usize = ctx
        .databox_epoch_stack
        .iter()
        .map(|db| db.indi_process_vector.retained_bytes(&mut seen))
        .sum();
    eprintln!(
        "BRIDGE-BRANCH-CENSUS-MEMORY {subject} open-branches={} node-table-bytes={table} databox-bytes={} rss-kib={}",
        ctx.databox_epoch_stack.len(),
        ctx.databox_epoch_stack.len() * std::mem::size_of_val(ctx.processing_data_box()),
        crate::mem::tree_rss_bytes(std::process::id() as i32) / 1024
    );
    let mut by_depth: Vec<_> = depth.into_iter().collect();
    by_depth.sort_unstable();
    eprintln!("BRIDGE-BRANCH-CENSUS-DEPTH {subject} {by_depth:?}");
    let mut top: Vec<_> = census.disjunctions.into_iter().collect();
    top.sort_unstable_by_key(|&(t, n)| (std::cmp::Reverse(n), t));
    for (tag, n) in top.iter().take(12) {
        eprintln!("BRIDGE-BRANCH-CENSUS-OR {subject} {n} {}", names(*tag));
    }
    eprintln!("BRIDGE-BRANCH-CENSUS-OR {subject} different={}", top.len());
    let mut top: Vec<_> = inits.into_iter().collect();
    top.sort_unstable_by_key(|&(t, (n, _))| (std::cmp::Reverse(n), t));
    for (tag, (n, open)) in top.iter().take(15) {
        eprintln!("BRIDGE-BRANCH-CENSUS-INIT {subject} nodes={n} expanded={open} {}", names(*tag));
    }
    eprintln!("BRIDGE-BRANCH-CENSUS-INIT {subject} different={}", top.len());
}
