//! The serial ELC rule loop of the pure EL route, in the Rust subset that
//! Charon and Aeneas translate to Lean.
//!
//! This is the code that runs for `elcomplete::run` (no fresh inverse
//! witnesses, no `KM_ELC_PAR_NF4` frontier batch, no `KM_ELC_PROFILE`): the
//! rule firing of the former `run_inner` body, unchanged in order and in the
//! facts it adds, with the stores behind three small traits.
//!
//! * [`CoreRules`] is the read-only rule index (`Idx`).
//! * [`CoreLabels`] is the label store `sub_super` together with the worklist.
//! * [`CoreLinks`] is the edge store: forward edges, backward links by exact
//!   role, the roles of the backward links, and the NF4 propagations.
//!
//! The Lean proof (`lean-aeneas/ELCore/`) is about the Aeneas translation of
//! THIS file and assumes only the trait contracts stated on each method; the
//! hash-set implementations of the traits in `elcomplete.rs` are the trusted
//! part. Keep this file inside the translatable subset: no closures, no
//! iterators, no standard collections other than `Vec`, plain `while` loops.
//! `verify/elcore-charon/` compiles this same file for Charon.

/// Concept id of `⊤` (`elcomplete::TOP`).
pub const CORE_TOP: u32 = 0;

/// Concept id of `⊥` (`elcomplete::BOTTOM`).
pub const CORE_BOTTOM: u32 = 1;

/// The NF2 join enumerates the label instead of the candidate list when the
/// candidates outnumber the label this many times (`elcomplete`'s
/// `NF2_LABEL_SIDE_RATIO`).
pub const CORE_NF2_LABEL_SIDE_RATIO: usize = 8;

/// A popped worklist item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CoreItem {
    /// `d` was added to the label of `c`.
    Sub(u32, u32),
    /// The edge `(c, r, d)` was added.
    Edge(u32, u32, u32),
}

/// The rule index. Contracts (what the proof assumes):
/// `nf1_sups(d)` lists `E` with `d ⊑ E`; `nf2_cands(d)` lists `[X, E]` with
/// `d ⊓ X ⊑ E` or `X ⊓ d ⊑ E`, sorted by `X`; `nf5(d)` iff `d ⊑ ⊥`;
/// `nf3_edges(d)` lists `[R, F]` with `d ⊑ ∃R.F`; `nf4_axioms(d)` lists
/// `[R, E]` with `∃R.d ⊑ E`; `nf7_sups(r1, r2)` lists `T` with
/// `r1 ∘ r2 ⊑ T`; `role_supers(r)` contains `r`, every direct NF6 super-role
/// of `r`, and only roles above `r`; `has_nf4` / `has_nf7` are false only
/// when there is no NF4 / NF7 axiom. Each list contains every such axiom.
pub trait CoreRules {
    fn nf1_sups(&self, d: u32) -> &[u32];
    fn nf2_cands(&self, d: u32) -> &[[u32; 2]];
    fn nf5(&self, d: u32) -> bool;
    fn nf3_edges(&self, d: u32) -> &[[u32; 2]];
    fn nf4_axioms(&self, d: u32) -> &[[u32; 2]];
    fn has_nf4(&self) -> bool;
    fn has_nf7(&self) -> bool;
    fn nf7_sups(&self, r1: u32, r2: u32) -> &[u32];
    fn role_supers(&self, r: u32) -> &[u32];
}

/// The label store and the worklist. Contracts: `add_sub(c, d)` inserts
/// `d` into the label of `c` and queues `Sub(c, d)` exactly when it was not
/// there; `push_edge_item` queues an edge item; `pop` removes and returns
/// some queued item, `None` only when nothing is queued; `has_sub` is label
/// membership; `label(c)` lists the label of `c`, `label_len` its size.
pub trait CoreLabels {
    fn pop(&mut self) -> Option<CoreItem>;
    fn has_sub(&self, c: u32, d: u32) -> bool;
    fn add_sub(&mut self, c: u32, d: u32);
    fn push_edge_item(&mut self, c: u32, r: u32, d: u32);
    fn label_len(&self, c: u32) -> usize;
    fn label(&self, c: u32) -> Vec<u32>;
}

/// The edge store. Contracts: `insert_edge(c, r, d)` inserts the edge and
/// returns whether it was new; `parents(c, r)` lists the `p` with an edge
/// `(p, r, c)`; `in_roles(c)` lists every role of an edge into `c`;
/// `out_edges(d)` lists the `[r, e]` with an edge `(d, r, e)`; `prop(d, r)`
/// lists the registered propagations, `push_prop` registers one;
/// `in_roles_vec` and `parents_vec` are owned copies of `in_roles` and
/// `parents`.
pub trait CoreLinks {
    fn insert_edge(&mut self, c: u32, r: u32, d: u32) -> bool;
    fn parents(&self, c: u32, r: u32) -> &[u32];
    fn in_roles(&self, c: u32) -> &[u32];
    fn out_edges(&self, d: u32) -> Vec<[u32; 2]>;
    fn in_roles_vec(&self, c: u32) -> Vec<u32>;
    fn parents_vec(&self, c: u32, r: u32) -> Vec<u32>;
    fn prop(&self, d: u32, r: u32) -> &[u32];
    fn push_prop(&mut self, c: u32, r: u32, e: u32);
}

/// Rust `State::add_edge`: insert, and queue the item if the edge is new.
#[inline]
pub fn core_add_edge<L: CoreLabels, K: CoreLinks>(
    labels: &mut L,
    links: &mut K,
    c: u32,
    r: u32,
    d: u32,
) {
    if links.insert_edge(c, r, d) {
        labels.push_edge_item(c, r, d);
    }
}

/// R⊓ (NF2) for the new subsumer `d` of `c`: whichever side is smaller is
/// enumerated, the candidate list (testing the label) or the label (binary
/// searching the sorted candidate list).
pub fn core_fire_nf2<R: CoreRules, L: CoreLabels>(rules: &R, labels: &mut L, c: u32, d: u32) {
    let cands = rules.nf2_cands(d);
    let n = cands.len();
    if n == 0 {
        return;
    }
    let label_len = labels.label_len(c);
    if label_len > usize::MAX / CORE_NF2_LABEL_SIDE_RATIO
        || n <= label_len * CORE_NF2_LABEL_SIDE_RATIO
    {
        let mut i = 0;
        while i < n {
            if labels.has_sub(c, cands[i][0]) {
                labels.add_sub(c, cands[i][1]);
            }
            i += 1;
        }
        return;
    }
    let label = labels.label(c);
    let m = label.len();
    let mut j = 0;
    while j < m {
        let present = label[j];
        let mut lo = 0;
        let mut hi = n;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if cands[mid][0] < present {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        while lo < n && cands[lo][0] == present {
            labels.add_sub(c, cands[lo][1]);
            lo += 1;
        }
        j += 1;
    }
}

/// R⊑ (NF1): C ⊑ D, D ⊑ E ⟹ C ⊑ E.
pub fn core_sub_nf1<R: CoreRules, L: CoreLabels>(rules: &R, labels: &mut L, c: u32, d: u32) {
    let sups = rules.nf1_sups(d);
    let mut i = 0;
    while i < sups.len() {
        labels.add_sub(c, sups[i]);
        i += 1;
    }
}

/// R⊥ (NF5): D ⊑ ⊥ ⟹ C ⊑ ⊥.
pub fn core_sub_nf5<R: CoreRules, L: CoreLabels>(rules: &R, labels: &mut L, c: u32, d: u32) {
    if rules.nf5(d) {
        labels.add_sub(c, CORE_BOTTOM);
    }
}

/// R∃ (NF3): C ⊑ D, D ⊑ ∃R.F ⟹ edge (C, R, F).
pub fn core_sub_nf3<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    d: u32,
) {
    let exs = rules.nf3_edges(d);
    let mut i = 0;
    while i < exs.len() {
        core_add_edge(labels, links, c, exs[i][0], exs[i][1]);
        i += 1;
    }
}

/// R⊥-edge: C ⊑ ⊥ propagates backwards along every edge into C.
pub fn core_sub_bottom_back<L: CoreLabels, K: CoreLinks>(labels: &mut L, links: &K, c: u32) {
    let roles = links.in_roles(c);
    let mut i = 0;
    while i < roles.len() {
        let ps = links.parents(c, roles[i]);
        let mut j = 0;
        while j < ps.len() {
            labels.add_sub(ps[j], CORE_BOTTOM);
            j += 1;
        }
        i += 1;
    }
}

/// The NF4 conclusions `E` of the axioms `axs[lo..hi]` (one role) for every
/// parent in `ps`.
pub fn core_sub_nf4_group<L: CoreLabels>(
    labels: &mut L,
    axs: &[[u32; 2]],
    lo: usize,
    hi: usize,
    ps: &[u32],
) {
    let mut j = 0;
    while j < ps.len() {
        let mut k = lo;
        while k < hi {
            labels.add_sub(ps[j], axs[k][1]);
            k += 1;
        }
        j += 1;
    }
}

/// The end of the run of axioms with the role `role` that starts before `hi`.
pub fn core_role_run_end(axs: &[[u32; 2]], role: u32, hi: usize) -> usize {
    let n = axs.len();
    let mut hi = hi;
    while hi < n && axs[hi][0] == role {
        hi += 1;
    }
    hi
}

/// R∃⁻ (NF4), ELK style: register the propagations `∃R.d ⊑ E` at `c`, then
/// join them with the backward links of `c` along the exact role `R`.
pub fn core_sub_nf4<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    d: u32,
) {
    let axs = rules.nf4_axioms(d);
    let n4 = axs.len();
    let mut i = 0;
    while i < n4 {
        links.push_prop(c, axs[i][0], axs[i][1]);
        i += 1;
    }
    if links.in_roles(c).is_empty() {
        return;
    }
    let mut lo = 0;
    while lo < n4 {
        let role = axs[lo][0];
        let hi = core_role_run_end(axs, role, lo + 1);
        let ps = links.parents(c, role);
        core_sub_nf4_group(labels, axs, lo, hi, ps);
        lo = hi;
    }
}

/// The Sub arm: `d` was added to the label of `c`.
pub fn core_process_sub<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    d: u32,
) {
    core_sub_nf1(rules, labels, c, d);
    core_fire_nf2(rules, labels, c, d);
    core_sub_nf5(rules, labels, c, d);
    core_sub_nf3(rules, labels, links, c, d);
    if d == CORE_BOTTOM {
        core_sub_bottom_back(labels, links, c);
    }
    core_sub_nf4(rules, labels, links, c, d);
}

/// NF7 conclusions `first ∘ second ⊑ T` for the edge pair `(a, first, m)`,
/// `(m, second, t)`: the edge `(a, S, t)` for every super-role `S` of every
/// such `T`.
pub fn core_fire_nf7<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    a: u32,
    first: u32,
    second: u32,
    t: u32,
) {
    let sups = rules.nf7_sups(first, second);
    let mut i = 0;
    while i < sups.len() {
        let roles = rules.role_supers(sups[i]);
        let mut j = 0;
        while j < roles.len() {
            core_add_edge(labels, links, a, roles[j], t);
            j += 1;
        }
        i += 1;
    }
}

/// R∃⁻ (NF4), ELK backward-link join against the propagations at `d`.
pub fn core_edge_nf4<L: CoreLabels, K: CoreLinks>(labels: &mut L, links: &K, c: u32, r: u32, d: u32) {
    let es = links.prop(d, r);
    let mut i = 0;
    while i < es.len() {
        labels.add_sub(c, es[i]);
        i += 1;
    }
}

/// R⊥-edge: an edge to an unsatisfiable target.
pub fn core_edge_bottom<L: CoreLabels>(labels: &mut L, c: u32, d: u32) {
    if labels.has_sub(d, CORE_BOTTOM) {
        labels.add_sub(c, CORE_BOTTOM);
    }
}

/// R∘ (NF7) with the new edge `(c, r, d)` first: compose with the edges
/// leaving `d`.
pub fn core_edge_nf7_out<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    r: u32,
    d: u32,
) {
    let out = links.out_edges(d);
    let mut i = 0;
    while i < out.len() {
        core_fire_nf7(rules, labels, links, c, r, out[i][0], out[i][1]);
        i += 1;
    }
}

/// R∘ (NF7) with the new edge `(c, r, d)` second: compose the edges into
/// `c` along roles `r0` with a chain `r0 ∘ r ⊑ T` with it. The roles and
/// each role's parents are copied first, because the firing adds edges.
pub fn core_edge_nf7_in<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    r: u32,
    d: u32,
) {
    let roles = links.in_roles_vec(c);
    let mut i = 0;
    while i < roles.len() {
        let r0 = roles[i];
        if !rules.nf7_sups(r0, r).is_empty() {
            let ps = links.parents_vec(c, r0);
            let mut j = 0;
            while j < ps.len() {
                core_fire_nf7(rules, labels, links, ps[j], r0, r, d);
                j += 1;
            }
        }
        i += 1;
    }
}

/// Role hierarchy: an R-edge is an S-edge for every super-role S.
pub fn core_edge_lift<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    r: u32,
    d: u32,
) {
    let sups = rules.role_supers(r);
    let mut i = 0;
    while i < sups.len() {
        if sups[i] != r {
            core_add_edge(labels, links, c, sups[i], d);
        }
        i += 1;
    }
}

/// The Edge arm: the edge `(c, r, d)` was added.
pub fn core_process_edge<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
    c: u32,
    r: u32,
    d: u32,
) {
    if rules.has_nf4() {
        core_edge_nf4(labels, links, c, r, d);
    }
    core_edge_bottom(labels, c, d);
    if rules.has_nf7() {
        core_edge_nf7_out(rules, labels, links, c, r, d);
        core_edge_nf7_in(rules, labels, links, c, r, d);
    }
    core_edge_lift(rules, labels, links, c, r, d);
}

/// R₀ (Init), the start of `elcomplete::init_state`: `C ⊑ C` and `C ⊑ ⊤`
/// for every context `C` of `contexts` except `⊥`.
pub fn core_seed_labels<L: CoreLabels>(labels: &mut L, contexts: &[u32]) {
    let mut i = 0;
    while i < contexts.len() {
        let c = contexts[i];
        if c != CORE_BOTTOM {
            labels.add_sub(c, c);
            labels.add_sub(c, CORE_TOP);
        }
        i += 1;
    }
}

/// The self-edges of the reflexive roles (`elcomplete::seed_reflexive_edges`):
/// `(C, R, C)` for every context `C` except `⊥` and every role `R` of `roles`.
pub fn core_seed_reflexive<L: CoreLabels, K: CoreLinks>(
    labels: &mut L,
    links: &mut K,
    contexts: &[u32],
    roles: &[u32],
) {
    let mut i = 0;
    while i < contexts.len() {
        let c = contexts[i];
        if c != CORE_BOTTOM {
            let mut j = 0;
            while j < roles.len() {
                core_add_edge(labels, links, c, roles[j], c);
                j += 1;
            }
        }
        i += 1;
    }
}

/// Run the worklist to empty.
pub fn core_saturate<R: CoreRules, L: CoreLabels, K: CoreLinks>(
    rules: &R,
    labels: &mut L,
    links: &mut K,
) {
    loop {
        match labels.pop() {
            None => break,
            Some(CoreItem::Sub(c, d)) => core_process_sub(rules, labels, links, c, d),
            Some(CoreItem::Edge(c, r, d)) => core_process_edge(rules, labels, links, c, r, d),
        }
    }
}
