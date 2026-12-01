//! The rule rounds of the sparse-Horn reader (`orchestrate/flat_nf1.rs`,
//! `classify_sparse_horn_reader`), in the Rust subset that Charon and Aeneas
//! translate to Lean.
//!
//! One round computes, from the current class graph, the new edges:
//!
//! * conjunctive rules `B1 ⊓ … ⊓ Bn ⊑ H`: every class reaching every `Bi`
//!   and not `H` gets the edge to `H`; a headless rule (disjointness) whose
//!   body some class reaches makes the round report a clash;
//! * existential-left rules `∃r.F ⊑ H`: every class with an `r`-successor
//!   below `F` (an existential edge `s ⊑ ∃r.f`, `x ⊑* s`, `f ⊑* F`; for a
//!   transitive `r` also through chains of such edges) and not reaching `H`;
//! * mixed definitions `H ≡ N1 ⊓ … ⊓ ∃r1.F1 ⊓ …` (the `⊑` half is already in
//!   the graph and the existential edges): classes meeting every operand.
//!
//! [`sh_saturate`] repeats rounds until one adds nothing (answer `true`) or
//! one clashes (`false`). The Lean proof (`lean-aeneas/FlatCore/Sparse*.lean`)
//! is about the Aeneas translation of THIS file and assumes only the
//! contract of [`SparseGraph`]. Keep this file inside the translatable
//! subset: no closures, no iterators, no `Vec::pop`, plain `while` loops.

use crate::flatcore::{flat_buf_put, flat_push_succ, FlatGraph};

/// A named conjunctive rule `body ⊑ head` (`None`: `⊑ ⊥`).
pub struct SparseHornRule {
    pub body: Vec<u32>,
    pub head: Option<u32>,
}

/// An existential edge `sub ⊑ ∃role.filler`.
#[derive(Clone, Copy)]
pub struct SparseExistential {
    pub sub: u32,
    pub role: u32,
    pub filler: u32,
}

/// An existential-left rule `∃role.filler ⊑ head`.
#[derive(Clone, Copy)]
pub struct SparseExistentialRule {
    pub role: u32,
    pub filler: u32,
    pub head: u32,
}

/// The `⊒` half of a mixed definition `head ≡ ⊓ named ⊓ ⊓ ∃role.filler`.
pub struct SparseMixedRule {
    pub named: Vec<u32>,
    pub existential: Vec<(u32, u32)>,
    pub head: u32,
}

/// The class graph on `0..n`, edge set `E`. Contract: `pred(v)` lists
/// exactly the `u` with `(u, v) ∈ E`, all below `n`; `commit(adds)` turns
/// `E` into `E ∪ adds` (it may reorder, deduplicate and clear `adds`).
pub trait SparseGraph {
    fn pred(&self, v: u32) -> &[u32];
    fn commit(&mut self, adds: &mut Vec<(u32, u32)>);
}

/// The reversed graph of a [`SparseGraph`], for the downward searches.
pub struct Preds<'a, G> {
    pub g: &'a G,
}

impl<'a, G: SparseGraph> FlatGraph for Preds<'a, G> {
    #[inline]
    fn succ(&self, v: u32) -> &[u32] {
        self.g.pred(v)
    }
}

/// Set every entry of `t` to `b`.
pub fn sh_fill(t: &mut [bool], b: bool) {
    let mut i = 0;
    while i < t.len() {
        t[i] = b;
        i += 1;
    }
}

/// `a[i] := a[i] && b[i]` (same lengths).
pub fn sh_and(a: &mut [bool], b: &[bool]) {
    let mut i = 0;
    while i < a.len() {
        a[i] = a[i] & b[i];
        i += 1;
    }
}

/// Whether `x` is in the list `l`.
pub fn sh_mem(l: &[u32], x: u32) -> bool {
    let mut i = 0;
    while i < l.len() {
        if l[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// Depth-first closure: pop `stack[..sp]`, skip marked, mark, push the
/// successors in `g`. Afterwards the marks are the old marks plus everything
/// reachable in `g` from the start stack (when the old marks were closed).
pub fn sh_close<F: FlatGraph>(g: &F, found: &mut [bool], stack: &mut Vec<u32>, sp: usize) {
    let mut sp = sp;
    while sp > 0 {
        sp -= 1;
        let v = stack[sp];
        if !found[v as usize] {
            found[v as usize] = true;
            sp = flat_push_succ(g, v, stack, sp);
        }
    }
}

/// `t[x]` := `x` reaches `target` in the graph (`g` is the reversed graph).
pub fn sh_reach_to<F: FlatGraph>(g: &F, target: u32, t: &mut [bool], stack: &mut Vec<u32>) {
    sh_fill(t, false);
    flat_buf_put(stack, 0, target);
    sh_close(g, t, stack, 1);
}

/// Push the subjects of the `role` edges whose filler is marked in `fill`
/// and (when `fresh`) whose subject is not marked in `t`; returns the depth.
pub fn sh_seed(
    ex: &[SparseExistential],
    role: u32,
    fill: &[bool],
    t: &[bool],
    fresh: bool,
    stack: &mut Vec<u32>,
) -> usize {
    let mut i = 0;
    let mut sp = 0;
    while i < ex.len() {
        let e = ex[i];
        if e.role == role && fill[e.filler as usize] && !(fresh && t[e.sub as usize]) {
            flat_buf_put(stack, sp, e.sub);
            sp += 1;
        }
        i += 1;
    }
    sp
}

/// `t[x]` := `x` has a `role`-successor below `filler` (`ft` is scratch).
pub fn sh_has_target<F: FlatGraph>(
    g: &F,
    ex: &[SparseExistential],
    trans: &[u32],
    role: u32,
    filler: u32,
    t: &mut [bool],
    ft: &mut [bool],
    stack: &mut Vec<u32>,
) {
    sh_reach_to(g, filler, ft, stack);
    sh_fill(t, false);
    let sp = sh_seed(ex, role, ft, t, false, stack);
    sh_close(g, t, stack, sp);
    if sh_mem(trans, role) {
        let mut more = true;
        while more {
            let sp = sh_seed(ex, role, t, t, true, stack);
            if sp == 0 {
                more = false;
            } else {
                sh_close(g, t, stack, sp);
            }
        }
    }
}

/// Append `(x, head)` for every `x` with `common[x]` and not `reach[x]`.
pub fn sh_emit(common: &[bool], reach: &[bool], head: u32, adds: &mut Vec<(u32, u32)>) {
    let mut x = 0;
    while x < common.len() {
        if common[x] && !reach[x] {
            adds.push((x as u32, head));
        }
        x += 1;
    }
}

/// Whether some entry of `t` is set.
pub fn sh_any(t: &[bool]) -> bool {
    let mut i = 0;
    while i < t.len() {
        if t[i] {
            return true;
        }
        i += 1;
    }
    false
}

/// `common[x]` := `x` reaches every class of `body` (`tmp` is scratch).
pub fn sh_reach_all<F: FlatGraph>(
    g: &F,
    body: &[u32],
    common: &mut [bool],
    tmp: &mut [bool],
    stack: &mut Vec<u32>,
) {
    let mut i = 0;
    if body.len() == 0 {
        sh_fill(common, true);
    } else {
        sh_reach_to(g, body[0], common, stack);
        i = 1;
    }
    while i < body.len() {
        sh_reach_to(g, body[i], tmp, stack);
        sh_and(common, tmp);
        i += 1;
    }
}

/// The conjunctive rules of one round; `false` on a clash.
pub fn sh_round_horn<F: FlatGraph>(
    g: &F,
    horn: &[SparseHornRule],
    common: &mut [bool],
    tmp: &mut [bool],
    stack: &mut Vec<u32>,
    adds: &mut Vec<(u32, u32)>,
) -> bool {
    let mut i = 0;
    while i < horn.len() {
        let rule = &horn[i];
        sh_reach_all(g, &rule.body, common, tmp, stack);
        match rule.head {
            None => {
                if sh_any(common) {
                    return false;
                }
            }
            Some(head) => {
                sh_reach_to(g, head, tmp, stack);
                sh_emit(common, tmp, head, adds);
            }
        }
        i += 1;
    }
    true
}

/// The existential-left rules of one round.
pub fn sh_round_exr<F: FlatGraph>(
    g: &F,
    ex: &[SparseExistential],
    trans: &[u32],
    exr: &[SparseExistentialRule],
    common: &mut [bool],
    tmp: &mut [bool],
    stack: &mut Vec<u32>,
    adds: &mut Vec<(u32, u32)>,
) {
    let mut i = 0;
    while i < exr.len() {
        let rule = exr[i];
        sh_has_target(g, ex, trans, rule.role, rule.filler, common, tmp, stack);
        sh_reach_to(g, rule.head, tmp, stack);
        sh_emit(common, tmp, rule.head, adds);
        i += 1;
    }
}

/// `common[x] &&=` `x` has a successor for every existential operand.
pub fn sh_mixed_ex<F: FlatGraph>(
    g: &F,
    ex: &[SparseExistential],
    trans: &[u32],
    ops: &[(u32, u32)],
    common: &mut [bool],
    tmp: &mut [bool],
    ft: &mut [bool],
    stack: &mut Vec<u32>,
) {
    let mut j = 0;
    while j < ops.len() {
        let (role, filler) = ops[j];
        sh_has_target(g, ex, trans, role, filler, tmp, ft, stack);
        sh_and(common, tmp);
        j += 1;
    }
}

/// The mixed definitions of one round.
pub fn sh_round_mixed<F: FlatGraph>(
    g: &F,
    ex: &[SparseExistential],
    trans: &[u32],
    mixed: &[SparseMixedRule],
    common: &mut [bool],
    tmp: &mut [bool],
    ft: &mut [bool],
    stack: &mut Vec<u32>,
    adds: &mut Vec<(u32, u32)>,
) {
    let mut i = 0;
    while i < mixed.len() {
        let rule = &mixed[i];
        sh_reach_all(g, &rule.named, common, tmp, stack);
        sh_mixed_ex(g, ex, trans, &rule.existential, common, tmp, ft, stack);
        sh_reach_to(g, rule.head, tmp, stack);
        sh_emit(common, tmp, rule.head, adds);
        i += 1;
    }
}

/// One round on the reversed graph `g`: append the new edges to `adds`;
/// `false` on a clash. The three tables have length `n`.
pub fn sh_round<F: FlatGraph>(
    g: &F,
    ex: &[SparseExistential],
    trans: &[u32],
    horn: &[SparseHornRule],
    exr: &[SparseExistentialRule],
    mixed: &[SparseMixedRule],
    common: &mut [bool],
    tmp: &mut [bool],
    ft: &mut [bool],
    stack: &mut Vec<u32>,
    adds: &mut Vec<(u32, u32)>,
) -> bool {
    if !sh_round_horn(g, horn, common, tmp, stack, adds) {
        return false;
    }
    sh_round_exr(g, ex, trans, exr, common, tmp, stack, adds);
    sh_round_mixed(g, ex, trans, mixed, common, tmp, ft, stack, adds);
    true
}

/// Rounds until one adds nothing (`true`) or one clashes (`false`).
pub fn sh_saturate<G: SparseGraph>(
    g: &mut G,
    ex: &[SparseExistential],
    trans: &[u32],
    horn: &[SparseHornRule],
    exr: &[SparseExistentialRule],
    mixed: &[SparseMixedRule],
    common: &mut [bool],
    tmp: &mut [bool],
    ft: &mut [bool],
    stack: &mut Vec<u32>,
) -> bool {
    let mut adds: Vec<(u32, u32)> = Vec::new();
    loop {
        let ok = sh_round(
            &Preds { g: &*g },
            ex,
            trans,
            horn,
            exr,
            mixed,
            common,
            tmp,
            ft,
            stack,
            &mut adds,
        );
        if !ok {
            return false;
        }
        if adds.len() == 0 {
            return true;
        }
        g.commit(&mut adds);
    }
}

/// Whether every class of `l` is marked in `t`.
pub fn sh_all_marked(t: &[bool], l: &[u32]) -> bool {
    let mut i = 0;
    while i < l.len() {
        if !t[l[i] as usize] {
            return false;
        }
        i += 1;
    }
    true
}

/// Push `head` at depth `k` when `body` is marked in `t` and `head` is not;
/// returns the new depth.
pub fn sh_type_push(t: &[bool], body: &[u32], head: u32, stack: &mut Vec<u32>, k: usize) -> usize {
    if !t[head as usize] && sh_all_marked(t, body) {
        flat_buf_put(stack, k, head);
        k + 1
    } else {
        k
    }
}

/// One conjunctive rule of the typing scan (`sh_type_heads`).
pub fn sh_type_horn(t: &[bool], rule: &SparseHornRule, stack: &mut Vec<u32>, k: usize) -> usize {
    match rule.head {
        None => k,
        Some(head) => sh_type_push(t, &rule.body, head, stack, k),
    }
}

/// One mixed rule of the typing scan (only those without existential operands).
pub fn sh_type_mixed(t: &[bool], rule: &SparseMixedRule, stack: &mut Vec<u32>, k: usize) -> usize {
    if rule.existential.len() == 0 {
        sh_type_push(t, &rule.named, rule.head, stack, k)
    } else {
        k
    }
}

/// ABox typing, one scan: push onto `stack[0..]` the head of every
/// conjunctive rule with a head and of every mixed rule without existential
/// operands whose body is marked in `t` and whose head is not; returns the
/// depth.
pub fn sh_type_heads(
    t: &[bool],
    horn: &[SparseHornRule],
    mixed: &[SparseMixedRule],
    stack: &mut Vec<u32>,
) -> usize {
    let mut k = 0;
    let mut i = 0;
    while i < horn.len() {
        k = sh_type_horn(t, &horn[i], stack, k);
        i += 1;
    }
    let mut j = 0;
    while j < mixed.len() {
        k = sh_type_mixed(t, &mixed[j], stack, k);
        j += 1;
    }
    k
}

/// Whether a headless conjunctive rule (disjointness) has its body marked.
pub fn sh_type_clash(t: &[bool], horn: &[SparseHornRule]) -> bool {
    let mut i = 0;
    while i < horn.len() {
        let rule = &horn[i];
        match rule.head {
            None => {
                if sh_all_marked(t, &rule.body) {
                    return true;
                }
            }
            Some(_) => {}
        }
        i += 1;
    }
    false
}

/// ABox typing of one individual: from the asserted classes `stack[..sp]`
/// and a table `t` without marks, close `t` under the (forward) graph `g`,
/// the conjunctive rules with a head and the mixed rules without existential
/// operands; `false` when a headless rule fires on the closed type.
pub fn sh_type<F: FlatGraph>(
    g: &F,
    horn: &[SparseHornRule],
    mixed: &[SparseMixedRule],
    t: &mut [bool],
    stack: &mut Vec<u32>,
    sp: usize,
) -> bool {
    sh_close(g, t, stack, sp);
    let mut k = sh_type_heads(t, horn, mixed, stack);
    while k > 0 {
        sh_close(g, t, stack, k);
        k = sh_type_heads(t, horn, mixed, stack);
    }
    !sh_type_clash(t, horn)
}
