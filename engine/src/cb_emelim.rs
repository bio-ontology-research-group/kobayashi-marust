//! Model-equivalent complementary-definer elimination for the CB reasoner.
//!
//! When the normaliser introduces a universal (`Q ≡ ∀r.D`) or at-most
//! (`Q ≡ ≤n r.F`) definer, it emits a fresh complement definer `NQ` together
//! with the excluded-middle pair:
//!   `→ Q(x) ∨ NQ(x)`   and   `Q(x) ∧ NQ(x) → ⊥`,
//! plus the Skolem-witness clauses `NQ(x) → r(x, f(x))`, `NQ(x) → ND(f(x))`
//! (and `NQ(x) ∧ f_i(x) ≈ f_j(x) → ⊥` for `AtMost`).
//!
//! In the CB context calculus, both `Q(x)` and `NQ(x)` are central atoms on
//! `x`, so `Q(x)` is maximal in `→ Q(x) ∨ NQ(x)`. Consequently `Q(x) ∧ r(x, y)
//! → D(y)` fires spuriously on every `r`-edge in every context, multiplying
//! all 2^k excluded-middle subsets against union/cardinality clauses.
//!
//! Because `→ Q(x) ∨ NQ(x)` and `Q(x) ∧ NQ(x) → ⊥` force `NQ^I = Δ^I \ Q^I`
//! in every model `I`, substituting `¬Q` for `NQ` (moving `NQ(t)` from body to
//! head as `Q(t)` and from head to body as `Q(t)`) and dropping the two
//! defining clauses is model-preserving (sound and complete for satisfiability
//! and every named subsumption). After eliminating `NQ`, `NQ(x) → r(x, f(x))`
//! becomes `→ Q(x) ∨ r(x, f(x))`, where `f(x) > x` in the CB term order, so
//! `Q(x)` is no longer maximal and only fires when actually derived.
//!
//! Safety invariants enforced before eliminating any definer `E` (replacing `E`
//! by `¬K`):
//! 1. `E` must be a pure normaliser definer `Q_<digits>` (never a named class,
//!    nominal, datatype, inverse, or reserved symbol).
//! 2. No clause mentioning `E` may contain an individual (`Ind`) or `Aux` term.
//! 3. Every occurrence of `E(t)` in any non-defining clause must have `t = x`
//!    or a neighbour variable already guarded by a body role with `x` (never a
//!    `Fun` term, so no `Fun` term ever moves into a clause body).
//! 4. `E` must never occur in the body of a role-bearing clause (`E(x) ∧ r(x,y)
//!    → ...`), so eliminating `E` never strips a universal/at-most guard.
//! 5. `E` may occur in at most one non-`Fun` clause body (all `Forall`/`AtMost`
//!    Skolem-emitters have 0 non-`Fun` body clauses), preventing disjunctive
//!    clause blowup.
//! 6. Orientation strictly prefers eliminating a Skolem-emitter side over a
//!    non-Skolem-emitter side (fixing the lexicographic bug in the opt-in
//!    frontend pass where `"Q_8" > "Q_10"` eliminated `Q_8` instead of `Q_10`).
//! 7. Skipped in Lean-certified, proof-trace, live-state, and model-export
//!    modes, and whenever `KM_NO_CB_EMELIM` is set.
//!
//! Library-API caveat: `is_pure_q_definer` identifies internal definers by the
//! naming pattern `Q_<digits>`. Valid OWL 2 DL class IRIs always contain a URI
//! scheme (`:`) and can never match this pattern, but a direct Rust library
//! caller hand-crafting raw `JClause`s with concept names such as `"Q_10"`
//! should set `KM_NO_CB_EMELIM=1` if those symbols must remain queryable in
//! `Reasoner::new`.

use std::collections::{BTreeMap, BTreeSet};

use crate::json_io::{JAtom, JClause, JTerm};

fn disabled_by_env() -> bool {
    std::env::var_os("KM_NO_CB_EMELIM").is_some()
        || std::env::var_os("KM_CB_LEAN_REQUIRED").is_some()
        || std::env::var_os("KM_CB_CBALG_CHECKER").is_some()
        || std::env::var_os("KM_CB_LIVE_STATE").is_some()
        || std::env::var_os("KM_CB_HISTORY").is_some()
        || std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some()
}

/// Matches internal frontend definers `Q_<digits>`.
///
/// Note for direct Rust library callers: valid OWL 2 DL IRIs always contain `:`
/// and never match this predicate, whereas synthetic raw `JClause` symbols
/// named `Q_<digits>` are treated as internal definers eligible for elimination
/// unless `KM_NO_CB_EMELIM=1` is set.
fn is_pure_q_definer(name: &str) -> bool {
    name.starts_with("Q_")
        && name.len() > 2
        && name.as_bytes()[2..].iter().all(|b| b.is_ascii_digit())
}

fn is_var_x(t: &JTerm) -> bool {
    matches!(t, JTerm::Var { name } if name == "x")
}

fn term_has_ind_or_aux(t: &JTerm) -> bool {
    match t {
        JTerm::Ind { .. } | JTerm::Aux { .. } => true,
        JTerm::Fun { arg, .. } => term_has_ind_or_aux(arg),
        JTerm::Var { .. } => false,
    }
}

fn term_has_fun(t: &JTerm) -> bool {
    match t {
        JTerm::Fun { .. } => true,
        JTerm::Var { .. } | JTerm::Ind { .. } | JTerm::Aux { .. } => false,
    }
}

fn atom_has_ind_or_aux(a: &JAtom) -> bool {
    match a {
        JAtom::Concept { term, .. } => term_has_ind_or_aux(term),
        JAtom::Role { source, target, .. } => {
            term_has_ind_or_aux(source) || term_has_ind_or_aux(target)
        }
        JAtom::Eq { left, right } => term_has_ind_or_aux(left) || term_has_ind_or_aux(right),
    }
}

fn atom_has_fun(a: &JAtom) -> bool {
    match a {
        JAtom::Concept { term, .. } => term_has_fun(term),
        JAtom::Role { source, target, .. } => term_has_fun(source) || term_has_fun(target),
        JAtom::Eq { left, right } => term_has_fun(left) || term_has_fun(right),
    }
}

fn clause_has_ind_or_aux(c: &JClause) -> bool {
    c.body.iter().chain(&c.head).any(atom_has_ind_or_aux)
}

fn clause_has_fun(c: &JClause) -> bool {
    c.body.iter().chain(&c.head).any(atom_has_fun)
}

fn body_guards_var(body: &[JAtom], var: &str) -> bool {
    if var == "x" {
        return true;
    }
    body.iter().any(|a| match a {
        JAtom::Role { source, target, .. } => {
            (is_var_x(source) && matches!(target, JTerm::Var { name } if name == var))
                || (is_var_x(target) && matches!(source, JTerm::Var { name } if name == var))
        }
        _ => false,
    })
}

/// Match `→ A(x) ∨ B(x)` or `A(x) ∧ B(x) → ⊥` with `A != B`, returning sorted `(A, B)`.
fn two_x_concepts(atoms: &[JAtom]) -> Option<(&str, &str)> {
    let [JAtom::Concept { concept: a, term: ta }, JAtom::Concept { concept: b, term: tb }] = atoms
    else {
        return None;
    };
    if !is_var_x(ta) || !is_var_x(tb) || a == b {
        return None;
    }
    if a <= b {
        Some((a.as_str(), b.as_str()))
    } else {
        Some((b.as_str(), a.as_str()))
    }
}

#[derive(Clone, Copy, Debug)]
struct ElimStats {
    fun_body_clauses: usize,
    non_fun_body_clauses: usize,
    total_uses: usize,
}

fn assess_candidate(cand: &str, partner: &str, clauses: &[JClause]) -> Option<ElimStats> {
    if !is_pure_q_definer(cand) {
        return None;
    }
    let def_pair = if cand <= partner {
        (cand, partner)
    } else {
        (partner, cand)
    };
    let mut fun_body_clauses = 0usize;
    let mut non_fun_body_clauses = 0usize;
    let mut total_uses = 0usize;

    for c in clauses {
        if c.body.is_empty() && two_x_concepts(&c.head) == Some(def_pair) {
            continue;
        }
        if c.head.is_empty() && two_x_concepts(&c.body) == Some(def_pair) {
            continue;
        }
        let in_body = c
            .body
            .iter()
            .any(|a| matches!(a, JAtom::Concept { concept, .. } if concept == cand));
        let in_head = c
            .head
            .iter()
            .any(|a| matches!(a, JAtom::Concept { concept, .. } if concept == cand));
        if !in_body && !in_head {
            continue;
        }
        if clause_has_ind_or_aux(c) {
            return None;
        }
        // Check every occurrence of `cand` in head (will move to body).
        for a in &c.head {
            if let JAtom::Concept { concept, term } = a {
                if concept == cand {
                    total_uses += 1;
                    match term {
                        JTerm::Var { name } if body_guards_var(&c.body, name) => {}
                        _ => return None,
                    }
                }
            }
        }
        // Check every occurrence of `cand` in body (will move to head).
        if in_body {
            let body_has_role = c.body.iter().any(|a| matches!(a, JAtom::Role { .. }));
            if body_has_role {
                return None;
            }
            for a in &c.body {
                if let JAtom::Concept { concept, term } = a {
                    if concept == cand {
                        total_uses += 1;
                        match term {
                            JTerm::Var { name } if body_guards_var(&c.body, name) => {}
                            _ => return None,
                        }
                    }
                }
            }
            if clause_has_fun(c) {
                fun_body_clauses += 1;
            } else {
                non_fun_body_clauses += 1;
                if non_fun_body_clauses > 1 {
                    return None;
                }
            }
        }
    }
    Some(ElimStats {
        fun_body_clauses,
        non_fun_body_clauses,
        total_uses,
    })
}

/// Quick check used by `RetainedCbReasoner::add_clauses` to see if newly added
/// clauses could form a new complementary-definer pair.
pub fn has_candidate(clauses: &[JClause]) -> bool {
    if disabled_by_env() {
        return false;
    }
    clauses.iter().any(|c| {
        (c.body.is_empty() && two_x_concepts(&c.head).is_some())
            || (c.head.is_empty() && two_x_concepts(&c.body).is_some())
    })
}

/// Eliminate eligible complementary `Q_<digits>` definers from `input`.
/// Returns `None` when disabled or when no definer qualifies.
pub fn prepare(input: &[JClause]) -> Option<Vec<JClause>> {
    if disabled_by_env() {
        return None;
    }
    let mut em: BTreeSet<(&str, &str)> = BTreeSet::new();
    let mut dj: BTreeSet<(&str, &str)> = BTreeSet::new();
    for c in input {
        if c.body.is_empty() {
            if let Some(p) = two_x_concepts(&c.head) {
                em.insert(p);
            }
        }
        if c.head.is_empty() {
            if let Some(p) = two_x_concepts(&c.body) {
                dj.insert(p);
            }
        }
    }
    let pairs: Vec<(&str, &str)> = em.intersection(&dj).copied().collect();
    if pairs.is_empty() {
        return None;
    }

    // Build a chain-free substitution `elim -> keep` (deterministic order).
    let mut sub: BTreeMap<&str, &str> = BTreeMap::new();
    let mut used: BTreeSet<&str> = BTreeSet::new();
    let mut elim_pairs: BTreeSet<(&str, &str)> = BTreeSet::new();
    for (a, b) in pairs {
        if used.contains(a) || used.contains(b) {
            continue;
        }
        let sa = assess_candidate(a, b, input);
        let sb = assess_candidate(b, a, input);
        let chosen = match (sa, sb) {
            (Some(xa), Some(xb)) => {
                // Strongly prefer eliminating the Skolem-emitter side (`fun_body_clauses > 0`).
                let key_a = (
                    usize::from(xa.fun_body_clauses == 0),
                    xa.non_fun_body_clauses,
                    xa.total_uses,
                );
                let key_b = (
                    usize::from(xb.fun_body_clauses == 0),
                    xb.non_fun_body_clauses,
                    xb.total_uses,
                );
                if key_b < key_a {
                    Some((b, a))
                } else {
                    Some((a, b))
                }
            }
            (Some(_), None) => Some((a, b)),
            (None, Some(_)) => Some((b, a)),
            (None, None) => None,
        };
        if let Some((elim, keep)) = chosen {
            sub.insert(elim, keep);
            used.insert(elim);
            used.insert(keep);
            elim_pairs.insert((a, b));
        }
    }
    if sub.is_empty() {
        return None;
    }

    let mut out: Vec<JClause> = Vec::with_capacity(input.len());
    for c in input {
        if c.body.is_empty() {
            if let Some(p) = two_x_concepts(&c.head) {
                if elim_pairs.contains(&p) {
                    continue;
                }
            }
        }
        if c.head.is_empty() {
            if let Some(p) = two_x_concepts(&c.body) {
                if elim_pairs.contains(&p) {
                    continue;
                }
            }
        }
        let mut nb: Vec<JAtom> = Vec::with_capacity(c.body.len());
        let mut nh: Vec<JAtom> = Vec::with_capacity(c.head.len());
        let mut modified = false;
        for a in &c.body {
            match a {
                JAtom::Concept { concept, term } if sub.contains_key(concept.as_str()) => {
                    modified = true;
                    let keep = sub[concept.as_str()].to_string();
                    let moved = JAtom::Concept {
                        concept: keep,
                        term: term.clone(),
                    };
                    if !nh.contains(&moved) {
                        nh.push(moved);
                    }
                }
                other => {
                    if !nb.contains(other) {
                        nb.push(other.clone());
                    }
                }
            }
        }
        for a in &c.head {
            match a {
                JAtom::Concept { concept, term } if sub.contains_key(concept.as_str()) => {
                    modified = true;
                    let keep = sub[concept.as_str()].to_string();
                    let moved = JAtom::Concept {
                        concept: keep,
                        term: term.clone(),
                    };
                    if !nb.contains(&moved) {
                        nb.push(moved);
                    }
                }
                other => {
                    if !nh.contains(other) {
                        nh.push(other.clone());
                    }
                }
            }
        }
        // Only drop propositional tautologies created by substitution; never
        // drop untouched `C(x) → C(x)` declared-class anchor clauses!
        if modified
            && nb.iter().any(|a| nh.contains(a))
            && !(nb.len() == 1 && nh.len() == 1 && nb[0] == nh[0])
        {
            continue;
        }
        out.push(JClause { body: nb, head: nh });
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn var(name: &str) -> JTerm {
        JTerm::Var { name: name.to_string() }
    }
    fn fun(f: &str) -> JTerm {
        JTerm::Fun {
            function: f.to_string(),
            arg: Box::new(var("x")),
        }
    }
    fn c(name: &str, term: JTerm) -> JAtom {
        JAtom::Concept {
            concept: name.to_string(),
            term,
        }
    }
    fn r(role: &str, s: JTerm, t: JTerm) -> JAtom {
        JAtom::Role {
            role: role.to_string(),
            source: s,
            target: t,
        }
    }
    fn jc(body: Vec<JAtom>, head: Vec<JAtom>) -> JClause {
        JClause { body, head }
    }

    #[test]
    fn eliminates_skolem_side_even_when_lexicographically_smaller() {
        let _test_env = crate::test_env::read();
        // Exact `Q_8` vs `Q_10` orientation from `five.ofn` (`"Q_10" < "Q_8"`!).
        let clauses = vec![
            jc(vec![], vec![c("Q_8", var("x")), c("Q_10", var("x"))]),
            jc(vec![c("Q_8", var("x")), c("Q_10", var("x"))], vec![]),
            jc(vec![c("Q_8", var("x")), r("hasTopping", var("x"), var("y"))], vec![c("Q_9", var("y"))]),
            jc(vec![c("Q_10", var("x"))], vec![r("hasTopping", var("x"), fun("f_Q_10"))]),
            jc(vec![c("Q_10", var("x"))], vec![c("Q_11", fun("f_Q_10"))]),
            jc(vec![c("Pizza", var("x")), c("Q_8", var("x"))], vec![c("Veg", var("x"))]),
        ];
        let out = prepare(&clauses).expect("should eliminate Q_10");
        // `Q_10` must be gone; `Q_8` must survive and stay in the role-guarded body!
        for cl in &out {
            for a in cl.body.iter().chain(&cl.head) {
                if let JAtom::Concept { concept, .. } = a {
                    assert_ne!(concept, "Q_10", "Q_10 should be eliminated");
                }
            }
        }
        assert!(out.contains(&jc(
            vec![c("Q_8", var("x")), r("hasTopping", var("x"), var("y"))],
            vec![c("Q_9", var("y"))]
        )));
        assert!(out.contains(&jc(
            vec![],
            vec![c("Q_8", var("x")), r("hasTopping", var("x"), fun("f_Q_10"))]
        )));
    }

    #[test]
    fn refuses_to_move_fun_term_into_body() {
        let _test_env = crate::test_env::read();
        // `Q_9` appears on `f(x)` in a head -> MUST NOT be eliminated into a body!
        let clauses = vec![
            jc(vec![], vec![c("VegTopping", var("x")), c("Q_9", var("x"))]),
            jc(vec![c("VegTopping", var("x")), c("Q_9", var("x"))], vec![]),
            jc(vec![c("Q_10", var("x"))], vec![c("Q_9", fun("f_1"))]),
        ];
        assert!(prepare(&clauses).is_none());
    }
}
