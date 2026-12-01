//! Dropping inequation clauses on the nominal ground route.
//!
//! KM writes `A ⊑ ≥ n r.C` as `n` Skolem successors and, for every pair
//! `i < j`, the clause `Q(x) ∧ f_i(x) ≈ f_j(x) → ⊥` (a head inequation
//! `f_i(x) ≉ f_j(x)`). The ground context of the Lean model has no equality.
//! The Lean proof (`lean/ContextCalculus/CBAlg/AtLeastGround.lean`, theorems
//! `consistentAE_iff`, `entailsAE_iff`, `km_atl_abox_run_*`) shows that such
//! clauses can be left out without changing consistency or any subsumption,
//! with or without ground facts, as long as no clause has a head equation and
//! every body equation is between two different Skolem terms over `x`
//! (`NeOnly`): copy every element once per Skolem function, so that the
//! values of different Skolem functions are never equal (`cpI`).
//!
//! The pass applies on the `nominals` route (`KM_NOMINALS`) only, where the
//! engine runs the ground context, and only when the input meets `NeOnly`
//! (Lean `dropNe`: the clauses with a body equation are removed, every other
//! clause is kept as it is). Every other input is returned unchanged.
//! The DL8 clauses `N(x) → x ≈ o` are left out as well when the clause set
//! meets the shrink condition of `NomShrink.lean` (`SafeC`, `SafeF`): every
//! head occurrence of a nominal name is DL7 `→ N(o)` at its own individual
//! or one of KM's definer shapes for a negative occurrence (`∃r.{o}` on the
//! left: `Q(x) → r(x, f(x))`, `Q(x) → N(f(x))`, `N(y) ∧ r(x, y) → Q(x)`;
//! `C ⊓ {o}` on the left: `Q(x) → N(x)`, `C(x) ∧ N(x) → Q(x)`), so
//! at-least restrictions with such nominals are covered too. A fact
//! `→ N(a)` at another individual (`{o}(a)`) blocks it: the check of
//! 273d63b5 let it through and lost the inconsistency of
//! `tools/cb_differential/s36_probes/p1.ofn`.
//! `KM_NO_INEQDROP=1` switches it off; `KM_DIAG_INEQDROP=1` reports what it
//! did.

use crate::json_io::{JAtom, JClause, JTerm};

/// Why the pass left the input unchanged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Skip {
    Disabled,
    NotGround,
    NoInequation,
    HeadEquation,
    OtherEquation,
}

fn skolem_over_x(t: &JTerm) -> Option<&str> {
    match t {
        JTerm::Fun { function, arg } => match arg.as_ref() {
            JTerm::Var { name } if name == "x" => Some(function),
            _ => None,
        },
        _ => None,
    }
}

/// A body equation between two different Skolem terms over `x`.
fn skolem_inequation(a: &JAtom) -> bool {
    match a {
        JAtom::Eq { left, right } => match (skolem_over_x(left), skolem_over_x(right)) {
            (Some(f), Some(g)) => f != g,
            _ => false,
        },
        _ => false,
    }
}

fn has_eq(atoms: &[JAtom]) -> bool {
    atoms.iter().any(|a| matches!(a, JAtom::Eq { .. }))
}

/// The nominal name and individual of a DL8 clause `N(x) → x ≈ o`.
fn dl8_nominal(c: &JClause) -> Option<(&str, &str)> {
    let ([JAtom::Concept { concept, term: JTerm::Var { name } }], [JAtom::Eq { left, right }]) =
        (c.body.as_slice(), c.head.as_slice())
    else {
        return None;
    };
    let o = match (left, right) {
        (l, JTerm::Ind { name: o }) if is_x(l) => o,
        (JTerm::Ind { name: o }, r) if is_x(r) => o,
        _ => return None,
    };
    (name == "x").then_some((concept.as_str(), o.as_str()))
}

/// The shrink data of `lean/ContextCalculus/CBAlg/NomShrink.lean`: pinned
/// names (`pin`: the nominal names of the DL8 clauses and KM's conjunction
/// definers `Q(x) → N(x)` of a nominal), existential definers of a nominal
/// (`exd`: `Q(x) → r(x, f(x))`, `Q(x) → N(f(x))`, `Q ↦ (r, o)`) and their
/// Skolem functions (`skf`: `f ↦ Q`).
#[derive(Default)]
struct Shrink<'a> {
    pin: std::collections::BTreeMap<&'a str, &'a str>,
    exd: std::collections::BTreeMap<&'a str, (&'a str, &'a str)>,
    skf: std::collections::BTreeMap<&'a str, &'a str>,
}

fn is_x(t: &JTerm) -> bool {
    matches!(t, JTerm::Var { name } if name == "x")
}

fn ind_name(t: &JTerm) -> Option<&str> {
    match t {
        JTerm::Ind { name } => Some(name),
        _ => None,
    }
}

fn has_var(t: &JTerm) -> bool {
    match t {
        JTerm::Var { .. } => true,
        JTerm::Fun { arg, .. } => has_var(arg),
        _ => false,
    }
}

fn atom_terms(a: &JAtom) -> Vec<&JTerm> {
    match a {
        JAtom::Concept { term, .. } => vec![term],
        JAtom::Role { source, target, .. } => vec![source, target],
        JAtom::Eq { left, right } => vec![left, right],
    }
}

/// `Q(x) → H` with a single body atom `Q(x)` and a single head atom.
fn unit_definer(c: &JClause) -> Option<(&str, &JAtom)> {
    match (c.body.as_slice(), c.head.as_slice()) {
        ([JAtom::Concept { concept, term }], [h]) if is_x(term) => Some((concept.as_str(), h)),
        _ => None,
    }
}

impl<'a> Shrink<'a> {
    fn shrunk(&self, b: &str) -> bool {
        self.pin.contains_key(b) || self.exd.contains_key(b)
    }

    fn sk_term(&self, t: &JTerm) -> bool {
        matches!(t, JTerm::Fun { function, .. } if self.skf.contains_key(function.as_str()))
    }

    fn no_sk(&self, a: &JAtom) -> bool {
        atom_terms(a).into_iter().all(|t| !self.sk_term(t))
    }

    /// Lean `SafeH`: a head atom of a clause with body `body` that stays true.
    fn safe_head(&self, body: &[JAtom], a: &JAtom, dl7: &std::collections::BTreeSet<(&str, &str)>) -> bool {
        let body_has = |q: &str| {
            body.iter().any(|b| matches!(b, JAtom::Concept { concept, term } if concept == q && is_x(term)))
        };
        // (a) plain
        let plain = self.no_sk(a)
            && match a {
                JAtom::Concept { concept, .. } => !self.shrunk(concept),
                _ => true,
            };
        if plain {
            return true;
        }
        match a {
            JAtom::Concept { concept, term } if is_x(term) => {
                let q = concept.as_str();
                // (b) a pinned name under a body atom pinned to the same individual
                if let Some(o) = self.pin.get(q) {
                    if !self.exd.contains_key(q) {
                        return body.iter().any(|b| matches!(b, JAtom::Concept { concept: p, term }
                            if is_x(term) && self.pin.get(p.as_str()) == Some(o)));
                    }
                    return false;
                }
                // (c) an existential definer under `N(y) ∧ r(x, y)`, `N` pinned to its individual
                if let Some((r, o)) = self.exd.get(q) {
                    return body.iter().any(|b| match b {
                        JAtom::Concept { concept: n, term: y @ JTerm::Var { name } } if name != "x" => {
                            self.pin.get(n.as_str()) == Some(o)
                                && body.iter().any(|b2| matches!(b2, JAtom::Role { role, source, target }
                                    if role == r && is_x(source) && target == y))
                        }
                        _ => false,
                    });
                }
                false
            }
            // (d) the role atom `r(x, f(x))` of a definer, under `Q(x)`
            JAtom::Role { role, source, target: JTerm::Fun { function, arg } } if is_x(source) && is_x(arg) => {
                self.skf.get(function.as_str()).is_some_and(|q| {
                    self.exd.get(q).is_some_and(|(r, _)| r == role) && body_has(q)
                })
            }
            // (e) the nominal atom `N(f(x))` of a definer, under `Q(x)`, with DL7 `N(o)`
            JAtom::Concept { concept: n, term: JTerm::Fun { function, arg } } if is_x(arg) => {
                self.skf.get(function.as_str()).is_some_and(|q| {
                    self.exd.get(q).is_some_and(|(_, o)| {
                        body_has(q)
                            && self.pin.get(n.as_str()) == Some(o)
                            && !self.exd.contains_key(n.as_str())
                            && dl7.contains(&(n.as_str(), *o))
                    })
                })
            }
            _ => false,
        }
    }

    /// Lean `SafeF` for one atom of a ground clause.
    fn safe_fact(&self, a: &JAtom) -> bool {
        if !self.no_sk(a) {
            return false;
        }
        match a {
            JAtom::Concept { concept, term } => {
                !self.shrunk(concept)
                    || (!self.exd.contains_key(concept.as_str())
                        && self.pin.get(concept.as_str()).copied() == ind_name(term))
            }
            _ => true,
        }
    }
}

/// The DL8 clauses that can be left out (Lean `NomShrink`): with the shrink
/// data inferred from KM's definer shapes, every other clause and every
/// ground fact meets `SafeC`/`SafeF`. All or nothing: if some clause fails,
/// no DL8 is left out (and the head equation then blocks the pass).
/// Shrunk names other than nominal names are KM definers (`Q_…`, reserved,
/// so never a published class); a subsumption is read only from a name that
/// is not shrunk (`entailsP_iff`).
fn inert_dl8(clauses: &[JClause]) -> std::collections::BTreeSet<usize> {
    use std::collections::{BTreeMap, BTreeSet};
    let mut sh = Shrink::default();
    let mut bad: BTreeSet<&str> = BTreeSet::new();
    let mut dl8 = Vec::new();
    for (i, c) in clauses.iter().enumerate() {
        if let Some((n, o)) = dl8_nominal(c) {
            dl8.push(i);
            if sh.pin.insert(n, o).is_some_and(|o0| o0 != o) {
                bad.insert(n);
            }
        }
    }
    if dl8.is_empty() {
        return Default::default();
    }
    for n in &bad {
        sh.pin.remove(n);
    }
    let nominals: BTreeMap<&str, &str> = sh.pin.clone();
    // Existential definers `Q(x) → N(f(x))` with `Q(x) → r(x, f(x))`.
    let mut exd_bad: BTreeSet<&str> = BTreeSet::new();
    let mut skf_bad: BTreeSet<&str> = BTreeSet::new();
    let mut cand: BTreeMap<&str, (&str, &str)> = BTreeMap::new(); // Q ↦ (f, o)
    for c in clauses {
        if let Some((q, JAtom::Concept { concept: n, term: JTerm::Fun { function, arg } })) = unit_definer(c) {
            if let Some(o) = nominals.get(n.as_str()) {
                if is_x(arg) && q.starts_with("Q_") && !nominals.contains_key(q) {
                    if cand.insert(q, (function.as_str(), o)).is_some_and(|p| p != (function.as_str(), o)) {
                        exd_bad.insert(q);
                    }
                }
            }
        }
    }
    for (q, (f, o)) in &cand {
        if exd_bad.contains(q) {
            continue;
        }
        let r = clauses.iter().find_map(|c| match unit_definer(c) {
            Some((q2, JAtom::Role { role, source, target: JTerm::Fun { function, arg } }))
                if q2 == *q && is_x(source) && is_x(arg) && function == f => Some(role.as_str()),
            _ => None,
        });
        if let Some(r) = r {
            if sh.skf.insert(f, q).is_some_and(|q0| q0 != *q) {
                skf_bad.insert(f);
            }
            sh.exd.insert(q, (r, o));
        }
    }
    for f in &skf_bad {
        if let Some(q) = sh.skf.remove(f) {
            sh.exd.remove(q);
        }
    }
    // Conjunction definers `Q(x) → N(x)`.
    let mut pin_bad: BTreeSet<&str> = BTreeSet::new();
    let mut and_pin: BTreeMap<&str, &str> = BTreeMap::new();
    for c in clauses {
        if let Some((q, JAtom::Concept { concept: n, term })) = unit_definer(c) {
            if let Some(o) = nominals.get(n.as_str()) {
                if is_x(term) && q.starts_with("Q_") && !nominals.contains_key(q) && !sh.exd.contains_key(q)
                    && and_pin.insert(q, o).is_some_and(|o0| o0 != *o)
                {
                    pin_bad.insert(q);
                }
            }
        }
    }
    for (q, o) in and_pin {
        if !pin_bad.contains(q) {
            sh.pin.insert(q, o);
        }
    }
    let dl7: BTreeSet<(&str, &str)> = clauses.iter().filter_map(|c| match (c.body.as_slice(), c.head.as_slice()) {
        ([], [JAtom::Concept { concept, term: JTerm::Ind { name } }]) => Some((concept.as_str(), name.as_str())),
        _ => None,
    }).collect();
    let dl8_set: BTreeSet<usize> = dl8.into_iter().filter(|i| {
        dl8_nominal(&clauses[*i]).is_some_and(|(n, _)| nominals.contains_key(n))
    }).collect();
    for (i, c) in clauses.iter().enumerate() {
        if dl8_set.contains(&i) {
            continue;
        }
        let ground = !c.body.iter().chain(&c.head).flat_map(atom_terms).any(has_var);
        if !c.body.iter().all(|a| sh.no_sk(a)) {
            return Default::default();
        }
        let ok = if ground {
            c.head.iter().all(|a| sh.safe_fact(a))
        } else {
            c.head.iter().all(|a| match a {
                JAtom::Eq { .. } => sh.no_sk(a),
                _ => sh.safe_head(&c.body, a, &dl7),
            })
        };
        if !ok {
            return Default::default();
        }
    }
    dl8_set
}

/// Lean `NeOnly`, and some clause has an inequation.
pub fn applies(clauses: &[JClause]) -> Result<(), Skip> {
    if std::env::var_os("KM_NO_INEQDROP").is_some() {
        return Err(Skip::Disabled);
    }
    if std::env::var_os("KM_NOMINALS").is_none() {
        return Err(Skip::NotGround);
    }
    check(clauses)
}

/// The clause-level condition alone (no environment).
pub fn check(clauses: &[JClause]) -> Result<(), Skip> {
    let mut any = false;
    let inert = inert_dl8(clauses);
    for (i, c) in clauses.iter().enumerate() {
        if inert.contains(&i) {
            continue;
        }
        if has_eq(&c.head) {
            return Err(Skip::HeadEquation);
        }
        for a in &c.body {
            if matches!(a, JAtom::Eq { .. }) {
                if !skolem_inequation(a) {
                    return Err(Skip::OtherEquation);
                }
                any = true;
            }
        }
    }
    if any {
        Ok(())
    } else {
        Err(Skip::NoInequation)
    }
}

/// Lean `dropNe`: the clauses without a body equation; the DL8 clauses of
/// nominals of negative polarity are left out too (`inert_dl8`).
pub fn drop_ne(clauses: &[JClause]) -> Vec<JClause> {
    let inert = inert_dl8(clauses);
    clauses.iter().enumerate()
        .filter(|(i, c)| !has_eq(&c.body) && !inert.contains(i))
        .map(|(_, c)| c.clone())
        .collect()
}

/// The clauses the engine runs on: `dropNe` of the input when the pass
/// applies, `None` (use the input as it is) otherwise.
pub fn prepare(clauses: &[JClause]) -> Option<Vec<JClause>> {
    let diag = std::env::var_os("KM_DIAG_INEQDROP").is_some();
    match applies(clauses) {
        Ok(()) => {
            let out = drop_ne(clauses);
            if diag {
                eprintln!(
                    "KM_DIAG_INEQDROP applied clauses_in={} dropped={}",
                    clauses.len(),
                    clauses.len() - out.len()
                );
            }
            Some(out)
        }
        Err(skip) => {
            if diag {
                eprintln!("KM_DIAG_INEQDROP skipped {skip:?}");
            }
            None
        }
    }
}

/// Some clause has an equation (body or head).
pub fn has_equation(clauses: &[JClause]) -> bool {
    clauses.iter().any(|c| has_eq(&c.body) || has_eq(&c.head))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn x() -> JTerm {
        JTerm::Var { name: "x".into() }
    }
    fn f(n: &str) -> JTerm {
        JTerm::Fun { function: n.into(), arg: Box::new(x()) }
    }
    fn q() -> JAtom {
        JAtom::Concept { concept: "Q".into(), term: x() }
    }
    fn dl8_o() -> JClause {
        JClause {
            body: vec![JAtom::Concept { concept: "N".into(), term: x() }],
            head: vec![JAtom::Eq { left: x(), right: JTerm::Ind { name: "o".into() } }],
        }
    }

    #[test]
    fn drops_only_skolem_inequations() {
        let _test_env = crate::test_env::read();
        let succ = JClause {
            body: vec![q()],
            head: vec![JAtom::Role { role: "r".into(), source: x(), target: f("f0") }],
        };
        let ne = JClause { body: vec![q(), JAtom::Eq { left: f("f0"), right: f("f1") }], head: vec![] };
        let input = vec![succ.clone(), ne.clone()];
        assert_eq!(check(&input), Ok(()));
        assert!(drop_ne(&input) == vec![succ.clone()]);
        // A head equation (DL8, at-most restrictions) blocks the pass.
        let dl8 = JClause {
            body: vec![JAtom::Concept { concept: "N".into(), term: x() }],
            head: vec![JAtom::Eq { left: x(), right: JTerm::Ind { name: "o".into() } }],
        };
        let pos = JClause { body: vec![q()], head: vec![JAtom::Concept { concept: "N".into(), term: x() }] };
        assert_eq!(check(&[succ.clone(), ne.clone(), dl8.clone(), pos]), Err(Skip::HeadEquation));
        // DL8 of a nominal of negative polarity (no head but DL7 mentions
        // `N`) is inert and left out with the inequations.
        let dl7 = JClause { body: vec![], head: vec![JAtom::Concept { concept: "N".into(),
            term: JTerm::Ind { name: "o".into() } }] };
        let guard = JClause { body: vec![q(), JAtom::Concept { concept: "N".into(), term: x() }], head: vec![] };
        let input = vec![succ.clone(), ne.clone(), dl8, dl7.clone(), guard.clone()];
        assert_eq!(check(&input), Ok(()));
        assert!(drop_ne(&input) == vec![succ.clone(), dl7.clone(), guard]);
        // A positive class assertion `{o}(a)`: the fact `→ N(a)` blocks it.
        let pos_fact = JClause { body: vec![], head: vec![JAtom::Concept { concept: "N".into(),
            term: JTerm::Ind { name: "a".into() } }] };
        let input = vec![succ.clone(), ne.clone(), dl8_o(), dl7.clone(), pos_fact];
        assert_eq!(check(&input), Err(Skip::HeadEquation));
        // KM's definer of `∃r.{o}` on the left (probe `s35_probes/n2`).
        let qx = |q: &str| JAtom::Concept { concept: q.into(), term: x() };
        let y = JTerm::Var { name: "y".into() };
        let ex = vec![
            JClause { body: vec![qx("Q_1")], head: vec![JAtom::Role { role: "r".into(), source: x(), target: f("g") }] },
            JClause { body: vec![qx("Q_1")], head: vec![JAtom::Concept { concept: "N".into(), term: f("g") }] },
            JClause { body: vec![JAtom::Concept { concept: "N".into(), term: y.clone() },
                JAtom::Role { role: "r".into(), source: x(), target: y.clone() }], head: vec![qx("Q_1")] },
            JClause { body: vec![qx("Q_1")], head: vec![qx("C")] },
        ];
        let mut input = vec![succ.clone(), ne.clone(), dl8_o(), dl7.clone()];
        input.extend(ex.iter().cloned());
        assert_eq!(check(&input), Ok(()));
        assert_eq!(drop_ne(&input).len(), input.len() - 2);
        // The same with a user class in place of the definer: blocked.
        let mut user = input.clone();
        user.push(JClause { body: vec![qx("C")], head: vec![qx("N")] });
        assert_eq!(check(&user), Err(Skip::HeadEquation));
        // KM's definer of `C ⊓ {o}` on the left (probe `s35_probes/n4`).
        let and = vec![
            JClause { body: vec![qx("Q_0")], head: vec![qx("A")] },
            JClause { body: vec![qx("Q_0")], head: vec![qx("N")] },
            JClause { body: vec![qx("A"), qx("N")], head: vec![qx("Q_0")] },
            JClause { body: vec![qx("Q_0")], head: vec![] },
        ];
        let mut input = vec![succ.clone(), ne.clone(), dl8_o(), dl7.clone()];
        input.extend(and.iter().cloned());
        assert_eq!(check(&input), Ok(()));
        // A pinned definer in a head without a pinned body atom: blocked.
        input.push(JClause { body: vec![qx("A")], head: vec![qx("Q_0")] });
        assert_eq!(check(&input), Err(Skip::HeadEquation));
        // An equation between individuals (DifferentIndividuals) blocks it.
        let diff = JClause {
            body: vec![JAtom::Eq { left: JTerm::Ind { name: "a".into() }, right: JTerm::Ind { name: "b".into() } }],
            head: vec![],
        };
        assert_eq!(check(&[succ.clone(), ne.clone(), diff]), Err(Skip::OtherEquation));
        // The same Skolem term on both sides is not an inequation of `NeOnly`.
        let same = JClause { body: vec![q(), JAtom::Eq { left: f("f0"), right: f("f0") }], head: vec![] };
        assert_eq!(check(&[succ.clone(), same]), Err(Skip::OtherEquation));
        assert_eq!(check(&[succ]), Err(Skip::NoInequation));
    }
}
