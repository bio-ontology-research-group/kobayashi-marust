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
    for c in clauses {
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

/// Lean `dropNe`: the clauses without a body equation.
pub fn drop_ne(clauses: &[JClause]) -> Vec<JClause> {
    clauses.iter().filter(|c| !has_eq(&c.body)).cloned().collect()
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

    #[test]
    fn drops_only_skolem_inequations() {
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
        assert_eq!(check(&[succ.clone(), ne.clone(), dl8]), Err(Skip::HeadEquation));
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
