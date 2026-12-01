//! The DL source handed to the clausifier, for the per-run frontend check.
//!
//! Under `KM_CBALG_FRONT` the frontend records the ontology exactly as
//! `normalise` receives it (after parsing and the source-level rewrites that
//! precede clausification) and the worker passes it to the Lean checker
//! (`lean/ContextCalculus/CBAlg/FrontCheck.lean`), which proves per run that
//! the clause set the engine saturated has the same named subsumptions,
//! unsatisfiable names and consistency as this source.  The record is data
//! only: nothing in the engine reads it.

use super::syntax::{Axiom, Concept, Ontology, Role};
use serde_json::{json, Value};

pub fn enabled() -> bool {
    std::env::var_os("KM_CBALG_FRONT").is_some()
}

fn axiom(ax: &Axiom) -> Value {
    match ax {
        Axiom::SubClassOf(c, d) => json!(["sub", c, d]),
        Axiom::EquivalentClasses(c, d) => json!(["equiv", c, d]),
        Axiom::DisjointClasses(c, d) => json!(["disjoint", c, d]),
        Axiom::RoleInclusion(r, s) => json!(["rsub", r, s]),
        Axiom::InverseRoles(r, s) => json!(["inverse", r, s]),
        Axiom::RoleChain(rs, s) => json!(["chain", rs, s]),
        Axiom::TransitiveRole(r) => json!(["transitive", r]),
        Axiom::SymmetricRole(r) => json!(["symmetric", r]),
        Axiom::AsymmetricRole(r) => json!(["asymmetric", r]),
        Axiom::ReflexiveRole(r) => json!(["reflexive", r]),
        Axiom::IrreflexiveRole(r) => json!(["irreflexive", r]),
        Axiom::FunctionalRole(r) => json!(["functional", r]),
        Axiom::InverseFunctionalRole(r) => json!(["inverse-functional", r]),
        Axiom::DisjointRoles(r, s) => json!(["disjoint-roles", r, s]),
        // Class and role assertions are recorded with their content (the
        // checker proves the ABox consistent with the TBox, `FrontCheckA`);
        // the other ABox kinds only by name, which the checker refuses.
        Axiom::ConceptAssertion(c, a) => json!(["ca", c, a]),
        Axiom::RoleAssertion(r, a, b) => json!(["ra", r, a, b]),
        Axiom::NegativeRoleAssertion(..) => json!(["abox", "NegativeObjectPropertyAssertion"]),
        Axiom::SameIndividual(..) => json!(["abox", "SameIndividual"]),
        Axiom::DifferentIndividuals(..) => json!(["abox", "DifferentIndividuals"]),
        Axiom::Rule(..) | Axiom::DataRule(..) => json!(["rule"]),
    }
}

fn has_nominal(c: &Concept) -> bool {
    match c {
        Concept::Nominal(_) => true,
        Concept::Not(d) | Concept::Exists(_, d) | Concept::Forall(_, d)
        | Concept::AtLeast(_, _, d) | Concept::AtMost(_, _, d) => has_nominal(d),
        Concept::And(cs) | Concept::Or(cs) => cs.iter().any(has_nominal),
        _ => false,
    }
}

/// Under the certified route (`KM_CBALG_FRONT`) a source with nominals and
/// an ABox of object assertions keeps its ABox as nominal axioms: `C(a)` as
/// `{a} ⊑ C`, `r(a,b)` as `{a} ⊑ ∃r.{b}`, `a = b` as `{a} ⊑ {b}`, `a ≠ b`
/// as `{a} ⊓ {b} ⊑ ⊥`, `¬r(a,b)` as `{a} ⊑ ∀r.¬{b}` (the same models, each
/// individual read as its nominal).  The CB worker then
/// saturates the assertions as TBox clauses over the proxies `__nom__a`,
/// and the frontend check (`FrontNom`) proves the answer exact for the
/// source with the nominal semantics.  Returns whether it rewrote.
pub fn abox_as_nominals(ontology: &mut Ontology) -> bool {
    if !enabled() {
        return false;
    }
    let nominal = ontology.axioms_iter().any(|ax| match ax {
        Axiom::SubClassOf(c, d) | Axiom::EquivalentClasses(c, d) | Axiom::DisjointClasses(c, d) => {
            has_nominal(c) || has_nominal(d)
        }
        Axiom::ConceptAssertion(c, _) => has_nominal(c),
        _ => false,
    });
    let mut abox = Vec::new();
    for ax in ontology.abox() {
        match ax {
            Axiom::ConceptAssertion(..) | Axiom::RoleAssertion(..) | Axiom::SameIndividual(..)
            | Axiom::DifferentIndividuals(..) | Axiom::NegativeRoleAssertion(..) => abox.push(ax.clone()),
            _ => return false,
        }
    }
    if !nominal || abox.is_empty() {
        return false;
    }
    ontology.retain_axioms(|ax| !ax.is_abox());
    for ax in abox {
        match ax {
            Axiom::ConceptAssertion(c, a) => ontology.add_new(Axiom::SubClassOf(Concept::Nominal(a), c)),
            Axiom::RoleAssertion(r, a, b) => ontology.add_new(Axiom::SubClassOf(
                Concept::Nominal(a),
                Concept::Exists(Role::Name(r), Box::new(Concept::Nominal(b))),
            )),
            Axiom::SameIndividual(a, b) => {
                ontology.add_new(Axiom::SubClassOf(Concept::Nominal(a), Concept::Nominal(b)))
            }
            Axiom::DifferentIndividuals(a, b) => ontology.add_new(Axiom::DisjointClasses(
                Concept::Nominal(a),
                Concept::Nominal(b),
            )),
            Axiom::NegativeRoleAssertion(r, a, b) => ontology.add_new(Axiom::SubClassOf(
                Concept::Nominal(a),
                Concept::Forall(Role::Name(r), Box::new(Concept::Not(Box::new(Concept::Nominal(b))))),
            )),
            _ => unreachable!(),
        };
    }
    true
}

/// `r⁻` inside a class expression, as the clausifier names it: the converse
/// proxy role `__inv__r` (exported with `InverseRoles(r, __inv__r)`, the
/// parser's own encoding of an inverse operand of a property axiom).  The
/// same models up to the fresh role, which is the converse of `r` in each.
fn inverse_role(role: &Role, inverses: &mut std::collections::BTreeSet<String>) -> Role {
    match role {
        Role::Inverse(r) => {
            inverses.insert(r.clone());
            Role::Name(format!("__inv__{r}"))
        }
        other => other.clone(),
    }
}

fn named_inverse_concept(c: &Concept, inverses: &mut std::collections::BTreeSet<String>) -> Concept {
    let sub = |d: &Concept, inverses: &mut std::collections::BTreeSet<String>| {
        Box::new(named_inverse_concept(d, inverses))
    };
    match c {
        Concept::Not(d) => Concept::Not(sub(d, inverses)),
        Concept::And(cs) => Concept::And(cs.iter().map(|d| named_inverse_concept(d, inverses)).collect()),
        Concept::Or(cs) => Concept::Or(cs.iter().map(|d| named_inverse_concept(d, inverses)).collect()),
        Concept::Exists(r, d) => Concept::Exists(inverse_role(r, inverses), sub(d, inverses)),
        Concept::Forall(r, d) => Concept::Forall(inverse_role(r, inverses), sub(d, inverses)),
        Concept::AtLeast(n, r, d) => Concept::AtLeast(*n, inverse_role(r, inverses), sub(d, inverses)),
        Concept::AtMost(n, r, d) => Concept::AtMost(*n, inverse_role(r, inverses), sub(d, inverses)),
        Concept::HasSelf(r) => Concept::HasSelf(inverse_role(r, inverses)),
        other => other.clone(),
    }
}

fn has_inverse(c: &Concept) -> bool {
    match c {
        Concept::Not(d) => has_inverse(d),
        Concept::And(cs) | Concept::Or(cs) => cs.iter().any(has_inverse),
        Concept::Exists(r, d) | Concept::Forall(r, d) | Concept::AtLeast(_, r, d)
        | Concept::AtMost(_, r, d) => matches!(r, Role::Inverse(_)) || has_inverse(d),
        Concept::HasSelf(r) => matches!(r, Role::Inverse(_)),
        _ => false,
    }
}

/// A class axiom (unless `KM_CBALG_INV_PLAIN`, a diagnostic switch) with `r⁻` is exported over
/// `__inv__r`; `None` when the axiom has no inverse role in a class
/// expression.
fn named_inverses(ax: &Axiom, inverses: &mut std::collections::BTreeSet<String>) -> Option<Axiom> {
    if std::env::var_os("KM_CBALG_INV_PLAIN").is_some() {
        return None;
    }
    let f = |c: &Concept, inv: &mut std::collections::BTreeSet<String>| named_inverse_concept(c, inv);
    match ax {
        Axiom::SubClassOf(c, d) if has_inverse(c) || has_inverse(d) => {
            Some(Axiom::SubClassOf(f(c, inverses), f(d, inverses)))
        }
        Axiom::EquivalentClasses(c, d) if has_inverse(c) || has_inverse(d) => {
            Some(Axiom::EquivalentClasses(f(c, inverses), f(d, inverses)))
        }
        Axiom::DisjointClasses(c, d) if has_inverse(c) || has_inverse(d) => {
            Some(Axiom::DisjointClasses(f(c, inverses), f(d, inverses)))
        }
        Axiom::ConceptAssertion(c, a) if has_inverse(c) => Some(Axiom::ConceptAssertion(f(c, inverses), a.clone())),
        _ => None,
    }
}

/// The ontology's axioms, the parser's dropped-axiom counts and the number of
/// source data-property assertions (positive and negative; the checker
/// refuses a source with any, since they may be carried outside `axioms`).
pub fn export(ontology: &Ontology, data_assertions: u64) -> Value {
    let mut inverses = std::collections::BTreeSet::new();
    let mut axioms: Vec<Value> = ontology
        .axioms_iter()
        .map(|ax| named_inverses(ax, &mut inverses).map_or_else(|| axiom(ax), |ax| axiom(&ax)))
        .collect();
    for r in inverses {
        let proxy = format!("__inv__{r}");
        let row = json!(["inverse", r, proxy]);
        if !axioms.contains(&row) {
            axioms.push(row);
        }
    }
    json!({"axioms": axioms, "dropped": ontology.dropped_source_axioms(),
           "data_assertions": data_assertions})
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn export_keeps_concepts_and_role_axioms() {
        let _test_env = crate::test_env::read();
        let mut o = Ontology::new();
        o.add(Axiom::SubClassOf(
            Concept::Name("A".into()),
            Concept::Exists(Role::Inverse("r".into()), Box::new(Concept::Top)),
        ));
        o.add(Axiom::RoleInclusion("r".into(), "s".into()));
        let v = export(&o, 0);
        let axioms = v["axioms"].as_array().unwrap();
        // `r⁻` in a class expression is exported as the clausifier's converse
        // proxy `__inv__r`, with the inverse axiom that defines it
        assert_eq!(axioms.len(), 3);
        assert_eq!(axioms[0], json!(["sub", {"Name": "A"}, {"Exists": [{"Name": "__inv__r"}, "Top"]}]));
        assert_eq!(axioms[1], json!(["rsub", "r", "s"]));
        assert_eq!(axioms[2], json!(["inverse", "r", "__inv__r"]));
        assert_eq!(v["data_assertions"], json!(0));
    }

    #[test]
    fn export_keeps_assertions() {
        let _test_env = crate::test_env::read();
        let mut o = Ontology::new();
        o.add(Axiom::ConceptAssertion(Concept::Name("A".into()), "a".into()));
        o.add(Axiom::RoleAssertion("r".into(), "a".into(), "b".into()));
        o.add(Axiom::DifferentIndividuals("a".into(), "b".into()));
        let v = export(&o, 2);
        let axioms = v["axioms"].as_array().unwrap();
        assert_eq!(axioms[0], json!(["ca", {"Name": "A"}, "a"]));
        assert_eq!(axioms[1], json!(["ra", "r", "a", "b"]));
        assert_eq!(axioms[2], json!(["abox", "DifferentIndividuals"]));
        assert_eq!(v["data_assertions"], json!(2));
    }

    #[test]
    fn abox_becomes_nominal_axioms_with_nominals() {
        // the switch is process-wide: hold the environment lock and restore
        // the variable on drop (also when an assertion fails)
        let _env = crate::test_env::write();
        let _front = crate::test_env::EnvVar::set("KM_CBALG_FRONT", "1");
        let mut o = Ontology::new();
        o.add(Axiom::SubClassOf(
            Concept::Name("A".into()),
            Concept::Exists(Role::Name("r".into()), Box::new(Concept::Nominal("o".into()))),
        ));
        o.add(Axiom::ConceptAssertion(Concept::Name("B".into()), "o".into()));
        o.add(Axiom::RoleAssertion("s".into(), "a".into(), "o".into()));
        assert!(abox_as_nominals(&mut o));
        assert_eq!(o.abox().count(), 0);
        let v = export(&o, 0);
        let axioms = v["axioms"].as_array().unwrap();
        assert!(axioms.contains(&json!(["sub", {"Nominal": "o"}, {"Name": "B"}])));
        assert!(axioms.contains(&json!(["sub", {"Nominal": "a"}, {"Exists": [{"Name": "s"}, {"Nominal": "o"}]}])));
        let mut q = Ontology::new();
        q.add(Axiom::SubClassOf(Concept::Name("A".into()), Concept::Nominal("o".into())));
        q.add(Axiom::DifferentIndividuals("a".into(), "o".into()));
        q.add(Axiom::NegativeRoleAssertion("r".into(), "a".into(), "o".into()));
        assert!(abox_as_nominals(&mut q));
        assert_eq!(q.abox().count(), 0);
        // without a nominal in the source the ABox stays
        let mut p = Ontology::new();
        p.add(Axiom::ConceptAssertion(Concept::Name("B".into()), "o".into()));
        assert!(!abox_as_nominals(&mut p));
        assert_eq!(p.abox().count(), 1);
    }
}
