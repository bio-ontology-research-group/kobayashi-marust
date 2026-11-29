//! The DL source handed to the clausifier, for the per-run frontend check.
//!
//! Under `KM_CBALG_FRONT` the frontend records the ontology exactly as
//! `normalise` receives it (after parsing and the source-level rewrites that
//! precede clausification) and the worker passes it to the Lean checker
//! (`lean/ContextCalculus/CBAlg/FrontCheck.lean`), which proves per run that
//! the clause set the engine saturated has the same named subsumptions,
//! unsatisfiable names and consistency as this source.  The record is data
//! only: nothing in the engine reads it.

use super::syntax::{Axiom, Ontology};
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
        Axiom::ConceptAssertion(..)
        | Axiom::RoleAssertion(..)
        | Axiom::NegativeRoleAssertion(..)
        | Axiom::SameIndividual(..)
        | Axiom::DifferentIndividuals(..) => json!(["abox"]),
        Axiom::Rule(..) | Axiom::DataRule(..) => json!(["rule"]),
    }
}

/// The ontology's axioms and the parser's dropped-axiom counts.
pub fn export(ontology: &Ontology) -> Value {
    let axioms: Vec<Value> = ontology.axioms_iter().map(axiom).collect();
    json!({"axioms": axioms, "dropped": ontology.dropped_source_axioms()})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::syntax::{Concept, Role};

    #[test]
    fn export_keeps_concepts_and_role_axioms() {
        let mut o = Ontology::new();
        o.add(Axiom::SubClassOf(
            Concept::Name("A".into()),
            Concept::Exists(Role::Inverse("r".into()), Box::new(Concept::Top)),
        ));
        o.add(Axiom::RoleInclusion("r".into(), "s".into()));
        let v = export(&o);
        let axioms = v["axioms"].as_array().unwrap();
        assert_eq!(axioms.len(), 2);
        assert_eq!(axioms[0], json!(["sub", {"Name": "A"}, {"Exists": [{"Inverse": "r"}, "Top"]}]));
        assert_eq!(axioms[1], json!(["rsub", "r", "s"]));
    }
}
