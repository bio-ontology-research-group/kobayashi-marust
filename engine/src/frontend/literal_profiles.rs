//! Abstraction of asserted data values to the profiles the TBox can observe.
//!
//! A positive `DataPropertyAssertion(p a v)` is carried as the class
//! assertion `a : ∃p.{v}` (`KM_DATA_ASSERTION_AS_CLASS`). The datatype
//! relation clauses are pairwise in the value vocabulary, so the conversion is
//! capped (`KM_DATA_ASSERTION_LITERAL_CAP`, 512 distinct literals); above the
//! cap the assertions used to stay uncarried and were published as dropped.
//!
//! Without data counting the TBox observes an asserted value `v` only
//! through its *profile*: whether it lies in each data range the ontology
//! mentions and whether it equals each value token it mentions. Two values
//! with one profile are interchangeable, so each asserted literal can be
//! replaced by one representative literal of its profile, which bounds the
//! value vocabulary by the number of profiles. The exactness argument, and
//! the constructs under which it fails (counting, disjoint or keyed data
//! properties, rules), are in `docs/DATA-ASSERTION-PROFILES.md`. When one of
//! those constructs is present, or a literal's profile is not decided by the
//! datatype oracle, nothing is abstracted (that literal, or the input).

use std::collections::BTreeSet;

use super::datatypes;
use super::syntax::{Axiom, Concept, Role, RuleAtom};

/// Why the abstraction is not applied to this ontology.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Blocked {
    /// A construct that distinguishes values beyond their profile:
    /// counting, data-property disjointness, keys, or rules.
    Construct(&'static str),
}

/// What the TBox can observe about a data value: the data ranges and value
/// tokens it mentions (`__dt__` concept names, sorted).
#[derive(Debug, Default)]
pub struct Observables {
    pub names: Vec<String>,
}

/// `true` when `concept` is a pure data-range filler: an internal `__dt__`
/// concept, `⊤`/`⊥`, or a Boolean combination of them (such as the monotone
/// IEEE threshold conjunctions `T_a ⊓ ¬T_b`).
fn is_data_filler(concept: &Concept) -> bool {
    match concept {
        Concept::Name(n) => n.starts_with("__dt__"),
        Concept::Top | Concept::Bottom => true,
        Concept::Not(inner) => is_data_filler(inner),
        Concept::And(items) | Concept::Or(items) => {
            !items.is_empty() && items.iter().all(is_data_filler)
        }
        _ => false,
    }
}

/// Roles that are certainly object properties: they occur in an object
/// assertion, a role axiom only object properties have, as an inverse, or
/// with an object filler. Every other role is treated as a data property.
fn object_roles(axioms: &[&Axiom]) -> BTreeSet<String> {
    let mut object = BTreeSet::new();
    fn walk(concept: &Concept, object: &mut BTreeSet<String>) {
        match concept {
            Concept::Not(inner) => walk(inner, object),
            Concept::And(items) | Concept::Or(items) => items.iter().for_each(|c| walk(c, object)),
            Concept::Exists(role, filler)
            | Concept::Forall(role, filler)
            | Concept::AtLeast(_, role, filler)
            | Concept::AtMost(_, role, filler) => {
                match role {
                    Role::Inverse(name) => {
                        object.insert(name.clone());
                    }
                    Role::Name(name) => {
                        // A data range, Boolean combination of data ranges
                        // (such as `∀u.¬{v}` or `T_a ⊓ ¬T_b`), or `⊤`/`⊥`.
                        if !is_data_filler(filler) {
                            object.insert(name.clone());
                        }
                    }
                    Role::Universal => {}
                }
                walk(filler, object);
            }
            Concept::HasSelf(Role::Name(name) | Role::Inverse(name)) => {
                object.insert(name.clone());
            }
            _ => {}
        }
    }
    for axiom in axioms {
        match axiom {
            Axiom::SubClassOf(a, b) | Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                walk(a, &mut object);
                walk(b, &mut object);
            }
            Axiom::ConceptAssertion(c, _) => walk(c, &mut object),
            Axiom::RoleAssertion(role, ..) | Axiom::NegativeRoleAssertion(role, ..)
            | Axiom::TransitiveRole(role) | Axiom::SymmetricRole(role) | Axiom::AsymmetricRole(role)
            | Axiom::ReflexiveRole(role) | Axiom::IrreflexiveRole(role)
            | Axiom::InverseFunctionalRole(role) => {
                object.insert(role.clone());
            }
            Axiom::InverseRoles(a, b) => {
                object.insert(a.clone());
                object.insert(b.clone());
            }
            Axiom::RoleChain(chain, head) => {
                object.extend(chain.iter().cloned());
                object.insert(head.clone());
            }
            _ => {}
        }
    }
    object
}

/// The constructs that observe more than a value's profile, on a role that
/// is not certainly an object property: `≥n` with `n ≥ 2`, `≤n` with
/// `n ≥ 1` (also from exact cardinalities), functionality, and disjoint
/// properties; and any rule.
pub fn blocking_construct(axioms: &[&Axiom]) -> Option<Blocked> {
    let object = object_roles(axioms);
    let data = |role: &Role| match role {
        Role::Name(name) => !object.contains(name),
        _ => false,
    };
    fn counting(concept: &Concept, data: &dyn Fn(&Role) -> bool) -> bool {
        match concept {
            Concept::Not(inner) => counting(inner, data),
            Concept::And(items) | Concept::Or(items) => items.iter().any(|c| counting(c, data)),
            Concept::Exists(_, filler) | Concept::Forall(_, filler) => counting(filler, data),
            Concept::AtLeast(n, role, filler) => (*n >= 2 && data(role)) || counting(filler, data),
            Concept::AtMost(n, role, filler) => (*n >= 1 && data(role)) || counting(filler, data),
            _ => false,
        }
    }
    for axiom in axioms {
        match axiom {
            Axiom::SubClassOf(a, b) | Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                if counting(a, &data) || counting(b, &data) {
                    return Some(Blocked::Construct("data cardinality"));
                }
            }
            Axiom::ConceptAssertion(c, _) if counting(c, &data) => {
                return Some(Blocked::Construct("data cardinality"));
            }
            Axiom::FunctionalRole(role) if !object.contains(role) => {
                return Some(Blocked::Construct("functional data property"));
            }
            Axiom::DisjointRoles(a, b) if !object.contains(a) || !object.contains(b) => {
                return Some(Blocked::Construct("disjoint data properties"));
            }
            Axiom::Rule(..) | Axiom::DataRule(..) => return Some(Blocked::Construct("rule")),
            _ => {}
        }
    }
    None
}

/// Whether some construct can require two data successors of one element
/// to be distinct values: a positive `≥n` with `n ≥ 2` or a negative `≤n`
/// with `n ≥ 1` (which is `≥n+1` in negation normal form) over a role that
/// is not certainly an object property, a data-property disjointness, or a
/// rule. Keys are screened on the source text by the caller. Without such a
/// construct no clause asserts `y₁ ≉ y₂` between data successors, so the
/// value singleton clauses `v(y₁) ∧ v(y₂) → y₁ ≈ y₂` constrain nothing a
/// source axiom observes (docs/DATATYPES.md, "Exact data values without a
/// literal cap").
pub fn distinct_data_successors_forced(axioms: &[&Axiom]) -> bool {
    let object = object_roles(axioms);
    let data = |role: &Role| match role {
        Role::Name(name) => !object.contains(name),
        _ => false,
    };
    fn forces(concept: &Concept, positive: bool, data: &dyn Fn(&Role) -> bool) -> bool {
        match concept {
            Concept::Not(inner) => forces(inner, !positive, data),
            Concept::And(items) | Concept::Or(items) => items.iter().any(|c| forces(c, positive, data)),
            Concept::Exists(_, filler) | Concept::Forall(_, filler) => forces(filler, positive, data),
            Concept::AtLeast(n, role, filler) =>
                (positive && *n >= 2 && data(role)) || forces(filler, positive, data),
            Concept::AtMost(n, role, filler) =>
                (!positive && *n >= 1 && data(role)) || forces(filler, !positive, data),
            _ => false,
        }
    }
    let both = |c: &Concept| forces(c, true, &data) || forces(c, false, &data);
    axioms.iter().any(|axiom| match axiom {
        Axiom::SubClassOf(a, b) => forces(a, false, &data) || forces(b, true, &data),
        Axiom::EquivalentClasses(a, b) => both(a) || both(b),
        Axiom::DisjointClasses(a, b) => forces(a, false, &data) || forces(b, false, &data),
        Axiom::ConceptAssertion(c, _) => forces(c, true, &data),
        Axiom::DisjointRoles(a, b) => !object.contains(a) || !object.contains(b),
        // Pure-object DL-safe rules leave the data sort untouched: `reading` of
        // `DataValueSingletonElision.lean` preserves `cls`, `orole`, and `ind`
        // identically (`reading_sameObjectPart`), so `eval_transfer` preserves
        // every object rule whose body/head `ClassAtom`s satisfy `forces == false`.
        Axiom::Rule(body, head) => {
            body.iter().any(|atom| match atom {
                RuleAtom::Class(c, _) => forces(c, false, &data),
                RuleAtom::Role(..) | RuleAtom::Same(..) | RuleAtom::Diff(..) => false,
                RuleAtom::Data(..) | RuleAtom::Builtin(..) | RuleAtom::DataRange(..) => true,
            }) || head.iter().any(|atom| match atom {
                RuleAtom::Class(c, _) => forces(c, true, &data),
                RuleAtom::Role(..) | RuleAtom::Same(..) | RuleAtom::Diff(..) => false,
                RuleAtom::Data(..) | RuleAtom::Builtin(..) | RuleAtom::DataRange(..) => true,
            })
        }
        Axiom::DataRule(..) => true,
        _ => false,
    })
}

/// The largest number of pairwise distinct values one element can be forced
/// to have on the data roles: the maximum over positive `≥ n` and negative
/// `≤ n - 1` restrictions on roles that are not certainly object properties,
/// or, when two such roles are disjoint, the sum of those counts and of the
/// single forced witnesses (positive `∃`/`≥1`, negative `∀`/`≤0`): the
/// successors must then differ across the roles too, so ten disjoint roles
/// with one forced value each need ten values (`d16`, `d17`). `0` when no
/// restriction forces two values.
pub fn data_count_bound(axioms: &[&Axiom]) -> u64 {
    let object = object_roles(axioms);
    let data = |role: &Role| match role {
        Role::Name(name) => !object.contains(name),
        _ => false,
    };
    // `out` gets the counts that force two or more values on one role;
    // `wit` the single forced witnesses (positive `∃`/`≥1`, negative `∀`/`≤0`
    // on a data role), which matter only across disjoint data roles: there
    // each forces a value different from those of the other roles
    // (`DTypeDisj`, counterexamples `d16`/`d17`).
    fn walk(concept: &Concept, positive: bool, data: &dyn Fn(&Role) -> bool, out: &mut Vec<u64>, wit: &mut u64) {
        match concept {
            Concept::Not(inner) => walk(inner, !positive, data, out, wit),
            Concept::And(items) | Concept::Or(items) => items.iter().for_each(|c| walk(c, positive, data, out, wit)),
            Concept::Exists(role, filler) => {
                if positive && data(role) { *wit = wit.saturating_add(1); }
                walk(filler, positive, data, out, wit)
            }
            Concept::Forall(role, filler) => {
                if !positive && data(role) { *wit = wit.saturating_add(1); }
                walk(filler, positive, data, out, wit)
            }
            Concept::AtLeast(n, role, filler) => {
                if positive && *n >= 2 && data(role) { out.push(*n as u64); }
                if positive && *n == 1 && data(role) { *wit = wit.saturating_add(1); }
                walk(filler, positive, data, out, wit)
            }
            Concept::AtMost(n, role, filler) => {
                if !positive && *n >= 1 && data(role) { out.push(*n as u64 + 1); }
                if !positive && *n == 0 && data(role) { *wit = wit.saturating_add(1); }
                walk(filler, !positive, data, out, wit)
            }
            _ => {}
        }
    }
    let mut wit = 0u64;
    let mut counts = Vec::new();
    let mut disjoint = false;
    for axiom in axioms {
        match axiom {
            Axiom::SubClassOf(a, b) => { walk(a, false, &data, &mut counts, &mut wit); walk(b, true, &data, &mut counts, &mut wit); }
            Axiom::EquivalentClasses(a, b) => for side in [a, b] {
                walk(side, true, &data, &mut counts, &mut wit);
                walk(side, false, &data, &mut counts, &mut wit);
            },
            Axiom::DisjointClasses(a, b) => { walk(a, false, &data, &mut counts, &mut wit); walk(b, false, &data, &mut counts, &mut wit); }
            Axiom::ConceptAssertion(c, _) => walk(c, true, &data, &mut counts, &mut wit),
            Axiom::DisjointRoles(a, b) if !object.contains(a) || !object.contains(b) => disjoint = true,
            _ => {}
        }
    }
    if disjoint {
        counts.iter().fold(wit, |sum, n| sum.saturating_add(*n))
    } else {
        counts.into_iter().max().unwrap_or(0)
    }
}

/// Every `__dt__` concept the axioms mention (data ranges and value tokens).
pub fn observables(axioms: &[&Axiom]) -> Observables {
    fn walk(concept: &Concept, out: &mut BTreeSet<String>) {
        match concept {
            Concept::Name(name) if name.starts_with("__dt__") => {
                out.insert(name.clone());
            }
            Concept::Not(inner) => walk(inner, out),
            Concept::And(items) | Concept::Or(items) => items.iter().for_each(|c| walk(c, out)),
            Concept::Exists(_, filler)
            | Concept::Forall(_, filler)
            | Concept::AtLeast(_, _, filler)
            | Concept::AtMost(_, _, filler) => walk(filler, out),
            _ => {}
        }
    }
    let mut names = BTreeSet::new();
    for axiom in axioms {
        match axiom {
            Axiom::SubClassOf(a, b) | Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                walk(a, &mut names);
                walk(b, &mut names);
            }
            Axiom::ConceptAssertion(c, _) => walk(c, &mut names),
            _ => {}
        }
    }
    Observables { names: names.into_iter().collect() }
}

/// The profile of an asserted literal: its membership in every observed
/// range and its equality with every observed value token, or `None` when
/// the literal must keep its own identity (an undecided membership, an
/// opaque or ill-typed value, or a value equal to an observed token).
pub fn profile(literal: &str, observed: &Observables) -> Option<Vec<bool>> {
    let profile = datatypes::literal_value_profile(literal, &observed.names)?;
    let equals_token = observed.names.iter().zip(&profile)
        .any(|(name, &member)| member && name.starts_with("__dt__val__"));
    (!equals_token).then_some(profile)
}

/// Map every literal to its representative: the first literal (in the given
/// order) of its profile, or itself when it has no profile.
pub fn representatives(literals: &[String], observed: &Observables) -> Vec<String> {
    let mut first: std::collections::HashMap<Vec<bool>, String> = std::collections::HashMap::new();
    literals
        .iter()
        .map(|literal| match profile(literal, observed) {
            Some(key) => first.entry(key).or_insert_with(|| literal.clone()).clone(),
            None => literal.clone(),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forced_distinctness_is_polarity_aware() {
        let _test_env = crate::test_env::read();
        let at_most = Concept::AtMost(1, role("u"), Box::new(Concept::Top));
        let at_least = Concept::AtLeast(2, role("u"), Box::new(Concept::Top));
        let sub = |a: Concept, b: Concept| Axiom::SubClassOf(a, b);
        // `≤ 1` on the right, `≥ 1`, functionality: nothing forced apart.
        let safe = [sub(name("A"), at_most.clone()), Axiom::FunctionalRole("u".into()),
            sub(name("A"), Concept::AtLeast(1, role("u"), Box::new(Concept::Top)))];
        assert!(!distinct_data_successors_forced(&safe.iter().collect::<Vec<_>>()));
        for forcing in [
            sub(name("A"), at_least.clone()),
            sub(at_most.clone(), name("A")),
            sub(name("A"), Concept::Not(Box::new(at_most.clone()))),
            Axiom::EquivalentClasses(name("A"), at_most.clone()),
            Axiom::DisjointRoles("u".into(), "w".into()),
        ] {
            assert!(distinct_data_successors_forced(&[&forcing]), "{forcing:?}");
        }
        // An object role (it has an object filler elsewhere) does not count.
        let object = [sub(name("A"), Concept::AtLeast(2, role("r"), Box::new(name("B"))))];
        assert!(!distinct_data_successors_forced(&object.iter().collect::<Vec<_>>()));
        // Pure-object DL-safe rules without forcing data cardinalities do not force distinct data successors.
        use super::super::syntax::{RuleAtom, RuleDataTerm, RuleTerm};
        let obj_rule = Axiom::Rule(
            vec![
                RuleAtom::Class(name("A"), RuleTerm::Var("x".into())),
                RuleAtom::Role("r".into(), RuleTerm::Var("x".into()), RuleTerm::Var("y".into())),
            ],
            vec![RuleAtom::Class(name("B"), RuleTerm::Var("y".into()))],
        );
        assert!(!distinct_data_successors_forced(&[&obj_rule]));
        let forcing_obj_rule = Axiom::Rule(
            vec![RuleAtom::Class(name("A"), RuleTerm::Var("x".into()))],
            vec![RuleAtom::Class(at_least.clone(), RuleTerm::Var("x".into()))],
        );
        assert!(distinct_data_successors_forced(&[&forcing_obj_rule]));
        let data_rule = Axiom::DataRule(
            vec![RuleAtom::Data("u".into(), RuleTerm::Var("x".into()), RuleDataTerm::Var("v".into()))],
            vec![RuleAtom::Class(name("B"), RuleTerm::Var("x".into()))],
        );
        assert!(distinct_data_successors_forced(&[&data_rule]));
    }

    #[test]
    fn count_bound_is_the_largest_forced_count() {
        let _test_env = crate::test_env::read();
        let sub = |a: Concept, b: Concept| Axiom::SubClassOf(a, b);
        let at_least = |n| Concept::AtLeast(n, role("u"), Box::new(Concept::Top));
        let axioms = [sub(name("A"), at_least(10)), sub(name("B"), at_least(3)),
            sub(Concept::AtMost(4, role("u"), Box::new(Concept::Top)), name("C"))];
        assert_eq!(data_count_bound(&axioms.iter().collect::<Vec<_>>()), 10);
        let disjoint = [sub(name("A"), at_least(10)), sub(name("B"), at_least(3)),
            Axiom::DisjointRoles("u".into(), "w".into())];
        assert_eq!(data_count_bound(&disjoint.iter().collect::<Vec<_>>()), 13);
        assert_eq!(data_count_bound(&[&Axiom::FunctionalRole("u".into())]), 0);
    }

    /// `tests/konclude-ht-datatypes/d16`/`d17`: ten pairwise disjoint data
    /// roles with one forced value each (`A ⊑ ∃pᵢ.D`, or `Bᵢ ≡ ∀pᵢ.string`
    /// with `A ⊑ ¬Bᵢ`) need ten values. Single witnesses count only across
    /// disjoint data roles.
    #[test]
    fn count_bound_counts_single_witnesses_on_disjoint_data_roles() {
        let _test_env = crate::test_env::read();
        let sub = |a: Concept, b: Concept| Axiom::SubClassOf(a, b);
        let roles: Vec<String> = (0..10).map(|i| format!("p{i}")).collect();
        let mut d16 = Vec::new();
        let mut d17 = Vec::new();
        for (i, p) in roles.iter().enumerate() {
            d16.push(sub(name("A"), Concept::Exists(role(p), Box::new(name("__dt__r")))));
            let b = format!("B{i}");
            d17.push(Axiom::EquivalentClasses(name(&b), Concept::Forall(role(p), Box::new(name("__dt__s")))));
            d17.push(sub(name("A"), Concept::Not(Box::new(name(&b)))));
        }
        for (i, p) in roles.iter().enumerate() {
            for q in &roles[i + 1..] {
                d16.push(Axiom::DisjointRoles(p.clone(), q.clone()));
                d17.push(Axiom::DisjointRoles(p.clone(), q.clone()));
            }
        }
        assert!(data_count_bound(&d16.iter().collect::<Vec<_>>()) >= 10);
        assert!(data_count_bound(&d17.iter().collect::<Vec<_>>()) >= 10);
        // Without disjointness one witness per role forces nothing.
        let plain: Vec<_> = d16.iter().filter(|a| !matches!(a, Axiom::DisjointRoles(..))).collect();
        assert_eq!(data_count_bound(&plain), 0);
    }

    #[test]
    fn negative_value_fillers_mark_data_roles() {
        let _test_env = crate::test_env::read();
        // `a : ∀u.¬{1}` (a negative data assertion) does not make `u` an
        // object property, so a later `≥ 2 u` still counts.
        let negative = Axiom::ConceptAssertion(Concept::Forall(role("u"),
            Box::new(Concept::Not(Box::new(name("__dt__val__\"1\"^^xsd:integer"))))), "a".into());
        let count = Axiom::SubClassOf(name("A"), Concept::AtLeast(2, role("u"), Box::new(Concept::Top)));
        assert!(distinct_data_successors_forced(&[&negative, &count]));
    }

    fn observed(names: &[&str]) -> Observables {
        Observables { names: names.iter().map(|n| n.to_string()).collect() }
    }

    #[test]
    fn profiles_follow_observed_ranges_and_tokens() {
        let _test_env = crate::test_env::read();
        let o = observed(&["__dt__integer", "__dt__string", "__dt__val__\"1\"^^xsd:integer"]);
        assert_eq!(profile("\"2\"^^xsd:integer", &o), Some(vec![true, false, false]));
        assert_eq!(profile("\"7\"^^xsd:integer", &o), Some(vec![true, false, false]));
        assert_eq!(profile("\"x\"^^xsd:string", &o), Some(vec![false, true, false]));
        assert_eq!(profile("\"x\"", &o), Some(vec![false, true, false]));
        // Equal to an observed token: keeps its identity, also in another spelling.
        assert_eq!(profile("\"1\"^^xsd:integer", &o), None);
        assert_eq!(profile("\"01\"^^xsd:integer", &o), None);
        // Ill-typed or opaque literals keep their identity.
        assert_eq!(profile("\"abc\"^^xsd:integer", &o), None);
        assert_eq!(profile("\"x\"^^<http://example.org/dt>", &o), None);
    }

    #[test]
    fn facet_and_complement_ranges_split_profiles() {
        let _test_env = crate::test_env::read();
        let o = observed(&[
            "__dt__c__DatatypeRestriction(xsd:integer xsd:minInclusive \"18\"^^xsd:integer)",
            "__dt__c__DataComplementOf(xsd:integer)",
        ]);
        assert_eq!(profile("\"20\"^^xsd:integer", &o), Some(vec![true, false]));
        assert_eq!(profile("\"3\"^^xsd:integer", &o), Some(vec![false, false]));
        assert_eq!(profile("\"x\"^^xsd:string", &o), Some(vec![false, true]));
    }

    #[test]
    fn unknown_ranges_keep_identity() {
        let _test_env = crate::test_env::read();
        let o = observed(&["__dt__iri__4_74657374"]);
        assert_eq!(profile("\"2\"^^xsd:integer", &o), None);
    }

    #[test]
    fn representatives_are_the_first_literal_of_each_profile() {
        let _test_env = crate::test_env::read();
        let o = observed(&["__dt__integer", "__dt__val__\"1\"^^xsd:integer"]);
        let literals: Vec<String> = ["\"5\"^^xsd:integer", "\"x\"", "\"6\"^^xsd:integer",
            "\"1\"^^xsd:integer", "\"y\"", "\"abc\"^^xsd:integer"]
            .iter().map(|s| s.to_string()).collect();
        assert_eq!(representatives(&literals, &o), vec![
            "\"5\"^^xsd:integer", "\"x\"", "\"5\"^^xsd:integer",
            "\"1\"^^xsd:integer", "\"x\"", "\"abc\"^^xsd:integer",
        ]);
        // No observed range or token: every typed value has the empty profile.
        let none = observed(&[]);
        assert_eq!(representatives(&literals[..3], &none), vec![
            "\"5\"^^xsd:integer", "\"5\"^^xsd:integer", "\"5\"^^xsd:integer"]);
    }

    fn name(s: &str) -> Concept { Concept::Name(s.into()) }
    fn role(s: &str) -> Role { Role::Name(s.into()) }

    #[test]
    fn counting_on_data_properties_blocks_the_abstraction() {
        let _test_env = crate::test_env::read();
        let dt = || Box::new(name("__dt__integer"));
        let functional = Axiom::FunctionalRole("u".into());
        assert!(blocking_construct(&[&functional]).is_some());
        let max = Axiom::SubClassOf(name("A"), Concept::AtMost(1, role("u"), Box::new(Concept::Top)));
        assert!(blocking_construct(&[&max]).is_some());
        let min2 = Axiom::SubClassOf(name("A"), Concept::AtLeast(2, role("u"), dt()));
        assert!(blocking_construct(&[&min2]).is_some());
        let disjoint = Axiom::DisjointRoles("u".into(), "w".into());
        assert!(blocking_construct(&[&disjoint]).is_some());
        // Existence, universal and min-1 restrictions observe profiles only.
        let some = Axiom::SubClassOf(name("A"), Concept::Exists(role("u"), dt()));
        let all = Axiom::SubClassOf(name("A"), Concept::Forall(role("u"), dt()));
        let min1 = Axiom::SubClassOf(name("A"), Concept::AtLeast(1, role("u"), dt()));
        let max0 = Axiom::SubClassOf(name("A"), Concept::AtMost(0, role("u"), dt()));
        assert!(blocking_construct(&[&some, &all, &min1, &max0]).is_none());
        // Counting on certain object properties does not block.
        let object_functional = Axiom::FunctionalRole("r".into());
        let assertion = Axiom::RoleAssertion("r".into(), "a".into(), "b".into());
        let object_max = Axiom::SubClassOf(name("A"), Concept::AtMost(1, role("s"), Box::new(name("B"))));
        assert!(blocking_construct(&[&object_functional, &assertion, &object_max]).is_none());
        // A functional property of unknown sort blocks (it may be a data property).
        let unknown = Axiom::FunctionalRole("q".into());
        assert!(blocking_construct(&[&assertion, &unknown]).is_some());
    }
}
