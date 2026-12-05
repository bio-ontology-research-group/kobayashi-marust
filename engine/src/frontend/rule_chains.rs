//! DL-safe rules with one object-property head atom as property chains.
//!
//! A rule `body -> s(x, z)` whose body is a tree of object-property atoms over
//! its variables, with class atoms, is equivalent under the DL-safe semantics
//! (variables range over the named individuals) to one property chain. Let
//! `G` be the class of the named individuals, `x = v0, v1, ..., vk = z` the
//! path from `x` to `z` in the body, `e_i` the property (or its inverse) on the
//! step from `v(i-1)` to `v(i)`, and `D_i` the class
//!
//! ```text
//! D_i = G and (the class atoms at v_i) and (for every body edge f from v_i to
//!       a variable w off the path: f some D_w)
//! ```
//!
//! where `D_w` is built in the same way from the subtree at `w`. For every
//! `D_i` a fresh property `p_i` gets the axiom `D_i SubClassOf p_i Self`, and
//! the rule becomes
//!
//! ```text
//! p_0 o e_1 o p_1 o ... o e_k o p_k  SubPropertyOf  s
//! ```
//!
//! Exactness. A DL-safe model of the rule extends to a model of the axioms by
//! reading `p_i` as the identity on `D_i`: the chain then relates exactly the
//! pairs `(d_0, d_k)` with elements `d_i` in `D_i` joined by the `e_i`; every
//! `D_i` lies in `G`, and each side tree has a witness in `G`, so the `d_i`
//! and the witnesses are named individuals that satisfy the body, and the rule
//! gives `s(d_0, d_k)`. Conversely, in a model of the axioms take named
//! individuals that satisfy the body; then `v_i` is in `D_i`, so `p_i` loops at
//! `v_i`, and the chain gives `s(x, z)`. The fresh properties occur nowhere
//! else, so the axioms are a conservative extension: same consistency and the
//! same entailments over the source vocabulary. One axiom set per rule, not
//! one per individual.
//!
//! The caller checks that the chains keep the property hierarchy regular and
//! that `s` is not required to be simple; a rule that fails either stays with
//! the grounding compiler.
use std::collections::{BTreeMap, BTreeSet};

use super::syntax::{mk_and, Concept, Role, RuleAtom, RuleTerm};

pub(super) struct ChainRule {
    /// `(fresh property, class)`: `class SubClassOf fresh Self`.
    pub loops: Vec<(String, Concept)>,
    /// The chain, loops included.
    pub chain: Vec<Role>,
    /// The head property.
    pub head: String,
}

fn var(term: &RuleTerm) -> Option<&str> {
    match term {
        RuleTerm::Var(name) => Some(name),
        RuleTerm::Ind(_) => None,
    }
}

/// The chain form of `body -> head`, or `None` when the rule is not of the
/// shape above. `guard` is the class of the named individuals.
pub(super) fn encode(
    body: &[RuleAtom],
    head: &[RuleAtom],
    guard: &Concept,
    fresh: &mut dyn FnMut() -> String,
) -> Option<ChainRule> {
    let [RuleAtom::Role(head_role, from, to)] = head else { return None };
    let (x, z) = (var(from)?, var(to)?);
    if x == z {
        return None;
    }
    // Class atoms per variable; edges between distinct variables.
    let mut classes: BTreeMap<&str, Vec<Concept>> = BTreeMap::new();
    let mut edges: Vec<(&str, Role, &str)> = Vec::new();
    let mut variables: BTreeSet<&str> = BTreeSet::new();
    for atom in body {
        match atom {
            RuleAtom::Class(concept, term) => {
                let v = var(term)?;
                variables.insert(v);
                classes.entry(v).or_default().push(concept.clone());
            }
            RuleAtom::Role(role, a, b) => match (a, b) {
                (RuleTerm::Var(a), RuleTerm::Var(b)) if a == b => {
                    variables.insert(a);
                    classes.entry(a).or_default().push(Concept::HasSelf(Role::Name(role.clone())));
                }
                (RuleTerm::Var(a), RuleTerm::Var(b)) => {
                    variables.insert(a);
                    variables.insert(b);
                    edges.push((a, Role::Name(role.clone()), b));
                }
                (RuleTerm::Var(a), RuleTerm::Ind(b)) => {
                    variables.insert(a);
                    classes.entry(a).or_default().push(Concept::Exists(
                        Role::Name(role.clone()), Box::new(Concept::Nominal(b.clone()))));
                }
                (RuleTerm::Ind(a), RuleTerm::Var(b)) => {
                    variables.insert(b);
                    classes.entry(b).or_default().push(Concept::Exists(
                        Role::Inverse(role.clone()), Box::new(Concept::Nominal(a.clone()))));
                }
                (RuleTerm::Ind(_), RuleTerm::Ind(_)) => return None,
            },
            _ => return None,
        }
    }
    if !variables.contains(x) || !variables.contains(z) {
        return None;
    }
    // A tree: connected with one edge fewer than variables.
    if edges.len() + 1 != variables.len() {
        return None;
    }
    let mut adjacent: BTreeMap<&str, Vec<(Role, &str)>> = BTreeMap::new();
    for (a, role, b) in &edges {
        adjacent.entry(a).or_default().push((role.clone(), b));
        let back = match role {
            Role::Name(name) => Role::Inverse(name.clone()),
            Role::Inverse(name) => Role::Name(name.clone()),
            Role::Universal => return None,
        };
        adjacent.entry(b).or_default().push((back, a));
    }
    // Parent pointers from x; every variable must be reached.
    let mut parent: BTreeMap<&str, (&str, Role)> = BTreeMap::new();
    let mut order = vec![x];
    let mut seen: BTreeSet<&str> = BTreeSet::from([x]);
    let mut at = 0;
    while at < order.len() {
        let v = order[at];
        at += 1;
        for (role, w) in adjacent.get(v).map(Vec::as_slice).unwrap_or(&[]) {
            if seen.insert(w) {
                parent.insert(w, (v, role.clone()));
                order.push(w);
            }
        }
    }
    if seen.len() != variables.len() {
        return None;
    }
    let mut path = vec![z];
    while let Some((p, _)) = parent.get(path.last().copied()?) {
        path.push(p);
    }
    path.reverse();
    let on_path: BTreeSet<&str> = path.iter().copied().collect();
    // The class of a variable off the path, with its subtree.
    fn subtree<'a>(
        v: &'a str,
        from: &'a str,
        adjacent: &BTreeMap<&'a str, Vec<(Role, &'a str)>>,
        classes: &BTreeMap<&'a str, Vec<Concept>>,
        guard: &Concept,
    ) -> Concept {
        let mut parts = vec![guard.clone()];
        parts.extend(classes.get(v).into_iter().flatten().cloned());
        for (role, w) in adjacent.get(v).map(Vec::as_slice).unwrap_or(&[]) {
            if *w != from {
                parts.push(Concept::Exists(role.clone(), Box::new(subtree(w, v, adjacent, classes, guard))));
            }
        }
        mk_and(parts)
    }
    let mut loops: Vec<(String, Concept)> = Vec::new();
    let mut chain = Vec::new();
    for (index, v) in path.iter().enumerate() {
        if index > 0 {
            chain.push(parent.get(v)?.1.clone());
        }
        let mut parts = vec![guard.clone()];
        parts.extend(classes.get(v).into_iter().flatten().cloned());
        for (role, w) in adjacent.get(v).map(Vec::as_slice).unwrap_or(&[]) {
            if !on_path.contains(w) {
                parts.push(Concept::Exists(role.clone(), Box::new(subtree(w, v, &adjacent, &classes, guard))));
            }
        }
        let class = mk_and(parts);
        let name = match loops.iter().find(|(_, existing)| *existing == class) {
            Some((name, _)) => name.clone(),
            None => {
                let name = fresh();
                loops.push((name.clone(), class));
                name
            }
        };
        chain.push(Role::Name(name));
    }
    Some(ChainRule { loops, chain, head: head_role.clone() })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(name: &str) -> RuleTerm {
        RuleTerm::Var(name.into())
    }
    fn role(r: &str, a: &str, b: &str) -> RuleAtom {
        RuleAtom::Role(r.into(), v(a), v(b))
    }
    fn class(c: &str, a: &str) -> RuleAtom {
        RuleAtom::Class(Concept::Name(c.into()), v(a))
    }
    fn names() -> impl FnMut() -> String {
        let mut next = 0;
        move || {
            next += 1;
            format!("p{next}")
        }
    }

    #[test]
    fn a_path_with_a_class_atom_and_a_side_branch_becomes_one_chain() {
        let guard = Concept::Name("G".into());
        let mut fresh = names();
        // r(x, y), s(z, y), C(y), t(y, w) -> h(x, z)
        let rule = encode(
            &[role("r", "x", "y"), role("s", "z", "y"), class("C", "y"), role("t", "y", "w")],
            &[role("h", "x", "z")], &guard, &mut fresh).expect("chain");
        assert_eq!(rule.head, "h");
        // loop(x) r loop(y) s^- loop(z); x and z have the same class G.
        assert_eq!(rule.chain, vec![
            Role::Name("p1".into()), Role::Name("r".into()), Role::Name("p2".into()),
            Role::Inverse("s".into()), Role::Name("p1".into())]);
        assert_eq!(rule.loops.len(), 2);
        let middle = &rule.loops[1].1;
        assert_eq!(*middle, mk_and([guard.clone(), Concept::Name("C".into()),
            Concept::Exists(Role::Name("t".into()), Box::new(guard.clone()))]));
    }

    #[test]
    fn other_shapes_are_left_to_the_grounding_compiler() {
        let guard = Concept::Name("G".into());
        let mut fresh = names();
        // A cycle in the body.
        assert!(encode(&[role("r", "x", "y"), role("s", "y", "z"), role("t", "x", "z")],
            &[role("h", "x", "z")], &guard, &mut fresh).is_none());
        // A class head, a reflexive head, a disconnected body.
        assert!(encode(&[role("r", "x", "y")], &[class("C", "x")], &guard, &mut fresh).is_none());
        assert!(encode(&[role("r", "x", "y")], &[role("h", "x", "x")], &guard, &mut fresh).is_none());
        assert!(encode(&[role("r", "x", "y"), class("C", "z")], &[role("h", "x", "z")], &guard, &mut fresh).is_none());
    }
}
