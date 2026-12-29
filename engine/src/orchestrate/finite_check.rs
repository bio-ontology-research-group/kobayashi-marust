//! Is a finite structure a model of the source ontology?
//!
//! The check of `model_check` for structures with millions of elements: the
//! same question, answered without writing out the extension of a transitive
//! or chain-defined role. It shares no state with whatever built the
//! structure: its input is the parsed source ([`Source`], the axioms as the
//! parser read them, not the clauses) and a [`Structure`], which is elements,
//! named classes per element, base edges and the elements of individuals.
//!
//! # The interpretation that is checked
//!
//! Domain: the elements. A class is the set of elements that carry its name.
//! The roles are the LEAST relations that contain the base edges and satisfy
//! every role axiom of the following kinds (a set of Horn rules over binary
//! relations, so the least such relations exist and are unique):
//! `SubObjectPropertyOf` (with inverses and chains), `EquivalentObjectProperties`,
//! `InverseObjectProperties`, `SymmetricObjectProperty`,
//! `TransitiveObjectProperty`, `ReflexiveObjectProperty`.
//! These axioms therefore hold by the definition of the interpretation. Every
//! other axiom is evaluated on it: class axioms, assertions, and the role
//! axioms that are not Horn (disjoint, asymmetric, irreflexive, functional,
//! inverse functional).
//!
//! # How a role is read
//!
//! An oriented role is a role or its inverse. The role axioms are productions
//! of a grammar over oriented roles (`s ⊑ r` gives `r → s`, a chain gives
//! `r → s1 … sn`, transitivity `r → r r`, each with its mirror image for the
//! inverses), and a pair `(x, y)` is in the least relation of `r` exactly if a
//! path of base edges from `x` to `y` spells a word of the language `L(r)` of
//! that grammar (a derivation tree of the word is a proof by the rules, and
//! conversely).
//!
//! * A role is SIMPLE if no role below it (by the unit productions) is
//!   transitive or the head of a chain. Its relation is the union of the base
//!   edges of the roles below it (and the identity, if one of them is
//!   reflexive). Number restrictions, `Self` and the non-Horn role axioms are
//!   read on simple roles only; on any other role the check declines.
//! * For any other role an automaton for `L(r)` is built ([`Roles::automaton`],
//!   with the argument for its language there), and `∃r.C` is the set of
//!   elements from which the product of structure and automaton reaches an
//!   element of `C` in the accepting state. `∀r.C` is the complement of
//!   `∃r.¬C`. If the role axioms are not of the supported recursive shapes the
//!   check declines.
//!
//! # Result
//!
//! [`check`] returns the elements at which some axiom fails; none means the
//! structure is a model. `Err` means the check cannot decide (the reason).
//! [`check_explicit`] answers the same question the plain way, by writing out
//! every role relation and calling `model_check`; it is the reference for the
//! tests of this file and can be run alongside (`KM_HC_CHECK=both`).

use super::model_check::{self, Source};
use crate::frontend::iri::IriRegistry;
use crate::frontend::syntax::{Axiom, Concept, Role};
use std::cell::RefCell;
use crate::fxhash::{FxHashMap, FxHashSet};
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

/// A finite structure over full IRIs.
#[derive(Default, Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct Structure {
    /// Elements are `0..n`.
    pub n: u32,
    pub classes: Vec<String>,
    /// Per class: its elements, in any order.
    pub members: Vec<Vec<u32>>,
    pub roles: Vec<String>,
    /// Base edges: (index into `roles`, from, to).
    pub edges: Vec<(u32, u32, u32)>,
    /// (individual, its element).
    pub individuals: Vec<(String, u32)>,
}

const EPS: u32 = u32::MAX;
/// Most automaton states for one role.
const MOST_STATES: usize = 50_000;

/// An automaton for the language of a role, without empty moves. `into[q]`:
/// (letter, state it comes from), sorted: the moves into `q` and into every
/// state from which empty moves lead to `q`. `starts[q]`: empty moves lead
/// from the start state to `q`. A word is accepted if moves of `into` lead
/// from `end` backwards over it to a state of `starts`.
struct Nfa {
    end: u32,
    into: Vec<Vec<(u32, u32)>>,
    starts: Vec<bool>,
    /// Per state and letter where the moves with that letter begin in `into`
    /// (`letters + 1` entries per state); empty if that table would be too large.
    first: Vec<u32>,
    letters: usize,
}
impl Nfa {
    /// The moves into `q` with this letter.
    #[inline]
    fn moves(&self, q: u32, letter: u32) -> &[(u32, u32)] {
        let into = &self.into[q as usize];
        if self.first.is_empty() {
            let a = into.partition_point(|m| m.0 < letter);
            let b = a + into[a..].partition_point(|m| m.0 == letter);
            &into[a..b]
        } else {
            let at = q as usize * (self.letters + 1) + letter as usize;
            &into[self.first[at] as usize..self.first[at + 1] as usize]
        }
    }
}

/// Makes one state of the states that cannot be told apart: the coarsest
/// partition in which the states of a block agree on `starts` and, for every
/// letter, on the blocks their moves come from. By induction on the length of
/// a word, the moves of `into` lead from two states of one block backwards over
/// the same words to a state of `starts`; so the automaton of the blocks
/// accepts the same words. (A role above many others gets a copy of the
/// automaton of each; with a transitive role on top they are all alike.)
#[allow(clippy::type_complexity)]
fn merge_states(end: u32, into: Vec<Vec<(u32, u32)>>, starts: Vec<bool>) -> (u32, Vec<Vec<(u32, u32)>>, Vec<bool>) {
    let mut block: Vec<u32> = starts.iter().map(|s| *s as u32).collect();
    let mut blocks = 0;
    loop {
        let mut ids: HashMap<(u32, Vec<(u32, u32)>), u32> = HashMap::new();
        let mut next = Vec::with_capacity(block.len());
        for (q, moves) in into.iter().enumerate() {
            let mut key: Vec<(u32, u32)> = moves.iter().map(|(letter, from)| (*letter, block[*from as usize])).collect();
            key.sort_unstable();
            key.dedup();
            let id = ids.len() as u32;
            next.push(*ids.entry((block[q], key)).or_insert(id));
        }
        let now = ids.len();
        block = next;
        if now == blocks {
            break;
        }
        blocks = now;
    }
    let (mut merged, mut accepting) = (vec![Vec::new(); blocks], vec![false; blocks]);
    let mut done = vec![false; blocks];
    for (q, moves) in into.iter().enumerate() {
        let b = block[q] as usize;
        accepting[b] |= starts[q];
        if !std::mem::replace(&mut done[b], true) {
            merged[b] = moves.iter().map(|(letter, from)| (*letter, block[*from as usize])).collect();
            merged[b].sort_unstable();
            merged[b].dedup();
        }
    }
    (block[end as usize], merged, accepting)
}

/// Most entries of the table `Nfa::first`.
const MOST_TABLE: usize = 50_000_000;

/// Most moves of an automaton once the empty ones are resolved.
const MOST_MOVES: usize = 20_000_000;

/// The role axioms, as far as they define the interpretation.
struct Roles {
    /// Full IRI of each role; the oriented role `2 * r` is the role, `2 * r + 1` its inverse.
    names: Vec<String>,
    id: HashMap<String, u32>,
    /// Per oriented role: the oriented roles directly below it (`s ⊑ r`).
    unit: Vec<Vec<u32>>,
    transitive: Vec<bool>,
    /// Per oriented role: the chains with this head.
    chains: Vec<Vec<Vec<u32>>>,
    reflexive_role: Vec<bool>,
    /// Per oriented role: all oriented roles below it, itself included, sorted.
    below: Vec<Vec<u32>>,
    simple: Vec<bool>,
    /// Some role below is reflexive.
    reflexive: Vec<bool>,
    /// Least member of the class of roles that are below each other.
    class: Vec<u32>,
    automata: RefCell<HashMap<u32, Result<Rc<Nfa>, String>>>,
}

fn base_name(name: &str) -> Result<(&str, bool), String> {
    if let Some(base) = name.strip_prefix("__inv__") {
        if base.starts_with("__") {
            return Err(format!("internal role {name}"));
        }
        return Ok((base, true));
    }
    if name.starts_with("__") {
        return Err(format!("internal role {name}"));
    }
    Ok((name, false))
}

impl Roles {
    fn new(reg: &IriRegistry, axioms: &[Axiom]) -> Result<Roles, String> {
        let mut r = Roles {
            names: Vec::new(),
            id: HashMap::new(),
            unit: Vec::new(),
            transitive: Vec::new(),
            chains: Vec::new(),
            reflexive_role: Vec::new(),
            below: Vec::new(),
            simple: Vec::new(),
            reflexive: Vec::new(),
            class: Vec::new(),
            automata: RefCell::new(HashMap::new()),
        };
        // Every role named anywhere gets an id first.
        fn in_concept(c: &Concept, out: &mut Vec<String>) {
            match c {
                Concept::Exists(role, x)
                | Concept::Forall(role, x)
                | Concept::AtLeast(_, role, x)
                | Concept::AtMost(_, role, x) => {
                    in_role(role, out);
                    in_concept(x, out);
                }
                Concept::HasSelf(role) => in_role(role, out),
                Concept::Not(x) => in_concept(x, out),
                Concept::And(xs) | Concept::Or(xs) => xs.iter().for_each(|x| in_concept(x, out)),
                Concept::Name(_) | Concept::Top | Concept::Bottom | Concept::Nominal(_) => {}
            }
        }
        fn in_role(role: &Role, out: &mut Vec<String>) {
            match role {
                Role::Name(n) | Role::Inverse(n) => out.push(n.clone()),
                Role::Universal => {}
            }
        }
        let mut named = Vec::new();
        for ax in axioms {
            match ax {
                Axiom::SubClassOf(a, b) | Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                    in_concept(a, &mut named);
                    in_concept(b, &mut named);
                }
                Axiom::ConceptAssertion(a, _) => in_concept(a, &mut named),
                Axiom::RoleInclusion(a, b) | Axiom::InverseRoles(a, b) | Axiom::DisjointRoles(a, b) => {
                    named.extend([a.clone(), b.clone()]);
                }
                Axiom::RoleChain(chain, head) => {
                    named.extend(chain.iter().cloned());
                    named.push(head.clone());
                }
                Axiom::TransitiveRole(a)
                | Axiom::SymmetricRole(a)
                | Axiom::AsymmetricRole(a)
                | Axiom::ReflexiveRole(a)
                | Axiom::IrreflexiveRole(a)
                | Axiom::FunctionalRole(a)
                | Axiom::InverseFunctionalRole(a)
                | Axiom::RoleAssertion(a, _, _)
                | Axiom::NegativeRoleAssertion(a, _, _) => named.push(a.clone()),
                Axiom::SameIndividual(..) | Axiom::DifferentIndividuals(..) => {}
                Axiom::Rule(..) | Axiom::DataRule(..) => return Err("rules".into()),
            }
        }
        for name in &named {
            let (base, _) = base_name(name)?;
            let full = reg.full_iri(base);
            if !r.id.contains_key(&full) {
                r.id.insert(full.clone(), r.names.len() as u32);
                r.names.push(full);
            }
        }
        let n = r.names.len() * 2;
        r.unit = vec![Vec::new(); n];
        r.transitive = vec![false; n];
        r.chains = vec![Vec::new(); n];
        r.reflexive_role = vec![false; n];
        // `a ⊑ b`, and the same for the inverses.
        fn sub(r: &mut Roles, a: u32, b: u32) {
            r.unit[b as usize].push(a);
            r.unit[(b ^ 1) as usize].push(a ^ 1);
        }
        for ax in axioms {
            match ax {
                Axiom::RoleInclusion(a, b) => {
                    let (a, b) = (r.oriented(reg, a, false)?, r.oriented(reg, b, false)?);
                    sub(&mut r, a, b);
                }
                Axiom::InverseRoles(a, b) => {
                    let (a, b) = (r.oriented(reg, a, false)?, r.oriented(reg, b, false)?);
                    sub(&mut r, a, b ^ 1);
                    sub(&mut r, b ^ 1, a);
                }
                Axiom::SymmetricRole(a) => {
                    let a = r.oriented(reg, a, false)?;
                    sub(&mut r, a, a ^ 1);
                }
                Axiom::TransitiveRole(a) => {
                    let a = r.oriented(reg, a, false)?;
                    r.transitive[a as usize] = true;
                    r.transitive[(a ^ 1) as usize] = true;
                }
                Axiom::ReflexiveRole(a) => {
                    let a = r.oriented(reg, a, false)?;
                    r.reflexive_role[a as usize] = true;
                    r.reflexive_role[(a ^ 1) as usize] = true;
                }
                Axiom::RoleChain(chain, head) => {
                    let head = r.oriented(reg, head, false)?;
                    let chain: Vec<u32> =
                        chain.iter().map(|c| r.oriented(reg, c, false)).collect::<Result<_, _>>()?;
                    match chain[..] {
                        [] => return Err("an empty role chain".into()),
                        [one] => sub(&mut r, one, head),
                        _ => {
                            let mirror: Vec<u32> = chain.iter().rev().map(|c| c ^ 1).collect();
                            r.chains[head as usize].push(chain);
                            r.chains[(head ^ 1) as usize].push(mirror);
                        }
                    }
                }
                _ => {}
            }
        }
        for o in 0..n {
            let mut seen = vec![false; n];
            let mut stack = vec![o as u32];
            seen[o] = true;
            while let Some(x) = stack.pop() {
                for y in &r.unit[x as usize] {
                    if !std::mem::replace(&mut seen[*y as usize], true) {
                        stack.push(*y);
                    }
                }
            }
            r.below.push((0..n as u32).filter(|x| seen[*x as usize]).collect());
        }
        for o in 0..n {
            let simple = !r.below[o].iter().any(|x| r.transitive[*x as usize] || !r.chains[*x as usize].is_empty());
            let reflexive = r.below[o].iter().any(|x| r.reflexive_role[*x as usize]);
            // The least role that is below `o` and has `o` below it.
            let class = *r.below[o].iter().find(|x| r.below[**x as usize].binary_search(&(o as u32)).is_ok()).unwrap();
            r.simple.push(simple);
            r.reflexive.push(reflexive);
            r.class.push(class);
        }
        Ok(r)
    }

    /// The oriented role of an internal role name (`__inv__r` is the inverse of `r`).
    fn oriented(&self, reg: &IriRegistry, name: &str, inverse: bool) -> Result<u32, String> {
        let (base, turned) = base_name(name)?;
        let id = self.id.get(&reg.full_iri(base)).ok_or_else(|| format!("unknown role {name}"))?;
        Ok(id * 2 + (turned != inverse) as u32)
    }

    /// The automaton of a role that is not simple.
    ///
    /// Roles that are below each other have the same language and form a
    /// class `K`. Its fragment has two states of its own, `a` and `b`, and the
    /// words that lead from `a` to `b` are exactly `L(K)`:
    ///
    /// * `a -s-> b` for every oriented role `s` below `K` (the word `s`);
    /// * for every class `C` below `K` that is not simple, and not below
    ///   another such class below `K`: the fragment of `C` between fresh states,
    ///   entered from `a` and left to `b` by empty moves (the words of `L(C)`);
    /// * for the chains `h → s1 … sn` with `h` in `K`, by where the roles of `K`
    ///   itself stand in the chain (`w` = the other part, built from fragments
    ///   between fresh states):
    ///   none: `a -w-> b`; first only: `b -w-> b`; last only: `a -w-> a`;
    ///   first and last only: `b -w-> a`; anywhere else: the check declines;
    /// * transitivity of a role of `K`: an empty move `b -> a`.
    ///
    /// Why this is `L(K)`: write the productions of `K` as
    /// `N → base | α N | N β | N γ N | N N`, where `base` are the alternatives
    /// without `N`. The accepted words are sequences of blocks `α* base β*`
    /// joined by a `γ` (or by nothing, if transitive). Each such word has a
    /// derivation; and the accepted set contains `base` and is closed under
    /// every production (`w β`: stay at `b`; `α w`: stay at `a` first;
    /// `w γ w'` and `w w'`: go back from `b` to `a`), so it contains `L(K)`.
    /// A fragment is entered and left only through its own two states, so the
    /// loops of one fragment add nothing to another. A class that is met
    /// again inside its own fragment other than in the positions above makes
    /// the check decline (the role axioms of OWL 2 DL are regular and never do).
    fn automaton(&self, o: u32) -> Result<Rc<Nfa>, String> {
        let class = self.class[o as usize];
        if let Some(found) = self.automata.borrow().get(&class) {
            return found.clone();
        }
        let mut b = Builder { roles: self, moves: Vec::new(), states: 0, stack: Vec::new() };
        let (start, end) = (b.state(), b.state());
        let built = b.fragment(class, start, end).and_then(|()| {
            let states = b.states as usize;
            let mut with_empty = vec![Vec::new(); states];
            for (from, letter, to) in &b.moves {
                with_empty[*to as usize].push((*letter, *from));
            }
            // Resolve the empty moves: from `q` backwards over empty moves to `t`, then a letter into `t`.
            let (mut into, mut starts) = (vec![Vec::new(); states], vec![false; states]);
            let (mut seen, mut total) = (vec![u32::MAX; states], 0);
            for q in 0..states {
                let mut stack = vec![q as u32];
                seen[q] = q as u32;
                while let Some(t) = stack.pop() {
                    starts[q] |= t == start;
                    for (letter, from) in &with_empty[t as usize] {
                        if *letter != EPS {
                            into[q].push((*letter, *from));
                        } else if std::mem::replace(&mut seen[*from as usize], q as u32) != q as u32 {
                            stack.push(*from);
                        }
                    }
                }
                into[q].sort_unstable();
                into[q].dedup();
                total += into[q].len();
                if total > MOST_MOVES {
                    return Err("the role axioms give an automaton too large for this check".to_string());
                }
            }
            let (end, into, starts) = merge_states(end, into, starts);
            let states = into.len();
            let letters = self.names.len() * 2;
            let mut first = Vec::new();
            if states * (letters + 1) <= MOST_TABLE {
                first.reserve(states * (letters + 1));
                for moves in &into {
                    let mut at = 0;
                    for letter in 0..=letters as u32 {
                        while at < moves.len() && moves[at].0 < letter {
                            at += 1;
                        }
                        first.push(at as u32);
                    }
                }
            }
            Ok(Rc::new(Nfa { end, into, starts, first, letters }))
        });
        self.automata.borrow_mut().insert(class, built.clone());
        built
    }
}

struct Builder<'a> {
    roles: &'a Roles,
    moves: Vec<(u32, u32, u32)>,
    states: u32,
    stack: Vec<u32>,
}
impl Builder<'_> {
    fn state(&mut self) -> u32 {
        self.states += 1;
        self.states - 1
    }
    /// The words of one oriented role between `from` and `to`.
    fn component(&mut self, o: u32, from: u32, to: u32) -> Result<(), String> {
        let r = self.roles;
        let (a, b) = (self.state(), self.state());
        self.moves.extend([(from, EPS, a), (b, EPS, to)]);
        if r.simple[o as usize] {
            self.letters(o, a, b);
            Ok(())
        } else {
            self.fragment(r.class[o as usize], a, b)
        }
    }
    fn letters(&mut self, o: u32, a: u32, b: u32) {
        let r = self.roles;
        for s in &r.below[o as usize] {
            self.moves.push((a, *s, b));
            if r.reflexive_role[*s as usize] {
                self.moves.push((a, EPS, b));
            }
        }
    }
    /// The words of a sequence of oriented roles between `from` and `to`.
    fn sequence(&mut self, seq: &[u32], from: u32, to: u32) -> Result<(), String> {
        let mut at = from;
        for (i, o) in seq.iter().enumerate() {
            let next = if i + 1 == seq.len() { to } else { self.state() };
            self.component(*o, at, next)?;
            at = next;
        }
        Ok(())
    }
    fn fragment(&mut self, class: u32, a: u32, b: u32) -> Result<(), String> {
        let r = self.roles;
        if self.stack.contains(&class) || self.states as usize > MOST_STATES {
            return Err("the role axioms are not of a shape this check reads".into());
        }
        self.stack.push(class);
        self.letters(class, a, b);
        let below = &r.below[class as usize];
        let lower: Vec<u32> = {
            let mut v: Vec<u32> = below
                .iter()
                .filter(|s| !r.simple[**s as usize] && r.class[**s as usize] != class)
                .map(|s| r.class[*s as usize])
                .collect();
            v.sort_unstable();
            v.dedup();
            v
        };
        for c in &lower {
            let covered = lower.iter().any(|d| d != c && r.below[*d as usize].binary_search(c).is_ok());
            if !covered {
                let (x, y) = (self.state(), self.state());
                self.moves.extend([(a, EPS, x), (y, EPS, b)]);
                self.fragment(*c, x, y)?;
            }
        }
        for member in below.iter().filter(|s| r.class[**s as usize] == class) {
            if r.transitive[*member as usize] {
                self.moves.push((b, EPS, a));
            }
            for chain in &r.chains[*member as usize] {
                let own: Vec<bool> = chain.iter().map(|s| r.class[*s as usize] == class).collect();
                let n = chain.len();
                let inner = own[1..n - 1].iter().any(|x| *x);
                match (own[0], own[n - 1], inner) {
                    (false, false, false) => self.sequence(chain, a, b)?,
                    (true, false, false) => self.sequence(&chain[1..], b, b)?,
                    (false, true, false) => self.sequence(&chain[..n - 1], a, a)?,
                    (true, true, false) if n == 2 => self.moves.push((b, EPS, a)),
                    (true, true, false) => self.sequence(&chain[1..n - 1], b, a)?,
                    _ => return Err("the role axioms are not of a shape this check reads".into()),
                }
            }
        }
        self.stack.pop();
        Ok(())
    }
}

/// The source, ready to be checked against any number of structures.
pub(crate) struct Prepared<'s> {
    source: &'s Source,
    roles: Roles,
    /// How often the value of a quantified expression is asked for.
    uses: HashMap<Concept, u32>,
    /// The oriented roles of at-most restrictions and functional roles (for [`Prepared::counted`]).
    /// Under a negation an at-least restriction is one too: taken with the same direction.
    counted: Vec<u32>,
}

/// The conjuncts of the right side of `C ⊑ D`: those of the form `∃r.F` with
/// `r` not simple, as (oriented role, the conjunct, `F`), and the others. The
/// first kind is checked element by element of `C` ([`Checker::reaches`]) when
/// `C` is a class with few elements ([`Checker::few`]).
#[allow(clippy::type_complexity)]
fn right_side<'c>(
    roles: &Roles,
    reg: &IriRegistry,
    d: &'c Concept,
) -> (Vec<(u32, &'c Concept, &'c Concept)>, Vec<&'c Concept>) {
    fn flat<'c>(d: &'c Concept, out: &mut Vec<&'c Concept>) {
        match d {
            Concept::And(xs) => xs.iter().for_each(|x| flat(x, out)),
            _ => out.push(d),
        }
    }
    let mut parts = Vec::new();
    flat(d, &mut parts);
    let (mut paths, mut rest) = (Vec::new(), Vec::new());
    for part in parts {
        let o = match part {
            Concept::Exists(Role::Name(r), _) => roles.oriented(reg, r, false).ok(),
            Concept::Exists(Role::Inverse(r), _) => roles.oriented(reg, r, true).ok(),
            _ => None,
        };
        match (o, part) {
            (Some(o), Concept::Exists(_, filler)) if !roles.simple[o as usize] => paths.push((o, part, &**filler)),
            _ => rest.push(part),
        }
    }
    (paths, rest)
}

fn quantified(c: &Concept) -> bool {
    matches!(
        c,
        Concept::Exists(..) | Concept::Forall(..) | Concept::AtLeast(..) | Concept::AtMost(..) | Concept::HasSelf(_)
    )
}

/// Reads the role axioms; `Err` if the check does not cover the source.
pub(crate) fn prepare(source: &Source) -> Result<Prepared<'_>, String> {
    let roles = Roles::new(&source.reg, &source.axioms)?;
    // The evaluation asks for a quantified expression once per occurrence, and
    // for what is inside it only the first time: counted the same way here.
    fn count(c: &Concept, uses: &mut HashMap<Concept, u32>) {
        if quantified(c) {
            let n = uses.entry(c.clone()).or_insert(0);
            *n += 1;
            if *n > 1 {
                return;
            }
        }
        match c {
            Concept::Exists(_, x)
            | Concept::Forall(_, x)
            | Concept::AtLeast(_, _, x)
            | Concept::AtMost(_, _, x)
            | Concept::Not(x) => count(x, uses),
            Concept::And(xs) | Concept::Or(xs) => xs.iter().for_each(|x| count(x, uses)),
            _ => {}
        }
    }
    let mut uses = HashMap::new();
    for ax in &source.axioms {
        match ax {
            Axiom::SubClassOf(a, b) => {
                count(a, &mut uses);
                let (paths, rest) = right_side(&roles, &source.reg, b);
                paths.iter().for_each(|(_, _, filler)| count(filler, &mut uses));
                rest.iter().for_each(|part| count(part, &mut uses));
            }
            Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                count(a, &mut uses);
                count(b, &mut uses);
            }
            Axiom::ConceptAssertion(a, _) => count(a, &mut uses),
            _ => {}
        }
    }
    let mut counted = Vec::new();
    for ax in &source.axioms {
        match ax {
            Axiom::FunctionalRole(r) => counted.extend(roles.oriented(&source.reg, r, false).ok()),
            Axiom::InverseFunctionalRole(r) => counted.extend(roles.oriented(&source.reg, r, true).ok()),
            _ => {}
        }
    }
    for c in uses.keys() {
        // At least two on the left of an axiom is an at-most restriction too.
        let role = match c {
            Concept::AtMost(_, role, _) => Some(role),
            Concept::AtLeast(k, role, _) if *k >= 2 => Some(role),
            _ => None,
        };
        if let Some(role) = role {
            match role {
                Role::Name(r) => counted.extend(roles.oriented(&source.reg, r, false).ok()),
                Role::Inverse(r) => counted.extend(roles.oriented(&source.reg, r, true).ok()),
                Role::Universal => {}
            }
        }
    }
    counted.sort_unstable();
    counted.dedup();
    Ok(Prepared { source, roles, uses, counted })
}

impl Prepared<'_> {
    /// Does a role axiom or a class expression of the source name this role (full IRI)?
    pub(crate) fn names_role(&self, full: &str) -> bool {
        self.roles.id.contains_key(full)
    }
    /// Does an edge with this role (full IRI; `inverse`: read against its
    /// direction) make its source one of the counted neighbours of its target:
    /// is the edge, read backwards, below a role of an at-most restriction or a
    /// functional role? A hint for whoever writes structures: nothing in the
    /// check depends on it.
    pub(crate) fn counted(&self, full: &str, inverse: bool) -> bool {
        let Some(id) = self.roles.id.get(full) else { return false };
        let back = id * 2 + !inverse as u32;
        self.counted.iter().any(|o| self.roles.below[*o as usize].binary_search(&back).is_ok())
    }
}

/// A set of elements or the complement of one, sorted.
#[derive(Clone)]
struct Ext {
    neg: bool,
    set: Rc<Vec<u32>>,
}
impl Ext {
    fn pos(mut set: Vec<u32>) -> Ext {
        set.sort_unstable();
        set.dedup();
        Ext { neg: false, set: Rc::new(set) }
    }
    fn all() -> Ext {
        Ext { neg: true, set: Rc::new(Vec::new()) }
    }
    fn not(&self) -> Ext {
        Ext { neg: !self.neg, set: self.set.clone() }
    }
    fn has(&self, x: u32) -> bool {
        self.set.binary_search(&x).is_ok() != self.neg
    }
    /// The members, written out.
    fn members(&self, n: u32) -> Vec<u32> {
        if !self.neg {
            return self.set.to_vec();
        }
        (0..n).filter(|x| self.set.binary_search(x).is_err()).collect()
    }
}
fn inter(a: &[u32], b: &[u32]) -> Vec<u32> {
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                out.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    out
}
fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().copied().filter(|x| b.binary_search(x).is_err()).collect()
}
fn union(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut v: Vec<u32> = a.iter().chain(b.iter()).copied().collect();
    v.sort_unstable();
    v.dedup();
    v
}
fn and(a: &Ext, b: &Ext) -> Ext {
    match (a.neg, b.neg) {
        (false, false) => Ext { neg: false, set: Rc::new(inter(&a.set, &b.set)) },
        (false, true) => Ext { neg: false, set: Rc::new(minus(&a.set, &b.set)) },
        (true, false) => Ext { neg: false, set: Rc::new(minus(&b.set, &a.set)) },
        (true, true) => Ext { neg: true, set: Rc::new(union(&a.set, &b.set)) },
    }
}

/// The masks of the elements at one state of an automaton during a search: a
/// table while few elements have one, an array (kept between searches) once
/// more than [`FEW`] do, while all arrays together stay below [`MOST_DENSE`]
/// bytes. With each mask: is the element waiting to be taken up?
#[derive(Default)]
struct Masks {
    few: FxHashMap<u32, (Mask, bool)>,
    all: Vec<Mask>,
    waiting: Vec<u64>,
    /// The elements with a mask in `all`.
    set: Vec<u32>,
}
/// One bit per expression of a search.
type Mask = [u64; WORDS];
// (Eight words were tried: fewer searches, but what a search costs is the number of members it finds.)
const WORDS: usize = 1;
/// So many expressions with the same role are evaluated in one search.
const BATCH: usize = 64 * WORDS;
const NO_BITS: Mask = [0; WORDS];
/// Adds bits; did the mask grow?
#[inline]
fn grow(mask: &mut Mask, bits: &Mask) -> bool {
    let mut grew = 0;
    for (m, b) in mask.iter_mut().zip(bits) {
        grew |= b & !*m;
        *m |= b;
    }
    grew != 0
}
// (In the unit tests nearly every search changes from the table to the array.)
const FEW: usize = if cfg!(test) { 2 } else { 256 };
const MOST_DENSE: usize = 3 << 30;
/// Bytes of one element in the arrays of a state.
const DENSE_BYTES: usize = std::mem::size_of::<Mask>() + 1;
impl Masks {
    /// The mask of an element that is taken up now.
    fn take_up(&mut self, x: u32) -> Mask {
        if self.all.is_empty() {
            let entry = self.few.get_mut(&x).expect("a waiting element has a mask");
            entry.1 = false;
            entry.0
        } else {
            self.waiting[x as usize / 64] &= !(1u64 << (x % 64));
            self.all[x as usize]
        }
    }
    /// Is the element waiting to be taken up?
    fn waits(&self, x: u32) -> bool {
        if self.all.is_empty() {
            self.few.get(&x).is_some_and(|entry| entry.1)
        } else {
            self.waiting[x as usize / 64] & (1u64 << (x % 64)) != 0
        }
    }
    /// Adds bits. `true`: the mask grew and the element was not waiting; it is now.
    fn add(&mut self, x: u32, bits: &Mask, n: usize, dense: &mut usize) -> bool {
        if self.all.is_empty() {
            let entry = self.few.entry(x).or_insert((NO_BITS, false));
            let grew = grow(&mut entry.0, bits);
            let push = grew && !entry.1;
            entry.1 |= grew;
            if self.few.len() > FEW && *dense + n * DENSE_BYTES <= MOST_DENSE {
                *dense += n * DENSE_BYTES;
                self.all = vec![NO_BITS; n];
                self.waiting = vec![0; n.div_ceil(64)];
                for (x, (mask, waiting)) in self.few.drain() {
                    self.all[x as usize] = mask;
                    self.waiting[x as usize / 64] |= (waiting as u64) << (x % 64);
                    self.set.push(x);
                }
            }
            return push;
        }
        let mask = &mut self.all[x as usize];
        if *mask == NO_BITS {
            self.set.push(x);
        }
        if !grow(mask, bits) {
            return false;
        }
        let (w, bit) = (x as usize / 64, 1u64 << (x % 64));
        let push = self.waiting[w] & bit == 0;
        self.waiting[w] |= bit;
        push
    }
    /// The mask of an element (no bits if it has none).
    #[inline]
    fn get(&self, x: u32) -> Mask {
        if self.all.is_empty() {
            self.few.get(&x).map_or(NO_BITS, |entry| entry.0)
        } else {
            self.all[x as usize]
        }
    }
    /// Forgets every mask. Nothing waits when a search has ended.
    fn clear(&mut self) {
        self.few.clear();
        for x in self.set.drain(..) {
            self.all[x as usize] = NO_BITS;
        }
    }
    /// Hands every mask to `f`, in the order of the elements, and forgets it.
    fn take(&mut self, mut f: impl FnMut(u32, &Mask)) {
        let mut few: Vec<(u32, Mask)> = self.few.drain().map(|(x, (mask, _))| (x, mask)).collect();
        few.sort_unstable_by_key(|e| e.0);
        for (x, mask) in &few {
            f(*x, mask);
        }
        self.set.sort_unstable();
        for x in self.set.drain(..) {
            f(x, &std::mem::replace(&mut self.all[x as usize], NO_BITS));
        }
    }
}

/// Collects the quantified expressions over roles that are not simple in `c`
/// that have no value yet: (depth of nesting, expression), each once, and how
/// often each is met. Returns the depth of `c`.
fn walk<'c>(ck: &Checker, c: &'c Concept, found: &mut Vec<(u32, &'c Concept)>, seen: &mut HashMap<&'c Concept, u32>) -> u32 {
    match c {
        Concept::Exists(role, x) | Concept::Forall(role, x) => {
            let inside = walk(ck, x, found, seen);
            match ck.role(role) {
                Ok(o) if !ck.p.roles.simple[o as usize] => {
                    if !ck.memo.contains_key(c) {
                        let met = seen.entry(c).or_insert(0);
                        *met += 1;
                        if *met == 1 {
                            found.push((inside, c));
                        }
                    }
                    inside + 1
                }
                _ => inside,
            }
        }
        Concept::AtLeast(_, _, x) | Concept::AtMost(_, _, x) | Concept::Not(x) => walk(ck, x, found, seen),
        Concept::And(xs) | Concept::Or(xs) => xs.iter().map(|x| walk(ck, x, found, seen)).max().unwrap_or(0),
        _ => 0,
    }
}

struct Checker<'a> {
    p: &'a Prepared<'a>,
    n: u32,
    by_class: HashMap<String, Rc<Vec<u32>>>,
    individuals: HashMap<String, u32>,
    /// Per element: (oriented role, neighbour), sorted. `x -o-> y` is listed at `x`.
    offsets: Vec<u64>,
    adj: Vec<(u32, u32)>,
    memo: HashMap<Concept, (Ext, u32)>,
    /// The search in progress: per state of the automaton the masks of the elements.
    masks: Vec<Masks>,
    /// Bytes of the states that have their masks as an array.
    dense: usize,
    /// Work done, for the timing line: searches, pairs taken up in them, searches from one
    /// element, pairs seen in those, pairs of simple roles looked at, members found;
    /// searches for the elements of targets only, pairs in their regions, elements asked about.
    work: [u64; 9],
    mode: Mode,
    /// Per axiom: what [`Self::targeted`] has done of it.
    plan: Vec<Plan>,
    /// Per axiom: the elements at which [`Self::targeted`] found it to fail.
    pre: HashMap<usize, Vec<u32>>,
    /// Per oriented role: the moves of its automaton by the state they leave
    /// (`forward[p]`: (letter, state it leads to), sorted), for [`Self::region`].
    forward: HashMap<u32, Rc<Vec<Vec<(u32, u32)>>>>,
    /// Buffers of [`Self::region`]: one bit per (state, element).
    region: Vec<Vec<u64>>,
}

/// How the check goes about its work. Every setting gives the same answer
/// (tested in this file); the settings other than the default are for
/// measurements and for these tests (`KM_HC_CHECK_MODE`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Mode {
    /// `∃r.F` on the right of `A ⊑ ..` and in `A ≡ G ⊓ ..` is evaluated only at the
    /// elements the axiom asks about ([`Checker::targeted`]).
    pub targeted: bool,
    /// Such a search stays inside what the asked elements can reach ([`Checker::region`]).
    pub region: bool,
    /// Up to so many elements on the left of `C ⊑ ∃r.F` are looked at one by one.
    pub small: usize,
}
impl Mode {
    pub(crate) fn from_env() -> Mode {
        let said = std::env::var("KM_HC_CHECK_MODE").unwrap_or_default();
        Mode { targeted: said != "plain", region: said != "plain" && said != "noregion", small: SMALL }
    }
}

/// What [`Checker::targeted`] has done of an axiom.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Plan {
    /// Nothing: [`Checker::axiom`] evaluates all of it.
    Generic,
    /// `A ⊑ D`: the conjuncts `∃r.F` of `D` with `r` not simple.
    Paths,
    /// All of it.
    Whole,
}

impl<'a> Checker<'a> {
    fn new(p: &'a Prepared<'a>, s: Structure, mode: Mode) -> Result<Self, String> {
        let n = s.n;
        if s.members.len() != s.classes.len() {
            return Err("classes and their members do not match".into());
        }
        let mut by_class = HashMap::new();
        for (name, mut v) in s.classes.into_iter().zip(s.members) {
            v.sort_unstable();
            v.dedup();
            if v.last().is_some_and(|x| *x >= n) {
                return Err("a label outside the structure".into());
            }
            if by_class.insert(name, Rc::new(v)).is_some() {
                return Err("a class is listed twice".into());
            }
        }
        let mut individuals = HashMap::new();
        for (name, x) in s.individuals {
            if x >= n || individuals.insert(name, x).is_some_and(|y| y != x) {
                return Err("an individual outside the structure, or with two elements".into());
            }
        }
        // Edges of roles the source does not name are in no axiom.
        let role: Vec<Option<u32>> = s.roles.iter().map(|name| p.roles.id.get(name).copied()).collect();
        let mut adj: Vec<(u32, u32, u32)> = Vec::with_capacity(s.edges.len() * 2);
        for (r, x, y) in &s.edges {
            if *x >= n || *y >= n || *r as usize >= role.len() {
                return Err("an edge outside the structure".into());
            }
            if let Some(r) = role[*r as usize] {
                adj.push((*x, r * 2, *y));
                adj.push((*y, r * 2 + 1, *x));
            }
        }
        adj.sort_unstable();
        adj.dedup();
        let mut offsets = vec![0u64; n as usize + 1];
        for (x, _, _) in &adj {
            offsets[*x as usize + 1] += 1;
        }
        for i in 0..n as usize {
            offsets[i + 1] += offsets[i];
        }
        let adj = adj.into_iter().map(|(_, o, y)| (o, y)).collect();
        Ok(Checker {
            p,
            n,
            by_class,
            individuals,
            offsets,
            adj,
            memo: HashMap::new(),
            masks: Vec::new(),
            dense: 0,
            work: [0; 9],
            mode,
            plan: Vec::new(),
            pre: HashMap::new(),
            forward: HashMap::new(),
            region: Vec::new(),
        })
    }
    #[inline]
    fn edges(&self, x: u32) -> &[(u32, u32)] {
        &self.adj[self.offsets[x as usize] as usize..self.offsets[x as usize + 1] as usize]
    }
    fn role(&self, role: &Role) -> Result<u32, String> {
        let reg = &self.p.source.reg;
        match role {
            Role::Name(name) => self.p.roles.oriented(reg, name, false),
            Role::Inverse(name) => self.p.roles.oriented(reg, name, true),
            Role::Universal => Err("the universal role".into()),
        }
    }
    fn simple(&self, o: u32, what: &str) -> Result<(), String> {
        if self.p.roles.simple[o as usize] {
            Ok(())
        } else {
            Err(format!("{what} on a role that is not simple"))
        }
    }
    /// Is the oriented role `s` below `o`?
    #[inline]
    fn is_below(&self, s: u32, o: u32) -> bool {
        self.p.roles.below[o as usize].binary_search(&s).is_ok()
    }
    /// All pairs of a simple role, sorted.
    fn pairs(&self, o: u32) -> Vec<(u32, u32)> {
        let mut out = Vec::new();
        for x in 0..self.n {
            out.extend(self.edges(x).iter().filter(|(s, _)| self.is_below(*s, o)).map(|(_, y)| (x, *y)));
            if self.p.roles.reflexive[o as usize] {
                out.push((x, x));
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
    /// (x, y) with `y` in `filler` and `x -o-> y`, for a simple role; sorted.
    fn pairs_into(&mut self, o: u32, filler: &Ext) -> Vec<(u32, u32)> {
        let mut out = Vec::new();
        let mut from = |y: u32| {
            // `y -s-> x` at `y` is `x -(s inverted)-> y`.
            out.extend(self.edges(y).iter().filter(|(s, _)| self.is_below(*s ^ 1, o)).map(|(_, x)| (*x, y)));
            if self.p.roles.reflexive[o as usize] {
                out.push((y, y));
            }
        };
        if filler.neg {
            (0..self.n).filter(|y| filler.has(*y)).for_each(&mut from);
        } else {
            filler.set.iter().copied().for_each(&mut from);
        }
        self.work[4] += out.len() as u64 + if filler.neg { self.n as u64 } else { filler.set.len() as u64 };
        out.sort_unstable();
        out.dedup();
        out
    }
    /// The elements with an `o`-path, in the least relation of `o`, into `filler`.
    fn exists(&mut self, o: u32, filler: &Ext) -> Result<Ext, String> {
        if self.p.roles.simple[o as usize] {
            let mut v: Vec<u32> = self.pairs_into(o, filler).into_iter().map(|(x, _)| x).collect();
            v.dedup();
            return Ok(Ext { neg: false, set: Rc::new(v) });
        }
        Ok(self.exists_many(o, std::slice::from_ref(filler))?.pop().expect("one filler, one result"))
    }
    /// [`Self::exists`] for up to [`BATCH`] fillers and one role that is not simple, in
    /// one search: bit `b` of the mask of (state, element) says that from this
    /// element in this state of the automaton of `o` an accepting run reaches
    /// filler `b`. Masks only grow; a pair is taken up again when its mask grew.
    fn exists_many(&mut self, o: u32, fillers: &[Ext]) -> Result<Vec<Ext>, String> {
        let nfa = self.p.roles.automaton(o)?;
        self.search(&nfa, fillers, false);
        let mut out: Vec<Vec<u32>> = vec![Vec::new(); fillers.len()];
        for (q, masks) in self.masks.iter_mut().enumerate().take(nfa.into.len()) {
            let accepts = nfa.starts[q];
            masks.take(|x, mask| {
                for (word, bits) in mask.iter().enumerate() {
                    let mut bits = if accepts { *bits } else { 0 };
                    while bits != 0 {
                        out[word * 64 + bits.trailing_zeros() as usize].push(x);
                        bits &= bits - 1;
                    }
                }
            });
        }
        self.work[5] += out.iter().map(|v| v.len() as u64).sum::<u64>();
        Ok(out.into_iter().map(Ext::pos).collect())
    }
    /// The search of [`Self::exists_many`]; the masks are left in `self.masks`.
    /// `inside`: only pairs (state, element) of `self.region` get a mask.
    fn search(&mut self, nfa: &Nfa, fillers: &[Ext], inside: bool) {
        assert!(fillers.len() <= BATCH);
        let n = self.n as usize;
        let region = std::mem::take(&mut self.region);
        if self.masks.len() < nfa.into.len() {
            self.masks.resize_with(nfa.into.len(), Masks::default);
        }
        // Pairs to take up: (state, element), each at most once at a time. Those of
        // a state with a table wait in `queue`, first come first served; those of
        // a state with an array are marked there and found by the sweeps below.
        let mut queue: VecDeque<(u32, u32)> = VecDeque::new();
        macro_rules! add {
            ($q:expr, $x:expr, $bits:expr) => {{
                let (q, x, bits): (u32, u32, &Mask) = ($q, $x, $bits);
                if !inside || region[q as usize][x as usize / 64] & (1u64 << (x % 64)) != 0 {
                    let masks = &mut self.masks[q as usize];
                    let table = masks.all.is_empty();
                    if masks.add(x, bits, n, &mut self.dense) && table {
                        queue.push_back((q, x));
                    }
                }
            }};
        }
        macro_rules! take_up {
            ($q:expr, $x:expr) => {{
                let (q, x): (u32, u32) = ($q, $x);
                self.work[1] += 1;
                let bits = self.masks[q as usize].take_up(x);
                let (lo, hi) = (self.offsets[x as usize] as usize, self.offsets[x as usize + 1] as usize);
                for i in lo..hi {
                    // `x -s-> w` listed at `x` is `w -(s inverted)-> x`.
                    let (letter, w) = (self.adj[i].0 ^ 1, self.adj[i].1);
                    for m in nfa.moves(q, letter) {
                        add!(m.1, w, &bits);
                    }
                }
            }};
        }
        for (b, filler) in fillers.iter().enumerate() {
            let mut bit = NO_BITS;
            bit[b / 64] = 1u64 << (b % 64);
            if filler.neg {
                for y in (0..self.n).filter(|y| filler.has(*y)) {
                    add!(nfa.end, y, &bit);
                }
            } else {
                for y in filler.set.iter() {
                    add!(nfa.end, *y, &bit);
                }
            }
        }
        self.work[0] += 1;
        // Until nothing waits. The order in which pairs are taken up does not
        // matter for the result (masks only grow, and a pair whose mask grew
        // waits again); the sweeps go down and up in turn because the elements
        // are numbered from the roots on and most edges lead to a higher number,
        // so that a pair has most of its bits when its turn comes.
        let mut down = true;
        loop {
            while let Some((q, x)) = queue.pop_front() {
                if self.masks[q as usize].waits(x) {
                    take_up!(q, x);
                }
            }
            let mut any = false;
            for q in 0..nfa.into.len() {
                let words = self.masks[q].waiting.len();
                for step in 0..words {
                    let at = if down { words - 1 - step } else { step };
                    loop {
                        let word = self.masks[q].waiting[at];
                        if word == 0 {
                            break;
                        }
                        let bit = if down { 63 - word.leading_zeros() } else { word.trailing_zeros() };
                        any = true;
                        take_up!(q as u32, at as u32 * 64 + bit);
                    }
                }
            }
            down = !down;
            if !any && queue.is_empty() {
                break;
            }
        }
        self.region = region;
    }
    /// Marks in `self.region` every pair (state, element) that a run of the
    /// automaton of `o` can be in after it began at an element of `targets`:
    /// begun in a state of `starts` (where the search of [`Self::search`], which
    /// goes backwards, accepts), it follows the moves and the edges forwards.
    ///
    /// Why a search may stay inside: the search gives bit `b` to (q0, x0) with
    /// q0 in `starts` exactly if there are pairs (q0, x0), .., (qk, xk) = (end, y),
    /// y in filler `b`, each got from the next by one step of the search. Read
    /// from the left these are the steps taken here, so if x0 is a target all
    /// of the pairs are marked, and a search that ignores unmarked pairs still
    /// gives every bit to every pair (q0, target). It gives no bit that the
    /// full search does not give, because it takes a subset of its steps.
    fn region(&mut self, o: u32, nfa: &Nfa, targets: &[&[u32]]) {
        let forward = match self.forward.get(&o) {
            Some(f) => f.clone(),
            None => {
                let mut f: Vec<Vec<(u32, u32)>> = vec![Vec::new(); nfa.into.len()];
                for (q, into) in nfa.into.iter().enumerate() {
                    for (letter, from) in into {
                        f[*from as usize].push((*letter, q as u32));
                    }
                }
                f.iter_mut().for_each(|v| v.sort_unstable());
                let f = Rc::new(f);
                self.forward.insert(o, f.clone());
                f
            }
        };
        let words = (self.n as usize).div_ceil(64);
        if self.region.len() < nfa.into.len() {
            self.region.resize_with(nfa.into.len(), Vec::new);
        }
        for bits in self.region.iter_mut().take(nfa.into.len()) {
            bits.clear();
            bits.resize(words, 0);
        }
        let mut stack: Vec<(u32, u32)> = Vec::new();
        let starts: Vec<u32> = (0..nfa.into.len() as u32).filter(|q| nfa.starts[*q as usize]).collect();
        for x in targets.iter().flat_map(|t| t.iter()) {
            for q in &starts {
                let word = &mut self.region[*q as usize][*x as usize / 64];
                if *word & (1u64 << (x % 64)) == 0 {
                    *word |= 1u64 << (x % 64);
                    stack.push((*q, *x));
                }
            }
        }
        while let Some((p, w)) = stack.pop() {
            self.work[7] += 1;
            let moves = &forward[p as usize];
            if moves.is_empty() {
                continue;
            }
            let (lo, hi) = (self.offsets[w as usize] as usize, self.offsets[w as usize + 1] as usize);
            for i in lo..hi {
                // `w -s-> x`: the letter of that step is `s`.
                let (s, x) = self.adj[i];
                let a = moves.partition_point(|m| m.0 < s);
                for m in moves[a..].iter().take_while(|m| m.0 == s) {
                    let word = &mut self.region[m.1 as usize][x as usize / 64];
                    if *word & (1u64 << (x % 64)) == 0 {
                        *word |= 1u64 << (x % 64);
                        stack.push((m.1, x));
                    }
                }
            }
        }
    }
    /// `A = N1 and .. and some r.F ..` (either side the class name `A`) with
    /// class names `N..` (at least one) and conjuncts `some r.F` with `r` not
    /// simple (at least one): `A`, those (oriented role, `F`), and the names.
    #[allow(clippy::type_complexity)]
    fn conjunction<'c>(
        &self,
        a: &'c Concept,
        b: &'c Concept,
    ) -> Option<(&'c Concept, Vec<(u32, &'c Concept)>, Vec<&'c Concept>)> {
        for (name, other) in [(a, b), (b, a)] {
            if !matches!(name, Concept::Name(_)) || !matches!(other, Concept::And(_)) {
                continue;
            }
            let (paths, rest) = right_side(&self.p.roles, &self.p.source.reg, other);
            if paths.is_empty() || rest.is_empty() || !rest.iter().all(|part| matches!(part, Concept::Name(_))) {
                continue;
            }
            return Some((name, paths.into_iter().map(|p| (p.0, p.2)).collect(), rest));
        }
        None
    }
    /// Evaluates, before anything else, the conjuncts `∃r.F` (`r` not simple)
    /// of two kinds of axioms only at the elements the axiom asks about, and
    /// keeps the elements at which the axiom fails for [`Self::axiom`]:
    ///
    /// * `A ⊑ .. ⊓ ∃r.F ⊓ ..` with a class name `A` (not one of few elements,
    ///   see [`Self::few`]): the axiom fails for this conjunct exactly at the
    ///   elements of `A` that are not in `∃r.F`. Only the elements of `A` are asked about.
    /// * `A ≡ N1 ⊓ .. ⊓ ∃r1.F1 ⊓ ..` ([`Self::conjunction`]): it fails exactly at
    ///   the elements of `A` outside some `Ni` or some `∃rj.Fj`, and at the
    ///   elements of all `Ni` outside `A` that are in every `∃rj.Fj`. Asked
    ///   about: the elements of `A`, and those of all `Ni` outside `A`.
    ///
    /// Nothing else changes: whether an asked element is in `∃r.F` is decided by
    /// the search of [`Self::exists_many`] with the same automaton, [`BATCH`]
    /// expressions of one role at a time; only the list of ALL elements of
    /// `∃r.F` is not written out, and with [`Mode::region`] the search leaves
    /// out pairs that no asked element can reach ([`Self::region`]).
    fn targeted(&mut self, axioms: &[Axiom]) -> Result<(), String> {
        self.plan = vec![Plan::Generic; axioms.len()];
        if !self.mode.targeted {
            return Ok(());
        }
        struct Job {
            axiom: usize,
            /// The elements asked about; for `narrow` those still in `alive`.
            target: Rc<Vec<u32>>,
            /// The elements of `alive[axiom]` outside the expression are dropped;
            /// otherwise the elements of `target` outside it fail.
            narrow: bool,
        }
        let n = self.n;
        let mut index: HashMap<(u32, &Concept), usize> = HashMap::new();
        let mut groups: Vec<(u32, &Concept, Vec<Job>)> = Vec::new();
        let mut alive: HashMap<usize, Vec<u32>> = HashMap::new();
        for (i, ax) in axioms.iter().enumerate() {
            let mut jobs: Vec<(u32, &Concept, Job)> = Vec::new();
            match ax {
                Axiom::SubClassOf(a, b) if matches!(a, Concept::Name(_)) && !self.few(a) => {
                    let (paths, _) = right_side(&self.p.roles, &self.p.source.reg, b);
                    if paths.is_empty() {
                        continue;
                    }
                    let target = self.ext(a)?;
                    if target.neg {
                        continue;
                    }
                    self.plan[i] = Plan::Paths;
                    for (o, _, filler) in paths {
                        jobs.push((o, filler, Job { axiom: i, target: target.set.clone(), narrow: false }));
                    }
                }
                Axiom::EquivalentClasses(a, b) if self.definition(a, b).is_none() => {
                    let Some((name, paths, rest)) = self.conjunction(a, b) else { continue };
                    let class = self.ext(name)?;
                    let mut all = Ext::all();
                    for part in rest {
                        all = and(&all, &self.ext(part)?);
                    }
                    if class.neg || all.neg {
                        continue;
                    }
                    self.plan[i] = Plan::Whole;
                    self.pre.insert(i, and(&class, &all.not()).members(n));
                    alive.insert(i, and(&all, &class.not()).members(n));
                    for (o, filler) in paths {
                        jobs.push((o, filler, Job { axiom: i, target: class.set.clone(), narrow: false }));
                        jobs.push((o, filler, Job { axiom: i, target: Rc::new(Vec::new()), narrow: true }));
                    }
                }
                _ => {}
            }
            for (o, filler, job) in jobs {
                let at = *index.entry((o, filler)).or_insert_with(|| {
                    groups.push((o, filler, Vec::new()));
                    groups.len() - 1
                });
                groups[at].2.push(job);
            }
        }
        drop(index);
        // By role; within a role in the order of the axioms.
        groups.sort_by_key(|g| g.0);
        let mut i = 0;
        while i < groups.len() {
            let mut j = i;
            while j < groups.len() && j - i < BATCH && groups[j].0 == groups[i].0 {
                j += 1;
            }
            let o = groups[i].0;
            // Expressions inside the fillers first, as in `ahead`.
            let mut found: Vec<(u32, &Concept)> = Vec::new();
            let mut seen: HashMap<&Concept, u32> = HashMap::new();
            for g in &groups[i..j] {
                walk(self, g.1, &mut found, &mut seen);
            }
            self.evaluate(found, &seen)?;
            let mut fillers = Vec::with_capacity(j - i);
            for g in &groups[i..j] {
                fillers.push(self.ext(g.1)?);
            }
            let nfa = self.p.roles.automaton(o)?;
            if self.masks.len() < nfa.into.len() {
                self.masks.resize_with(nfa.into.len(), Masks::default);
            }
            if self.mode.region {
                let mut targets: Vec<&[u32]> = Vec::new();
                for job in groups[i..j].iter().flat_map(|g| g.2.iter()) {
                    targets.push(if job.narrow { &alive[&job.axiom][..] } else { &job.target[..] });
                }
                self.region(o, &nfa, &targets);
            }
            self.search(&nfa, &fillers, self.mode.region);
            self.work[6] += 1;
            let starts: Vec<usize> = (0..nfa.into.len()).filter(|q| nfa.starts[*q]).collect();
            for (b, g) in groups[i..j].iter().enumerate() {
                let (word, bit) = (b / 64, 1u64 << (b % 64));
                let masks = &self.masks;
                let has = |x: u32| starts.iter().any(|q| masks[*q].get(x)[word] & bit != 0);
                for job in &g.2 {
                    if job.narrow {
                        let left = alive.get_mut(&job.axiom).expect("made with the job");
                        self.work[8] += left.len() as u64;
                        left.retain(|x| has(*x));
                    } else {
                        self.work[8] += job.target.len() as u64;
                        let failed = self.pre.entry(job.axiom).or_default();
                        failed.extend(job.target.iter().copied().filter(|x| !has(*x)));
                    }
                }
            }
            for masks in self.masks.iter_mut().take(nfa.into.len()) {
                masks.clear();
            }
            i = j;
        }
        // In every name and in every `∃r.F`, but not in the class.
        for (axiom, left) in alive {
            self.pre.entry(axiom).or_default().extend(left);
        }
        Ok(())
    }
    /// Is `c` a class name with at most [`SMALL`] elements?
    fn few(&self, c: &Concept) -> bool {
        match c {
            Concept::Name(name) if !name.starts_with("__") => {
                self.by_class.get(&self.p.source.reg.full_iri(name)).map_or(0, |set| set.len()) <= self.mode.small
            }
            _ => false,
        }
    }
    /// Is `a = b` a definition `A = G and ..` of a class name `A` (either side)
    /// with a class name `G` of few elements ([`Self::few`]) among the conjuncts
    /// and at least one conjunct `some r.F` with `r` not simple? Then: `A`, `G`,
    /// those (oriented role, `F`), and the other conjuncts without `G`.
    #[allow(clippy::type_complexity)]
    fn definition<'c>(
        &self,
        a: &'c Concept,
        b: &'c Concept,
    ) -> Option<(&'c Concept, &'c Concept, Vec<(u32, &'c Concept)>, Vec<&'c Concept>)> {
        for (name, other) in [(a, b), (b, a)] {
            if !matches!(name, Concept::Name(_)) || !matches!(other, Concept::And(_)) {
                continue;
            }
            let (paths, mut rest) = right_side(&self.p.roles, &self.p.source.reg, other);
            let Some(at) = rest.iter().position(|part| self.few(part)) else { continue };
            if paths.is_empty() {
                continue;
            }
            let genus = rest.remove(at);
            return Some((name, genus, paths.into_iter().map(|p| (p.0, p.2)).collect(), rest));
        }
        None
    }
    /// Has `x` an `o`-path into `filler`? For a role that is not simple. The
    /// search goes from `x` and ends at the first element of `filler`: `x` has
    /// an `o`-path to `y` exactly if `y` has a path of the inverse of `o` to `x`
    /// (the productions of a role and of its inverse are mirror images).
    fn reaches(&mut self, o: u32, x: u32, filler: &Ext) -> Result<bool, String> {
        let nfa = self.p.roles.automaton(o ^ 1)?;
        let mut seen: FxHashSet<(u32, u32)> = FxHashSet::default();
        let mut queue: VecDeque<(u32, u32)> = VecDeque::new();
        seen.insert((nfa.end, x));
        queue.push_back((nfa.end, x));
        self.work[2] += 1;
        while let Some((q, y)) = queue.pop_front() {
            self.work[3] += 1;
            if nfa.starts[q as usize] && filler.has(y) {
                return Ok(true);
            }
            for &(s, w) in self.edges(y) {
                for m in nfa.moves(q, s ^ 1) {
                    if seen.insert((m.1, w)) {
                        queue.push_back((m.1, w));
                    }
                }
            }
        }
        Ok(false)
    }
    /// Evaluates the quantified expressions over roles that are not simple in
    /// the axioms that come next (`axioms`, the first of them number `first`),
    /// [`BATCH`] with the same role at a time, and keeps the
    /// values where [`Self::ext`] looks for them. Only saves time: an expression
    /// not found there is evaluated on its own.
    fn ahead(&mut self, first: usize, axioms: &[Axiom], assertions: bool) -> Result<(), String> {
        // (depth of nesting, expression), each once; and how often each is met here.
        let mut found: Vec<(u32, &Concept)> = Vec::new();
        let mut seen: HashMap<&Concept, u32> = HashMap::new();
        for (i, ax) in axioms.iter().enumerate() {
            let plan = self.plan[first + i];
            match ax {
                _ if plan == Plan::Whole => {}
                Axiom::SubClassOf(a, b) => {
                    walk(self, a, &mut found, &mut seen);
                    let (paths, rest) = right_side(&self.p.roles, &self.p.source.reg, b);
                    let few = self.few(a);
                    // Done by `targeted`: nothing of them is asked for any more.
                    let paths = if plan == Plan::Paths { Vec::new() } else { paths };
                    for part in paths.iter().map(|p| if few { p.2 } else { p.1 }).chain(rest) {
                        walk(self, part, &mut found, &mut seen);
                    }
                }
                Axiom::EquivalentClasses(a, b) if self.definition(a, b).is_some() => {
                    let (_, _, paths, rest) = self.definition(a, b).expect("just seen");
                    for part in paths.iter().map(|p| p.1).chain(rest) {
                        walk(self, part, &mut found, &mut seen);
                    }
                }
                Axiom::EquivalentClasses(a, b) | Axiom::DisjointClasses(a, b) => {
                    walk(self, a, &mut found, &mut seen);
                    walk(self, b, &mut found, &mut seen);
                }
                Axiom::ConceptAssertion(a, _) if assertions => {
                    walk(self, a, &mut found, &mut seen);
                }
                _ => {}
            }
        }
        self.evaluate(found, &seen)
    }
    /// The second half of [`Self::ahead`]: evaluates what [`walk`] found.
    fn evaluate(&mut self, found: Vec<(u32, &Concept)>, seen: &HashMap<&Concept, u32>) -> Result<(), String> {
        // Inner expressions first; then by role.
        let mut keyed: Vec<(u32, u32, &Concept)> = Vec::with_capacity(found.len());
        for (depth, c) in found {
            let (Concept::Exists(role, _) | Concept::Forall(role, _)) = c else { unreachable!() };
            keyed.push((depth, self.role(role)?, c));
        }
        keyed.sort_by_key(|k| (k.0, k.1));
        let mut i = 0;
        while i < keyed.len() {
            let mut j = i;
            while j < keyed.len() && j - i < BATCH && (keyed[j].0, keyed[j].1) == (keyed[i].0, keyed[i].1) {
                j += 1;
            }
            let mut fillers = Vec::with_capacity(j - i);
            for (_, _, c) in &keyed[i..j] {
                fillers.push(match c {
                    Concept::Exists(_, x) => self.ext(x)?,
                    Concept::Forall(_, x) => self.ext(x)?.not(),
                    _ => unreachable!(),
                });
            }
            let values = self.exists_many(keyed[i].1, &fillers)?;
            for ((_, _, c), value) in keyed[i..j].iter().zip(values) {
                let value = if matches!(c, Concept::Forall(..)) { value.not() } else { value };
                let uses = self.p.uses.get(*c).copied().unwrap_or(0).max(seen[*c]);
                self.memo.insert((*c).clone(), (value, uses));
            }
            i = j;
        }
        Ok(())
    }
    /// The elements with at least `k` different `o`-neighbours in `filler`.
    fn at_least(&mut self, k: i64, role: &Role, c: &Concept) -> Result<Ext, String> {
        if k <= 0 {
            return Ok(Ext::all());
        }
        let o = self.role(role)?;
        let filler = self.ext(c)?;
        if k == 1 {
            return self.exists(o, &filler);
        }
        self.simple(o, "a number restriction")?;
        let pairs = self.pairs_into(o, &filler);
        let mut out = Vec::new();
        let mut i = 0;
        while i < pairs.len() {
            let mut j = i;
            while j < pairs.len() && pairs[j].0 == pairs[i].0 {
                j += 1;
            }
            if (j - i) as i64 >= k {
                out.push(pairs[i].0);
            }
            i = j;
        }
        Ok(Ext { neg: false, set: Rc::new(out) })
    }
    fn ext(&mut self, c: &Concept) -> Result<Ext, String> {
        if quantified(c) {
            let known = self.memo.get_mut(c).map(|(e, left)| {
                *left -= 1;
                (e.clone(), *left == 0)
            });
            if let Some((e, last)) = known {
                if last {
                    self.memo.remove(c);
                }
                return Ok(e);
            }
        }
        let e = match c {
            Concept::Top => Ext::all(),
            Concept::Bottom => Ext::pos(Vec::new()),
            Concept::Name(name) => {
                if name.starts_with("__") {
                    return Err(format!("internal class {name}"));
                }
                let full = self.p.source.reg.full_iri(name);
                match self.by_class.get(&full) {
                    Some(set) => Ext { neg: false, set: set.clone() },
                    None => Ext::pos(Vec::new()),
                }
            }
            Concept::Nominal(_) => return Err("a nominal".into()),
            Concept::Not(x) => self.ext(x)?.not(),
            Concept::And(xs) => {
                let mut acc = Ext::all();
                for x in xs {
                    acc = and(&acc, &self.ext(x)?);
                }
                acc
            }
            Concept::Or(xs) => {
                let mut acc = Ext::all();
                for x in xs {
                    acc = and(&acc, &self.ext(x)?.not());
                }
                acc.not()
            }
            Concept::Exists(role, x) => self.at_least(1, role, x)?,
            Concept::Forall(role, x) => {
                let o = self.role(role)?;
                let outside = self.ext(x)?.not();
                self.exists(o, &outside)?.not()
            }
            Concept::AtLeast(k, role, x) => self.at_least(*k, role, x)?,
            Concept::AtMost(k, role, x) => self.at_least(k + 1, role, x)?.not(),
            Concept::HasSelf(role) => {
                let o = self.role(role)?;
                self.simple(o, "Self")?;
                if self.p.roles.reflexive[o as usize] {
                    Ext::all()
                } else {
                    let own = |x: &u32| self.edges(*x).iter().any(|(s, y)| y == x && self.is_below(*s, o));
                    Ext { neg: false, set: Rc::new((0..self.n).filter(own).collect()) }
                }
            }
        };
        if quantified(c) {
            let uses = self.p.uses.get(c).copied().unwrap_or(1);
            if uses > 1 {
                self.memo.insert(c.clone(), (e.clone(), uses - 1));
            }
        }
        Ok(e)
    }
    fn element(&self, individual: &str) -> Result<u32, String> {
        let full = self.p.source.reg.full_iri(individual);
        self.individuals.get(&full).copied().ok_or_else(|| format!("individual {full} has no element"))
    }
    /// The elements at which the axiom fails.
    fn axiom(&mut self, at: usize, ax: &Axiom, assertions: bool) -> Result<Vec<u32>, String> {
        let n = self.n;
        let plan = self.plan[at];
        if plan == Plan::Whole {
            return Ok(self.pre.remove(&at).unwrap_or_default());
        }
        let p = self.p;
        let reg = &p.source.reg;
        let named = |this: &Self, name: &str| this.p.roles.oriented(reg, name, false);
        let sources = |pairs: Vec<(u32, u32)>| pairs.into_iter().map(|(x, _)| x).collect::<Vec<u32>>();
        Ok(match ax {
            Axiom::SubClassOf(c, d) => {
                let few = self.few(c);
                let c = self.ext(c)?;
                let (paths, rest) = right_side(&p.roles, reg, d);
                let mut failed = Vec::new();
                for part in rest {
                    let part = self.ext(part)?;
                    failed.extend(and(&c, &part.not()).members(n));
                }
                if plan == Plan::Paths {
                    failed.extend(self.pre.remove(&at).unwrap_or_default());
                }
                for (o, part, filler) in paths {
                    if plan == Plan::Paths {
                        continue;
                    }
                    if !few {
                        let part = self.ext(part)?;
                        failed.extend(and(&c, &part.not()).members(n));
                        continue;
                    }
                    let filler = self.ext(filler)?;
                    for x in c.set.iter() {
                        if !self.reaches(o, *x, &filler)? {
                            failed.push(*x);
                        }
                    }
                }
                failed
            }
            Axiom::EquivalentClasses(c, d) => {
                if let Some((name, genus, paths, rest)) = self.definition(c, d) {
                    // `A = G and R.. and some r.F..` with few elements in G: `A` has
                    // to be the elements of G with the rest, and nothing outside G.
                    let (a, g) = (self.ext(name)?, self.ext(genus)?);
                    let mut failed = and(&a, &g.not()).members(n);
                    let mut rests = Vec::with_capacity(rest.len());
                    for part in rest {
                        rests.push(self.ext(part)?);
                    }
                    let mut fillers = Vec::with_capacity(paths.len());
                    for (o, filler) in paths {
                        fillers.push((o, self.ext(filler)?));
                    }
                    for x in g.set.iter() {
                        let mut holds = rests.iter().all(|e| e.has(*x));
                        for (o, filler) in &fillers {
                            holds = holds && self.reaches(*o, *x, filler)?;
                        }
                        if holds != a.has(*x) {
                            failed.push(*x);
                        }
                    }
                    failed
                } else {
                    let (c, d) = (self.ext(c)?, self.ext(d)?);
                    union(&and(&c, &d.not()).members(n), &and(&d, &c.not()).members(n))
                }
            }
            Axiom::DisjointClasses(c, d) => {
                let (c, d) = (self.ext(c)?, self.ext(d)?);
                and(&c, &d).members(n)
            }
            // True by the definition of the interpretation (see the head of this file).
            Axiom::RoleInclusion(..)
            | Axiom::RoleChain(..)
            | Axiom::TransitiveRole(_)
            | Axiom::SymmetricRole(_)
            | Axiom::ReflexiveRole(_)
            | Axiom::InverseRoles(..) => Vec::new(),
            Axiom::AsymmetricRole(r) => {
                let o = named(self, r)?;
                self.simple(o, "asymmetry")?;
                let pairs = self.pairs(o);
                sources(pairs.iter().copied().filter(|(x, y)| pairs.binary_search(&(*y, *x)).is_ok()).collect())
            }
            Axiom::IrreflexiveRole(r) => {
                let o = named(self, r)?;
                self.simple(o, "irreflexivity")?;
                sources(self.pairs(o).into_iter().filter(|(x, y)| x == y).collect())
            }
            Axiom::DisjointRoles(r, s) => {
                let (o, q) = (named(self, r)?, named(self, s)?);
                self.simple(o, "disjointness")?;
                self.simple(q, "disjointness")?;
                let other = self.pairs(q);
                sources(self.pairs(o).into_iter().filter(|p| other.binary_search(p).is_ok()).collect())
            }
            Axiom::FunctionalRole(r) | Axiom::InverseFunctionalRole(r) => {
                let mut o = named(self, r)?;
                if matches!(ax, Axiom::InverseFunctionalRole(_)) {
                    o ^= 1;
                }
                self.simple(o, "functionality")?;
                let pairs = self.pairs(o);
                pairs.windows(2).filter(|w| w[0].0 == w[1].0).map(|w| w[0].0).collect()
            }
            Axiom::Rule(..) | Axiom::DataRule(..) => return Err("rules".into()),
            _ if !assertions => Vec::new(),
            Axiom::ConceptAssertion(c, a) => {
                let x = self.element(a)?;
                if self.ext(c)?.has(x) { Vec::new() } else { vec![x] }
            }
            Axiom::RoleAssertion(r, a, b) | Axiom::NegativeRoleAssertion(r, a, b) => {
                let positive = matches!(ax, Axiom::RoleAssertion(..));
                let o = named(self, r)?;
                let (x, y) = (self.element(a)?, self.element(b)?);
                let holds = self.exists(o, &Ext::pos(vec![y]))?.has(x);
                if holds == positive { Vec::new() } else { vec![x] }
            }
            Axiom::SameIndividual(a, b) | Axiom::DifferentIndividuals(a, b) => {
                let same = matches!(ax, Axiom::SameIndividual(..));
                let (x, y) = (self.element(a)?, self.element(b)?);
                if (x == y) == same { Vec::new() } else { vec![x] }
            }
        })
    }
}

/// Up to so many elements on the left of `C ⊑ ∃r.F` are looked at one by one.
const SMALL: usize = 2000;

/// So many axioms are looked at together for expressions to evaluate in one search.
const AHEAD: usize = 2048;

/// The result of [`check`].
pub(crate) struct Found {
    /// The elements at which a source axiom fails, sorted. None: a model.
    pub failed: Vec<u32>,
    /// The first axiom that fails, for a message.
    pub first: Option<String>,
    /// Where the time went, for a message.
    pub work: String,
}

/// The elements at which a source axiom fails in the structure; none: the
/// structure is a model of the source. Without `assertions` the axioms about
/// individuals are left out. `Err`: the check cannot decide.
pub(crate) fn check(p: &Prepared, s: Structure, assertions: bool) -> Result<Found, String> {
    check_with(p, s, assertions, Mode::from_env())
}
/// [`check`] with the way to go about it given.
pub(crate) fn check_with(p: &Prepared, s: Structure, assertions: bool, mode: Mode) -> Result<Found, String> {
    let n = s.n;
    if n == 0 {
        return Err("no elements: a model has a domain that is not empty".into());
    }
    let mut ck = Checker::new(p, s, mode)?;
    let mut found = Found { failed: Vec::new(), first: None, work: String::new() };
    // Seconds: looking ahead, subclass axioms, equivalences, the other axioms, asked elements only.
    let mut seconds = [0f64; 5];
    let start = std::time::Instant::now();
    ck.targeted(&p.source.axioms)?;
    seconds[4] = start.elapsed().as_secs_f64();
    for (i, ax) in p.source.axioms.iter().enumerate() {
        let start = std::time::Instant::now();
        if i % AHEAD == 0 {
            let next = &p.source.axioms[i..(i + AHEAD).min(p.source.axioms.len())];
            ck.ahead(i, next, assertions)?;
            seconds[0] += start.elapsed().as_secs_f64();
        }
        let start = std::time::Instant::now();
        let at = ck.axiom(i, ax, assertions)?;
        let kind = match ax {
            Axiom::SubClassOf(..) => 1,
            Axiom::EquivalentClasses(..) => 2,
            _ => 3,
        };
        seconds[kind] += start.elapsed().as_secs_f64();
        if !at.is_empty() && found.first.is_none() {
            let mut text = format!("{ax:?}");
            if text.len() > 300 {
                let cut = (0..=300).rev().find(|i| text.is_char_boundary(*i)).unwrap_or(0);
                text.truncate(cut);
            }
            found.first = Some(text);
        }
        found.failed.extend(at);
        if found.failed.len() > 4 * n as usize + 1024 {
            found.failed.sort_unstable();
            found.failed.dedup();
        }
    }
    found.failed.sort_unstable();
    found.failed.dedup();
    found.work = format!(
        "asked elements {:.1} s, ahead {:.1} s, subclass {:.1} s, equivalent {:.1} s, other {:.1} s; {} searches took up {} pairs and found {} members; of them {} for {} asked elements, {} pairs in their regions; {} searches from one element saw {} pairs; {} pairs of simple roles",
        seconds[4], seconds[0], seconds[1], seconds[2], seconds[3], ck.work[0], ck.work[1], ck.work[5], ck.work[6], ck.work[8], ck.work[7], ck.work[2], ck.work[3], ck.work[4]
    );
    Ok(found)
}

/// The same question answered the plain way: every role relation is written
/// out (the least relations, by applying the Horn role axioms until nothing
/// changes) and `model_check` evaluates every axiom, the role axioms included.
/// `Ok(true)`: a model. For small structures; the reference for [`check`].
pub(crate) fn check_explicit(source: &Source, s: &Structure, assertions: bool) -> Result<bool, String> {
    let reg = &source.reg;
    let mut rel: HashMap<String, HashSet<(usize, usize)>> = HashMap::new();
    for (r, x, y) in &s.edges {
        rel.entry(s.roles[*r as usize].clone()).or_default().insert((*x as usize, *y as usize));
    }
    // (role, inverted) of an internal role name.
    let role = |name: &str| -> Result<(String, bool), String> {
        let (base, inverse) = base_name(name)?;
        Ok((reg.full_iri(base), inverse))
    };
    fn pairs(rel: &HashMap<String, HashSet<(usize, usize)>>, r: &(String, bool)) -> Vec<(usize, usize)> {
        let all = rel.get(&r.0).into_iter().flatten();
        all.map(|(x, y)| if r.1 { (*y, *x) } else { (*x, *y) }).collect()
    }
    fn add(rel: &mut HashMap<String, HashSet<(usize, usize)>>, r: &(String, bool), new: Vec<(usize, usize)>) -> bool {
        let set = rel.entry(r.0.clone()).or_default();
        let mut changed = false;
        for (x, y) in new {
            changed |= set.insert(if r.1 { (y, x) } else { (x, y) });
        }
        changed
    }
    let compose = |a: &[(usize, usize)], b: &[(usize, usize)]| -> Vec<(usize, usize)> {
        let mut from: HashMap<usize, Vec<usize>> = HashMap::new();
        b.iter().for_each(|(y, z)| from.entry(*y).or_default().push(*z));
        a.iter().flat_map(|(x, y)| from.get(y).into_iter().flatten().map(|z| (*x, *z))).collect()
    };
    loop {
        let mut changed = false;
        for ax in &source.axioms {
            match ax {
                Axiom::RoleInclusion(a, b) => {
                    let new = pairs(&rel, &role(a)?);
                    changed |= add(&mut rel, &role(b)?, new);
                }
                Axiom::InverseRoles(a, b) => {
                    let (a, b) = (role(a)?, role(b)?);
                    let (turned_a, turned_b) = ((a.0.clone(), !a.1), (b.0.clone(), !b.1));
                    let new = pairs(&rel, &a);
                    changed |= add(&mut rel, &turned_b, new);
                    let new = pairs(&rel, &b);
                    changed |= add(&mut rel, &turned_a, new);
                }
                Axiom::SymmetricRole(a) => {
                    let a = role(a)?;
                    let new = pairs(&rel, &(a.0.clone(), !a.1));
                    changed |= add(&mut rel, &a, new);
                }
                Axiom::TransitiveRole(a) => {
                    let a = role(a)?;
                    let p = pairs(&rel, &a);
                    changed |= add(&mut rel, &a, compose(&p, &p));
                }
                Axiom::ReflexiveRole(a) => {
                    changed |= add(&mut rel, &role(a)?, (0..s.n as usize).map(|x| (x, x)).collect());
                }
                Axiom::RoleChain(chain, head) => {
                    let mut all: Option<Vec<(usize, usize)>> = None;
                    for c in chain {
                        let next = pairs(&rel, &role(c)?);
                        all = Some(match all {
                            None => next,
                            Some(p) => compose(&p, &next),
                        });
                    }
                    changed |= add(&mut rel, &role(head)?, all.unwrap_or_default());
                }
                _ => {}
            }
            if rel.values().map(HashSet::len).sum::<usize>() > 20_000_000 {
                return Err("the role relations are too large to write out".into());
            }
        }
        if !changed {
            break;
        }
    }
    let mut m = model_check::Interpretation { n: s.n as usize, labels: vec![HashSet::new(); s.n as usize], ..Default::default() };
    for (name, members) in s.classes.iter().zip(&s.members) {
        for x in members {
            m.labels[*x as usize].insert(name.clone());
        }
    }
    for (name, set) in rel {
        let mut v: Vec<(usize, usize)> = set.into_iter().collect();
        v.sort_unstable();
        m.edges.insert(name, v);
    }
    for (name, x) in &s.individuals {
        m.individuals.insert(name.clone(), *x as usize);
    }
    let abox = |ax: &Axiom| {
        matches!(
            ax,
            Axiom::ConceptAssertion(..)
                | Axiom::RoleAssertion(..)
                | Axiom::NegativeRoleAssertion(..)
                | Axiom::SameIndividual(..)
                | Axiom::DifferentIndividuals(..)
        )
    };
    let axioms = source.axioms.iter().filter(|ax| assertions || !abox(ax));
    match model_check::check_axioms(&source.reg, axioms, &m) {
        model_check::Verdict::Model => Ok(true),
        model_check::Verdict::NotModel(_) => Ok(false),
        model_check::Verdict::Unchecked(why) => Err(why),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn structure(n: u32, labels: &[(u32, &str)], edges: &[(&str, u32, u32)]) -> Structure {
        let mut s = Structure { n, ..Structure::default() };
        for (x, c) in labels {
            let name = format!("urn:{c}");
            let i = s.classes.iter().position(|k| *k == name).unwrap_or_else(|| {
                s.classes.push(name);
                s.members.push(Vec::new());
                s.classes.len() - 1
            });
            s.members[i].push(*x);
        }
        for (r, x, y) in edges {
            let name = format!("urn:{r}");
            let i = s.roles.iter().position(|k| *k == name).unwrap_or_else(|| {
                s.roles.push(name);
                s.roles.len() - 1
            });
            s.edges.push((i as u32, *x, *y));
        }
        s
    }
    /// Both checks; they must agree. `None`: both decline.
    fn both(ontology: &str, s: &Structure) -> Option<bool> {
        let source = model_check::parse_source(&format!("Ontology(<urn:t>\n{ontology}\n)")).unwrap();
        // Every way of going about it: the same elements fail.
        let modes = [(true, true, 0), (true, true, 2000), (true, false, 0), (false, false, 0), (false, false, 2000)]
            .map(|(targeted, region, small)| Mode { targeted, region, small });
        let run = |mode: Mode| prepare(&source).and_then(|p| check_with(&p, s.clone(), true, mode)).map(|v| v.failed);
        let first = run(modes[0]);
        for mode in &modes[1..] {
            if let (Ok(a), Ok(b)) = (&first, run(*mode)) {
                assert_eq!(*a, b, "{mode:?} on {ontology}");
            }
        }
        let fast = first.map(|failed| failed.is_empty());
        let plain = check_explicit(&source, s, true);
        match (fast, plain) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a, b, "the two checks differ on {ontology}");
                Some(a)
            }
            (Err(_), _) => None,
            (Ok(a), Err(why)) => panic!("only the plain check declines ({why}); the other says {a}"),
        }
    }

    #[test]
    fn transitivity_read_through_an_inverse() {
        // Defect D3 of the review: x r y r z, z in C; r transitive, inverse of r below s.
        let ont = "TransitiveObjectProperty(<urn:r>)\n\
            SubObjectPropertyOf(ObjectInverseOf(<urn:r>) <urn:s>)\n\
            SubClassOf(<urn:A> ObjectSomeValuesFrom(<urn:r> ObjectSomeValuesFrom(<urn:r> <urn:C>)))\n\
            SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(<urn:s>) <urn:C>) <urn:B>)";
        let edges = [("r", 0, 1), ("r", 1, 2)];
        // Without B at the first two elements this is the structure the defect accepted.
        assert_eq!(both(ont, &structure(3, &[(0, "A"), (2, "C")], &edges)), Some(false));
        assert_eq!(both(ont, &structure(3, &[(0, "A"), (0, "B"), (1, "B"), (2, "C")], &edges)), Some(true));
    }

    #[test]
    fn many_expressions_over_one_role_in_one_search() {
        // A path of 150 elements, r transitive, 700 classes each at one element: the expressions
        // `some r Ci` fill more than one search and every word of a mask. Di is put exactly where it has to be.
        let mut ont = String::from("TransitiveObjectProperty(<urn:r>)\nSubObjectPropertyOf(<urn:e> <urn:r>)\n");
        let mut s = Structure { n: 150, roles: vec!["urn:e".into()], ..Structure::default() };
        s.edges = (0..149).map(|x| (0, x, x + 1)).collect();
        for i in 0..700u32 {
            ont += &format!("EquivalentClasses(<urn:D{i}> ObjectSomeValuesFrom(<urn:r> <urn:C{i}>))\n");
            let at = (i * 37) % 150;
            s.classes.extend([format!("urn:C{i}"), format!("urn:D{i}")]);
            s.members.extend([vec![at], (0..at).collect()]);
        }
        assert_eq!(both(&ont, &s), Some(true));
        for (class, x) in [(2 * 70 + 1, 3), (2 * 5 + 1, 0), (2 * 99 + 1, 60), (2 * 511 + 1, 7), (2 * 512 + 1, 0), (2 * 699 + 1, 20)] {
            let mut wrong = s.clone();
            let members = &mut wrong.members[class];
            match members.iter().position(|y| *y == x) {
                Some(i) => drop(members.remove(i)),
                None => members.push(x),
            }
            assert_eq!(both(&ont, &wrong), Some(false));
        }
    }

    /// Reviewer finding F1 of 2.1.5: these structures passed the check.
    #[test]
    fn a_member_of_a_class_disjoint_from_itself_is_refused() {
        const THING: &str = "<http://www.w3.org/2002/07/owl#Thing>";
        let with = |members: Vec<u32>| Structure {
            n: 2,
            classes: vec!["urn:A".into(), "urn:B".into()],
            members: vec![members, vec![1]],
            ..Structure::default()
        };
        for ont in [
            format!("DisjointClasses(<urn:A> ObjectIntersectionOf(<urn:A> {THING}) <urn:B>)"),
            "DisjointClasses(<urn:A> ObjectUnionOf(<urn:A> <http://www.w3.org/2002/07/owl#Nothing>))".to_string(),
            "DisjointClasses(<urn:A> ObjectIntersectionOf(<urn:A> <urn:A>))".to_string(),
            format!("DisjointUnion(<urn:B> <urn:A> ObjectIntersectionOf(<urn:A> {THING}))\nSubClassOf(<urn:A> <urn:B>)"),
        ] {
            assert_eq!(both(&ont, &with(vec![0])), Some(false), "{ont}");
            if !ont.contains("DisjointUnion") {
                assert_eq!(both(&ont, &with(vec![])), Some(true), "{ont}");
            }
        }
        // A repeated operand is one operand: this is a model.
        assert_eq!(both("DisjointClasses(<urn:A> <urn:A> <urn:B>)", &with(vec![0])), Some(true));
    }

    #[test]
    fn asked_elements_only_still_refuses_every_violation() {
        // A path 0 -> 1 -> .. -> 99 of e-edges, e below the transitive r. For 200 classes Ci at one
        // element each: Ai below `some r Ci`, and Di = G and `some r Ci` and `some r T` (T at 99, G at the even elements).
        // The structure is a model; each single change below is one violation of one axiom at one element.
        let mut ont = String::from("TransitiveObjectProperty(<urn:r>)\nSubObjectPropertyOf(<urn:e> <urn:r>)\n");
        let mut s = Structure { n: 100, roles: vec!["urn:e".into()], ..Structure::default() };
        s.edges = (0..99).map(|x| (0, x, x + 1)).collect();
        s.classes.extend(["urn:G".to_string(), "urn:T".to_string()]);
        s.members.extend([(0..100).filter(|x| x % 2 == 0).collect::<Vec<u32>>(), vec![99]]);
        for i in 0..200u32 {
            ont += &format!("SubClassOf(<urn:A{i}> ObjectSomeValuesFrom(<urn:r> <urn:C{i}>))\n");
            ont += &format!(
                "EquivalentClasses(<urn:D{i}> ObjectIntersectionOf(<urn:G> ObjectSomeValuesFrom(<urn:r> <urn:C{i}>) ObjectSomeValuesFrom(<urn:r> <urn:T>)))\n"
            );
            let at = 1 + (i * 37) % 99;
            s.classes.extend([format!("urn:C{i}"), format!("urn:A{i}"), format!("urn:D{i}")]);
            s.members.extend([vec![at], (0..at).filter(|x| x % 3 == 0).collect(), (0..at).filter(|x| x % 2 == 0).collect()]);
        }
        assert_eq!(both(&ont, &s), Some(true));
        let class = |i: usize, kind: usize| 2 + 3 * i + kind;
        let at = |i: usize| 1 + (i as u32 * 37) % 99;
        for i in [0usize, 5, 63, 64, 70, 128, 199] {
            let (a, d) = (class(i, 1), class(i, 2));
            // An element of Ai at or behind Ci; an element of Di outside G; one behind Ci; an element of G before Ci that is not in Di.
            let mut changes: Vec<(usize, u32, bool)> = vec![(a, at(i), true), (d, at(i) | 1, true)];
            if at(i) + 2 < 100 {
                changes.push((d, (at(i) + 2) & !1, true));
            }
            changes.extend(s.members[d].first().map(|x| (d, *x, false)));
            for (class, x, add) in changes {
                let mut wrong = s.clone();
                let members = &mut wrong.members[class];
                match (members.iter().position(|y| *y == x), add) {
                    (None, true) => members.push(x),
                    (Some(p), false) => drop(members.remove(p)),
                    _ => continue,
                }
                assert_eq!(both(&ont, &wrong), Some(false), "class {} element {x} add {add}", wrong.classes[class]);
            }
        }
        // T taken away: every Di with an element fails.
        let mut wrong = s.clone();
        wrong.members[1].clear();
        assert_eq!(both(&ont, &wrong), Some(false));
    }

    #[test]
    fn definitions_checked_from_the_genus() {
        // A = G and some r.C (r transitive): G at 0..=3, C at 2, edges 0 -> 1 -> 2 and 4 -> 2.
        let ont = "TransitiveObjectProperty(<urn:r>)\n\
            EquivalentClasses(<urn:A> ObjectIntersectionOf(<urn:G> ObjectSomeValuesFrom(<urn:r> <urn:C>)))";
        let edges = [("r", 0, 1), ("r", 1, 2), ("r", 4, 2)];
        let with = |a: &[u32]| {
            let mut labels = vec![(0, "G"), (1, "G"), (2, "G"), (3, "G"), (2, "C")];
            labels.extend(a.iter().map(|x| (*x, "A")));
            structure(5, &labels, &edges)
        };
        assert_eq!(both(ont, &with(&[0, 1])), Some(true));
        assert_eq!(both(ont, &with(&[0])), Some(false));
        assert_eq!(both(ont, &with(&[0, 1, 2])), Some(false));
        assert_eq!(both(ont, &with(&[0, 1, 3])), Some(false));
        // 4 reaches C but is not in G.
        assert_eq!(both(ont, &with(&[0, 1, 4])), Some(false));
        assert_eq!(both(ont, &with(&[])), Some(false));
        // The name on the right, and a third conjunct: only 0 is in D.
        let three = "TransitiveObjectProperty(<urn:r>)\n\
            EquivalentClasses(ObjectIntersectionOf(ObjectSomeValuesFrom(<urn:r> <urn:C>) <urn:D> <urn:G>) <urn:A>)";
        let with = |a: &[u32]| {
            let mut labels = vec![(0, "G"), (1, "G"), (2, "G"), (3, "G"), (2, "C"), (0, "D"), (3, "D")];
            labels.extend(a.iter().map(|x| (*x, "A")));
            structure(5, &labels, &edges)
        };
        assert_eq!(both(three, &with(&[0])), Some(true));
        assert_eq!(both(three, &with(&[0, 1])), Some(false));
        assert_eq!(both(three, &with(&[])), Some(false));
        assert_eq!(both(three, &with(&[0, 3])), Some(false));
    }

    #[test]
    fn chains_left_right_and_nested() {
        let edges = [("p", 0, 1), ("q", 1, 2), ("p", 2, 3), ("q", 3, 4)];
        let labels = [(4, "C")];
        // q after anything below t stays below t; p is below t.
        let left = "SubObjectPropertyOf(<urn:p> <urn:t>)\n\
            SubObjectPropertyOf(ObjectPropertyChain(<urn:t> <urn:q>) <urn:t>)\n\
            SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:C>) <urn:B>)";
        // The words of t are p q*. Only 2 -p-> 3 -q-> 4 leads into C.
        assert_eq!(both(left, &structure(5, &labels, &edges)), Some(false));
        assert_eq!(both(left, &structure(5, &[(4, "C"), (2, "B")], &edges)), Some(true));
        let right = "SubObjectPropertyOf(<urn:q> <urn:t>)\n\
            SubObjectPropertyOf(ObjectPropertyChain(<urn:p> <urn:t>) <urn:t>)\n\
            SubClassOf(ObjectSomeValuesFrom(<urn:t> <urn:C>) <urn:B>)";
        // p* q into 4: from 3 (q) and from 2 (p q).
        assert_eq!(both(right, &structure(5, &[(4, "C"), (3, "B")], &edges)), Some(false));
        assert_eq!(both(right, &structure(5, &[(4, "C"), (3, "B"), (2, "B")], &edges)), Some(true));
        let nested = "TransitiveObjectProperty(<urn:p>)\nSubObjectPropertyOf(<urn:q> <urn:p>)\n\
            SubObjectPropertyOf(ObjectPropertyChain(<urn:p> ObjectInverseOf(<urn:p>)) <urn:u>)\n\
            SubClassOf(<urn:C> ObjectAllValuesFrom(ObjectInverseOf(<urn:u>) <urn:B>))";
        // u(x, 0) for every x with a p-path to something that 0 has a p-path to: 0, 1, 2, 3.
        let all_b = [(0, "C"), (0, "B"), (1, "B"), (2, "B"), (3, "B")];
        assert_eq!(both(nested, &structure(5, &all_b, &edges)), Some(true));
        assert_eq!(both(nested, &structure(5, &all_b[..4], &edges)), Some(false));
    }

    #[test]
    fn counting_self_and_role_axioms() {
        let ont = "SubClassOf(<urn:A> ObjectMinCardinality(2 <urn:r> <urn:C>))\n\
            SubClassOf(<urn:A> ObjectMaxCardinality(2 <urn:s>))\n\
            SubObjectPropertyOf(<urn:r> <urn:s>)\n\
            SubClassOf(<urn:C> ObjectHasSelf(<urn:k>))\n\
            DisjointObjectProperties(<urn:r> <urn:k>)\nIrreflexiveObjectProperty(<urn:r>)\n\
            AsymmetricObjectProperty(<urn:r>)\nInverseFunctionalObjectProperty(<urn:r>)";
        let good = structure(3, &[(0, "A"), (1, "C"), (2, "C")], &[("r", 0, 1), ("r", 0, 2), ("k", 1, 1), ("k", 2, 2)]);
        assert_eq!(both(ont, &good), Some(true));
        let mut one = good.clone();
        one.edges.retain(|e| *e != (0, 0, 2));
        assert_eq!(both(ont, &one), Some(false));
        for extra in [("s", 0, 0), ("r", 1, 1), ("r", 1, 0), ("r", 2, 1), ("k", 0, 1)] {
            let mut bad = good.clone();
            let i = bad.roles.iter().position(|k| k[4..] == *extra.0).unwrap_or_else(|| {
                bad.roles.push(format!("urn:{}", extra.0));
                bad.roles.len() - 1
            });
            bad.edges.push((i as u32, extra.1, extra.2));
            assert_eq!(both(ont, &bad), Some(false), "{extra:?}");
        }
    }

    #[test]
    fn symmetric_transitive_and_reflexive() {
        let ont = "SymmetricObjectProperty(<urn:r>)\nTransitiveObjectProperty(<urn:r>)\n\
            ReflexiveObjectProperty(<urn:e>)\nSubObjectPropertyOf(<urn:e> <urn:r>)\n\
            SubClassOf(<urn:A> ObjectAllValuesFrom(<urn:r> <urn:A>))";
        let edges = [("r", 0, 1), ("r", 2, 1)];
        assert_eq!(both(ont, &structure(4, &[(0, "A"), (1, "A"), (2, "A")], &edges)), Some(true));
        assert_eq!(both(ont, &structure(4, &[(0, "A"), (1, "A")], &edges)), Some(false));
        assert_eq!(both(ont, &structure(4, &[(3, "A")], &edges)), Some(true));
    }

    /// Random role boxes of the supported shapes, random structures, random
    /// axioms over them: the two checks must give the same verdict.
    #[test]
    fn agrees_with_the_plain_check_on_random_inputs() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        let (mut models, mut others, mut declined) = (0, 0, 0);
        for _ in 0..4000 {
            let roles = 2 + next(3);
            let role = |i: u64| format!("<urn:r{i}>");
            let any = |next: &mut dyn FnMut(u64) -> u64| {
                let r = role(next(roles));
                if next(3) == 0 { format!("ObjectInverseOf({r})") } else { r }
            };
            let mut ont = String::new();
            for _ in 0..1 + next(4) {
                let (i, j) = (next(roles), next(roles));
                let (low, high) = (i.min(j), i.max(j));
                match next(9) {
                    0 | 1 => ont += &format!("TransitiveObjectProperty({})\n", role(i)),
                    2 => ont += &format!("SymmetricObjectProperty({})\n", role(i)),
                    3 if low != high => ont += &format!("SubObjectPropertyOf({} {})\n", role(low), role(high)),
                    4 if low != high => {
                        ont += &format!("SubObjectPropertyOf(ObjectInverseOf({}) {})\n", role(low), role(high))
                    }
                    5 if low != high => ont += &format!(
                        "SubObjectPropertyOf(ObjectPropertyChain({} {}) {})\n",
                        role(high), role(low), role(high)
                    ),
                    6 if low != high => ont += &format!(
                        "SubObjectPropertyOf(ObjectPropertyChain({} {}) {})\n",
                        role(low), role(high), role(high)
                    ),
                    7 if low != high => ont += &format!(
                        "SubObjectPropertyOf(ObjectPropertyChain({} ObjectInverseOf({})) {})\n",
                        role(low), role(low), role(high)
                    ),
                    8 if low != high => ont += &format!("InverseObjectProperties({} {})\n", role(low), role(high)),
                    _ => {}
                }
            }
            let class = |i: u64| format!("<urn:C{i}>");
            for _ in 0..1 + next(3) {
                let (a, b) = (class(next(3)), class(next(3)));
                let r = any(&mut next);
                match next(8) {
                    5 => ont += &format!("EquivalentClasses({a} ObjectIntersectionOf({b} ObjectSomeValuesFrom({r} {})))\n", class(next(3))),
                    6 => ont += &format!(
                        "EquivalentClasses(ObjectIntersectionOf({b} ObjectSomeValuesFrom({r} {}) ObjectSomeValuesFrom({} {a})) {})\n",
                        class(next(3)), any(&mut next), class(next(3))
                    ),
                    7 => ont += &format!(
                        "SubClassOf({a} ObjectIntersectionOf(ObjectSomeValuesFrom({r} {b}) ObjectSomeValuesFrom({} ObjectSomeValuesFrom({r} {b}))))\n",
                        any(&mut next)
                    ),
                    0 => ont += &format!("SubClassOf(ObjectSomeValuesFrom({r} {a}) {b})\n"),
                    1 => ont += &format!("SubClassOf({a} ObjectAllValuesFrom({r} {b}))\n"),
                    2 => ont += &format!("SubClassOf({a} ObjectSomeValuesFrom({r} {b}))\n"),
                    3 => ont += &format!("SubClassOf({a} ObjectUnionOf({b} ObjectAllValuesFrom({r} ObjectComplementOf({a}))))\n"),
                    _ => ont += &format!("EquivalentClasses({a} ObjectSomeValuesFrom({r} ObjectSomeValuesFrom({} {b})))\n", any(&mut next)),
                }
            }
            let n = 1 + next(5) as u32;
            let mut s = Structure { n, ..Structure::default() };
            s.classes = (0..3).map(|i| format!("urn:C{i}")).collect();
            s.members = vec![Vec::new(); 3];
            s.roles = (0..roles).map(|i| format!("urn:r{i}")).collect();
            for x in 0..n {
                for c in 0..3 {
                    if next(3) == 0 {
                        s.members[c].push(x);
                    }
                }
            }
            for _ in 0..next(2 * n as u64 + 1) {
                s.edges.push((next(roles) as u32, next(n as u64) as u32, next(n as u64) as u32));
            }
            match both(&ont, &s) {
                Some(true) => models += 1,
                Some(false) => others += 1,
                None => declined += 1,
            }
        }
        assert!(models > 50 && others > 50 && declined < 3000, "{models} models, {others} not, {declined} declined");
    }
}
