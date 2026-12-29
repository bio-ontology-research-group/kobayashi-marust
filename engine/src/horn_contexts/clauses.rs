//! Clause preparation for the Horn-context classifier (`super`).
//!
//! KM's clause set (`km ofn`, with absorption and the role automata) is turned
//! into a small typed program over integer atoms. Every clause must have one of
//! the shapes below; anything else is an `Err` and the caller falls back to the
//! ordinary route. The steps and why each keeps every subsumption between class
//! names in both directions are argued in `docs/HORN-CONTEXTS.md`:
//!
//! 1. `rename`: "excluded middle" pairs `-> A | X`, `A & X ->` become Horn by
//!    naming the complements, only for groups that satisfy `admissible`;
//! 2. `convert`: typed clauses; loops (`Self`) are instantiated;
//! 3. `drop_encodings`: a role-path consumer keeps one automaton;
//! 4. `split`: a definition `Q -> ex r.C` gets a separate atom for "recognised";
//! 5. `super::simplify`: merging and resolution of internal atoms.

use crate::fxhash::{FxHashMap, FxHashSet};
use crate::json_io::{JAtom, JClause, JTerm};
use std::collections::{BTreeMap, BTreeSet};

pub const NONE: u32 = u32::MAX;
pub type Refusal = String;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum Term {
    /// Variable; 0 is `x`.
    Var(u32),
    /// `f(x)`.
    Fun(u32),
}
const X: Term = Term::Var(0);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum Atom {
    Con(u32, Term),
    Role(u32, Term, Term),
    Eq(Term, Term),
}

#[derive(Clone, Debug)]
struct Clause {
    body: Vec<Atom>,
    head: Vec<Atom>,
}

#[derive(Default)]
struct Interner {
    ids: FxHashMap<String, u32>,
    names: Vec<String>,
}
impl Interner {
    fn id(&mut self, name: &str) -> u32 {
        if let Some(&i) = self.ids.get(name) {
            return i;
        }
        let i = self.names.len() as u32;
        self.names.push(name.to_string());
        self.ids.insert(name.to_string(), i);
        i
    }
    fn get(&self, name: &str) -> Option<u32> {
        self.ids.get(name).copied()
    }
}

/// `Q -> ex r^±.{fills}`. `rec` is the atom "recognised" (or `NONE`).
#[derive(Clone, Debug)]
pub struct Exist {
    pub q: u32,
    pub role: u32,
    pub inv: bool,
    pub fills: Vec<u32>,
    pub rec: u32,
    /// How many different successors the clause stands for (upper count: merged
    /// existentials add up). Used for models.
    pub weight: u32,
    /// How many successors are certainly pairwise different. Used for proofs.
    pub certain: u32,
}

/// `X(s) & r(s,t) -> D(t)` (`down`) or `X(t) & r(s,t) -> D(s)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Step {
    pub down: bool,
    pub x: u32,
    pub role: u32,
    pub d: u32,
}

/// Disjunction over one element. Adding `add[i]` makes it true; it is true if
/// some `sat[i]` holds.
#[derive(Clone, Debug)]
pub struct Disj {
    pub body: Vec<u32>,
    pub add: Vec<u32>,
    pub sat: Vec<u32>,
}

/// Two r-neighbours in `d` are equal or `add` holds.
#[derive(Clone, Debug)]
pub struct Pair {
    pub d: u32,
    pub role: u32,
    pub inv: bool,
    pub add: u32,
    pub sat: u32,
}

/// At most `max` r-neighbours in `d` (`NONE`: all) where `trig` holds
/// (`NONE`: everywhere).
#[derive(Clone, Debug)]
pub struct AtMost {
    pub trig: u32,
    pub d: u32,
    pub role: u32,
    pub inv: bool,
    pub max: u32,
}

/// The prepared program. The atom `atoms` (one past the last) is falsity.
#[derive(Default)]
pub struct Program {
    pub atoms: usize,
    pub roles: usize,
    pub names: Vec<String>,
    /// Atom stands for a class of the input.
    pub class: Vec<bool>,
    /// Atom stands (also) for a state of a role automaton or a recogniser.
    pub path: Vec<bool>,
    pub unary: Vec<(u32, u32)>,
    pub nary: Vec<(Vec<u32>, u32)>,
    pub exist: Vec<Exist>,
    pub steps: Vec<Step>,
    pub sub: Vec<(u32, u32)>,
    pub sub_inv: Vec<(u32, u32)>,
    pub domain: Vec<(u32, u32)>,
    pub range: Vec<(u32, u32)>,
    pub disjoint: Vec<(u32, u32)>,
    /// `r(x,y) & s(y,x) ->`.
    pub antisym: Vec<(u32, u32)>,
    pub facts: Vec<u32>,
    pub disj: Vec<Disj>,
    pub pairs: Vec<Pair>,
    pub at_most: Vec<AtMost>,
    /// Names of the roles, as in the clauses.
    pub role_names: Vec<String>,
    /// `Q(x) -> r(x,x)`: (Q, r). The clauses derived from them are among the others;
    /// kept for writing a model out.
    pub loops: Vec<(u32, u32)>,
}
impl Program {
    pub fn bot(&self) -> u32 {
        self.atoms as u32
    }
}

pub fn internal(name: &str) -> bool {
    name.starts_with("__")
        || name.strip_prefix("Q_").is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
}

fn shape(c: &Clause) -> String {
    let t = |t: &Term| match t {
        Term::Var(0) => "x".to_string(),
        Term::Var(i) => format!("y{i}"),
        Term::Fun(_) => "f(x)".to_string(),
    };
    let one = |a: &Atom| match a {
        Atom::Con(_, s) => format!("C({})", t(s)),
        Atom::Role(_, s, u) => format!("r({},{})", t(s), t(u)),
        Atom::Eq(s, u) => format!("{}={}", t(s), t(u)),
    };
    let side = |v: &[Atom], sep: &str| v.iter().map(one).collect::<Vec<_>>().join(sep);
    format!("{} -> {}", side(&c.body, " & "), side(&c.head, " | "))
}

struct Reader {
    con: Interner,
    role: Interner,
    fun: Interner,
}
impl Reader {
    fn term(&mut self, t: &JTerm, vars: &mut Vec<String>) -> Result<Term, Refusal> {
        Ok(match t {
            JTerm::Var { name } if name == "x" => X,
            JTerm::Var { name } => match vars.iter().position(|v| v == name) {
                Some(i) => Term::Var(i as u32 + 1),
                None => {
                    vars.push(name.clone());
                    Term::Var(vars.len() as u32)
                }
            },
            JTerm::Fun { function, arg } => match &**arg {
                JTerm::Var { name } if name == "x" => Term::Fun(self.fun.id(function)),
                _ => return Err("nested function term".into()),
            },
            JTerm::Ind { .. } | JTerm::Aux { .. } => return Err("clause over an individual".into()),
        })
    }
    fn atom(&mut self, a: &JAtom, vars: &mut Vec<String>) -> Result<Atom, Refusal> {
        Ok(match a {
            JAtom::Concept { concept, term } => {
                if concept.contains("__nom__") {
                    return Err("nominal".into());
                }
                Atom::Con(self.con.id(concept), self.term(term, vars)?)
            }
            JAtom::Role { role, source, target } => {
                Atom::Role(self.role.id(role), self.term(source, vars)?, self.term(target, vars)?)
            }
            JAtom::Eq { left, right } => Atom::Eq(self.term(left, vars)?, self.term(right, vars)?),
        })
    }
}

/// Splits `__riab__R__cK__qN` into (`R__cK`, `R`).
fn riab_group(name: &str) -> Option<(&str, &str)> {
    let rest = name.strip_prefix("__riab__")?;
    let q = rest.rfind("__q")?;
    if !rest[q + 3..].bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let group = &rest[..q];
    let c = group.rfind("__c")?;
    group[c + 3..].bytes().all(|b| b.is_ascii_digit()).then(|| (group, &group[..c]))
}

/// All readings of `__ria__R__qN__F` as (`R`, `F`).
fn ria_readings(name: &str) -> Vec<(&str, &str)> {
    let Some(rest) = name.strip_prefix("__ria__") else { return Vec::new() };
    let mut out = Vec::new();
    for (i, _) in rest.match_indices("__q") {
        let tail = &rest[i + 3..];
        let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
        if i > 0 && digits > 0 {
            if let Some(f) = tail[digits..].strip_prefix("__") {
                out.push((&rest[..i], f));
            }
        }
    }
    out
}

/// Does the marker `name` say "some path of `role` leads to an element of `fill`"?
fn path_marker(name: &str, role: &str, fill: &str, riab: &FxHashMap<String, BTreeSet<u32>>, con: &Interner) -> bool {
    if let Some((group, r)) = riab_group(name) {
        return r == role && riab.get(group).is_some_and(|s| s.len() == 1 && s.iter().next() == con.get(fill).as_ref());
    }
    ["__trans__", "__chain__"].iter().any(|p| {
        name.strip_prefix(p).and_then(|r| r.strip_prefix(role)).and_then(|r| r.strip_prefix("__")) == Some(fill)
    }) || ria_readings(name).contains(&(role, fill))
}

/// Sources of the minimised automata: atoms outside the group that start it.
fn riab_sources(unary: impl Iterator<Item = (u32, u32)>, names: &[String]) -> FxHashMap<String, BTreeSet<u32>> {
    let mut out: FxHashMap<String, BTreeSet<u32>> = FxHashMap::default();
    for (a, b) in unary {
        if let Some((group, _)) = riab_group(&names[b as usize]) {
            if !names[a as usize].starts_with("__riab__") {
                out.entry(group.to_string()).or_default().insert(a);
            }
        }
    }
    out
}

/// Horn renaming of the excluded-middle pairs (docs/HORN-CONTEXTS.md, section 7).
fn rename(cl: Vec<Clause>, con: &mut Interner, roles_named: &[String]) -> Vec<Clause> {
    let n = con.names.len();
    let isvar = |t: &Term| matches!(t, Term::Var(_));
    let mut in_body: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut in_head: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut filler = vec![false; n];
    for (i, c) in cl.iter().enumerate() {
        for a in &c.body {
            if let Atom::Con(a, _) = a {
                in_body[*a as usize].push(i as u32);
            }
        }
        for a in &c.head {
            if let Atom::Con(a, t) = a {
                in_head[*a as usize].push(i as u32);
                filler[*a as usize] |= !isvar(t);
            }
        }
    }
    let int: Vec<bool> = con.names.iter().map(|s| internal(s)).collect();
    let mut seeds = Vec::new();
    for c in &cl {
        if let ([], [Atom::Con(a, ta), Atom::Con(b, tb)]) = (&c.body[..], &c.head[..]) {
            if isvar(ta) && isvar(tb) && int[*a as usize] != int[*b as usize] {
                seeds.push(if int[*a as usize] { *a } else { *b });
            }
        }
    }
    if seeds.is_empty() {
        return cl;
    }
    let seedset: FxHashSet<u32> = seeds.iter().copied().collect();
    let unary = cl.iter().filter_map(|c| match (&c.body[..], &c.head[..]) {
        ([Atom::Con(a, _)], [Atom::Con(b, _)]) => Some((*a, *b)),
        _ => None,
    });
    let riab = riab_sources(unary, &con.names);
    let mut flipped = vec![false; n];
    let mut dropped: FxHashSet<u32> = FxHashSet::default();
    for &seed in &seeds {
        if flipped[seed as usize] {
            continue;
        }
        if let Some((group, defs)) = flip_group(seed, &cl, &in_body, &in_head, &int, &flipped) {
            if admissible(&group, &defs, &cl, &in_head, &flipped, &filler, &seedset, &riab, con, roles_named) {
                for y in group {
                    flipped[y as usize] = true;
                }
                dropped.extend(defs);
            }
        }
    }
    let mut not: FxHashMap<u32, u32> = FxHashMap::default();
    for y in 0..n as u32 {
        if flipped[y as usize] {
            let name = format!("__not__{}", con.names[y as usize]);
            not.insert(y, con.id(&name));
        }
    }
    let flip = |a: &Atom| matches!(a, Atom::Con(c, _) if (*c as usize) < n && flipped[*c as usize]);
    let mut aux: FxHashMap<(u32, u32, bool), u32> = FxHashMap::default();
    let mut out = Vec::with_capacity(cl.len() * 2);
    for (i, c) in cl.into_iter().enumerate() {
        if dropped.contains(&(i as u32)) || !c.body.iter().chain(&c.head).any(flip) {
            out.push(c);
            continue;
        }
        if c.head.iter().any(|a| flip(a) && matches!(a, Atom::Con(_, t) if !isvar(t))) {
            out.push(c);
            continue;
        }
        let (mut body, mut head) = (Vec::new(), Vec::new());
        for a in &c.body {
            match a {
                Atom::Con(y, t) if flip(a) => head.push(Atom::Con(not[y], *t)),
                _ => body.push(*a),
            }
        }
        for a in &c.head {
            match a {
                Atom::Con(y, t) if flip(a) => body.push(Atom::Con(not[y], *t)),
                _ => head.push(*a),
            }
        }
        if c.head.len() <= 1 {
            out.push(c);
        }
        // B(s) & r(s,t) & nY(t) ->   is split:  nY(t) & r(s,t) -> Aux(s),  Aux(s) & B(s) ->
        let cons: Vec<(u32, Term)> =
            body.iter().filter_map(|a| if let Atom::Con(c, t) = a { Some((*c, *t)) } else { None }).collect();
        let roles: Vec<(u32, Term, Term)> =
            body.iter().filter_map(|a| if let Atom::Role(r, s, t) = a { Some((*r, *s, *t)) } else { None }).collect();
        if let ([], [p, q], [(r, s, t)]) = (&head[..], &cons[..], &roles[..]) {
            if p.1 != q.1 && body.len() == 3 {
                let (p, b) = if p.0 as usize >= n { (p, q) } else { (q, p) };
                let next = aux.len();
                let a = *aux.entry((p.0, *r, p.1 == *s)).or_insert_with(|| {
                    let a = con.id(&format!("__auxex__{next}"));
                    out.push(Clause { body: vec![Atom::Con(p.0, p.1), Atom::Role(*r, *s, *t)], head: vec![Atom::Con(a, b.1)] });
                    a
                });
                out.push(Clause { body: vec![Atom::Con(a, X), Atom::Con(b.0, X)], head: vec![] });
                continue;
            }
        }
        out.push(Clause { body, head });
    }
    for (y, ny) in not.iter().collect::<BTreeMap<_, _>>() {
        out.push(Clause { body: vec![Atom::Con(*y, X), Atom::Con(*ny, X)], head: vec![] });
    }
    out
}

/// The atoms forced to be renamed with `seed`, and the existential clauses of
/// their definitions; `None` if a contrapositive would not be Horn.
fn flip_group(
    seed: u32,
    cl: &[Clause],
    in_body: &[Vec<u32>],
    in_head: &[Vec<u32>],
    int: &[bool],
    flipped: &[bool],
) -> Option<(BTreeSet<u32>, BTreeSet<u32>)> {
    let isvar = |t: &Term| matches!(t, Term::Var(_));
    let mut group = BTreeSet::from([seed]);
    let mut defs = BTreeSet::new();
    let mut work = vec![seed];
    while let Some(y) = work.pop() {
        for &i in &in_body[y as usize] {
            let c = &cl[i as usize];
            let cons: Vec<u32> = c.body.iter().filter_map(|a| if let Atom::Con(c, _) = a { Some(*c) } else { None }).collect();
            if cons.len() == 1 {
                let existential = match &c.head[..] {
                    [Atom::Role(_, s, t)] => !(isvar(s) && isvar(t)),
                    [Atom::Con(_, t)] => !isvar(t),
                    _ => false,
                };
                if existential {
                    defs.insert(i);
                    continue;
                }
            }
            if cons.iter().filter(|a| group.contains(a) || flipped[**a as usize]).count() >= 2 || c.head.len() > 1 {
                return None;
            }
            match c.head.first() {
                None => {}
                Some(Atom::Con(h, t)) if isvar(t) && int[*h as usize] => {
                    if !flipped[*h as usize] && group.insert(*h) {
                        work.push(*h);
                    }
                }
                Some(_) => return None,
            }
        }
    }
    let fl = |a: &Atom| matches!(a, Atom::Con(c, _) if group.contains(c) || flipped[*c as usize]);
    for y in &group {
        for &i in &in_head[*y as usize] {
            let c = &cl[i as usize];
            if c.head.iter().filter(|a| !fl(a)).count() + c.body.iter().filter(|a| fl(a)).count() > 1 {
                return None;
            }
        }
    }
    Some((group, defs))
}

/// The completeness condition of the renaming.
#[allow(clippy::too_many_arguments)]
fn admissible(
    group: &BTreeSet<u32>,
    defs: &BTreeSet<u32>,
    cl: &[Clause],
    in_head: &[Vec<u32>],
    flipped: &[bool],
    filler: &[bool],
    seeds: &FxHashSet<u32>,
    riab: &FxHashMap<String, BTreeSet<u32>>,
    con: &Interner,
    roles_named: &[String],
) -> bool {
    #[derive(Default)]
    struct Def {
        funs: BTreeSet<u32>,
        roles: BTreeSet<u32>,
        fills: BTreeSet<u32>,
    }
    let mut ex: BTreeMap<u32, Def> = BTreeMap::new();
    for &i in defs {
        let c = &cl[i as usize];
        let Some(Atom::Con(y, _)) = c.body.iter().find(|a| matches!(a, Atom::Con(..))) else { return false };
        let d = ex.entry(*y).or_default();
        match c.head[0] {
            Atom::Role(r, Term::Var(_), Term::Fun(f)) => {
                d.funs.insert(f);
                d.roles.insert(r);
            }
            Atom::Con(c, Term::Fun(f)) => {
                d.funs.insert(f);
                d.fills.insert(c);
            }
            _ => return false,
        }
    }
    let name = |a: u32| con.names[a as usize].as_str();
    for y in group {
        let Some(d) = ex.get(y) else {
            if !seeds.contains(y) && filler[*y as usize] {
                return false;
            }
            continue;
        };
        if seeds.contains(y) || d.funs.len() != 1 || d.roles.len() != 1 || d.fills.len() != 1 {
            return false;
        }
        let (role, fill) = (*d.roles.first().unwrap(), *d.fills.first().unwrap());
        for &i in &in_head[*y as usize] {
            let c = &cl[i as usize];
            let cons: Vec<(u32, Term)> =
                c.body.iter().filter_map(|a| if let Atom::Con(c, t) = a { Some((*c, *t)) } else { None }).collect();
            let roles: Vec<(u32, Term, Term)> =
                c.body.iter().filter_map(|a| if let Atom::Role(r, s, t) = a { Some((*r, *s, *t)) } else { None }).collect();
            let [Atom::Con(_, at)] = c.head[..] else { return false };
            if cons.len() + roles.len() != c.body.len() {
                return false;
            }
            let any = cons.iter().any(|(a, _)| group.contains(a) || flipped[*a as usize]);
            let recognises = |a: u32| {
                a == fill && matches!(roles[..], [(r, s, t)] if r == role && s == at && t != at && cons[0].1 == t)
            };
            let ok = match (any, &cons[..], roles.len()) {
                (false, [(a, _)], 1) => recognises(*a),
                (false, _, 0) => true,
                (true, [(a, _)], 0) => path_marker(name(*a), &roles_named[role as usize], name(fill), riab, con),
                (true, [(a, _)], 1) => recognises(*a) || path_marker(name(*a), &roles_named[role as usize], name(fill), riab, con),
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

/// Working form between the steps (atom ids of `names`, falsity = `BOT`).
const BOT: u32 = u32::MAX;
#[derive(Default)]
struct Work {
    names: Vec<String>,
    unary: Vec<(u32, u32)>,
    nary: Vec<(Vec<u32>, u32)>,
    exist: Vec<Exist>,
    steps: Vec<Step>,
    sub: Vec<(u32, u32)>,
    sub_inv: Vec<(u32, u32)>,
    domain: Vec<(u32, u32)>,
    range: Vec<(u32, u32)>,
    disjoint: Vec<(u32, u32)>,
    antisym: Vec<(u32, u32)>,
    facts: Vec<u32>,
    disj: Vec<(Vec<u32>, Vec<u32>)>,
    pairs: Vec<(u32, u32, bool, u32)>,
    at_most: Vec<AtMost>,
    loops: Vec<(u32, u32)>,
    loop_gives: Vec<(u32, u32)>,
    no_loop: BTreeSet<u32>,
    role_names: Vec<String>,
    /// Heads of role-chain clauses met in the clause list (r2 review, defect D3).
    chain_heads: Vec<u32>,
    /// (automaton recogniser, recogniser read by the existential)
    recm: Vec<(u32, u32)>,
}
impl Work {
    fn into_simplifier(self, keep: Vec<bool>) -> super::simplify::Simplifier {
        super::simplify::Simplifier {
            keep,
            names: self.names,
            roles: self.role_names.len(),
            unary: self.unary,
            nary: self.nary,
            exist: self.exist,
            steps: self.steps,
            sub: self.sub,
            sub_inv: self.sub_inv,
            domain: self.domain,
            range: self.range,
            disjoint: self.disjoint,
            antisym: self.antisym,
            facts: self.facts,
            recm: self.recm,
            loops: Vec::new(),
            rep: Vec::new(),
        }
    }
}

/// Number restriction `D(y0) & D(y1) & .. & r(x,y0) & r(x,y1) & .. -> [Q(x) |] y0=y1 | ..`.
fn counting(c: &Clause, w: &mut Work) -> Result<(), Refusal> {
    let bad = || format!("clause shape {}", shape(c));
    let (mut role, mut ends, mut trig, mut fill) = (None, BTreeSet::new(), NONE, BTreeMap::new());
    for a in &c.body {
        match *a {
            Atom::Role(r, s, t) => {
                let (inv, y) = if s == X { (false, t) } else if t == X { (true, s) } else { return Err(bad()) };
                if y == X || matches!(y, Term::Fun(_)) || *role.get_or_insert((r, inv)) != (r, inv) || !ends.insert(y) {
                    return Err(bad());
                }
            }
            Atom::Con(a, X) if trig == NONE => trig = a,
            Atom::Con(a, y) if y != X && !fill.contains_key(&y) => {
                fill.insert(y, a);
            }
            _ => return Err(bad()),
        }
    }
    let n = ends.len();
    let d = match fill.values().copied().collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>()[..] {
        [] => NONE,
        [d] if fill.len() == n && fill.keys().all(|y| ends.contains(y)) => d,
        _ => return Err(bad()),
    };
    let mut eqs = BTreeSet::new();
    let mut add = NONE;
    for a in &c.head {
        match *a {
            Atom::Eq(s, t) if s != t && ends.contains(&s) && ends.contains(&t) => {
                eqs.insert((s.min(t), s.max(t)));
            }
            Atom::Con(a, X) if add == NONE => add = a,
            _ => return Err(bad()),
        }
    }
    let Some((role, inv)) = role else { return Err(bad()) };
    if n < 2 || eqs.len() != n * (n - 1) / 2 {
        return Err(bad());
    }
    if add != NONE {
        if trig != NONE || n != 2 || d == NONE {
            return Err(bad());
        }
        w.pairs.push((d, role, inv, add));
    } else {
        w.at_most.push(AtMost { trig, d, role, inv, max: n as u32 - 1 });
    }
    Ok(())
}

fn convert(cl: &[Clause], names: Vec<String>, funs: usize) -> Result<Work, Refusal> {
    #[derive(Clone, Default)]
    struct Fun {
        body: Option<u32>,
        role: Option<(u32, bool)>,
        fills: Vec<u32>,
    }
    let mut w = Work { names, ..Work::default() };
    let mut fun: Vec<Fun> = vec![Fun::default(); funs];
    let mut differ: BTreeMap<u32, BTreeSet<(u32, u32)>> = BTreeMap::new();
    for c in cl {
        let bad = || Err(format!("clause shape {}", shape(c)));
        if c.head.iter().any(|a| matches!(a, Atom::Eq(..))) {
            counting(c, &mut w)?;
            continue;
        }
        let cons: Vec<(u32, Term)> =
            c.body.iter().filter_map(|a| if let Atom::Con(c, t) = a { Some((*c, *t)) } else { None }).collect();
        let roles: Vec<(u32, Term, Term)> =
            c.body.iter().filter_map(|a| if let Atom::Role(r, s, t) = a { Some((*r, *s, *t)) } else { None }).collect();
        if cons.len() + roles.len() != c.body.len() {
            // Q(x) & f(x)=g(x) ->
            match (&cons[..], &c.body[..], &c.head[..]) {
                ([(q, X)], [Atom::Eq(Term::Fun(f), Term::Fun(g)), _] | [_, Atom::Eq(Term::Fun(f), Term::Fun(g))], []) if f != g => {
                    differ.entry(*q).or_default().insert((*f.min(g), *f.max(g)));
                }
                _ => return bad(),
            }
            continue;
        }
        let at_x = cons.iter().all(|(_, t)| *t == X);
        let body = || cons.iter().map(|(a, _)| *a).collect::<Vec<u32>>();
        if c.head.len() > 1 {
            let head: Option<Vec<u32>> =
                c.head.iter().map(|a| if let Atom::Con(a, X) = a { Some(*a) } else { None }).collect();
            match head {
                Some(h) if roles.is_empty() && at_x => w.disj.push((body(), h)),
                _ => return bad(),
            }
            continue;
        }
        let head = c.head.first().copied();
        match (&cons[..], &roles[..], head) {
            (_, [], None) if at_x && !cons.is_empty() => w.nary.push((body(), BOT)),
            ([], [], Some(Atom::Con(h, X))) => w.facts.push(h),
            ([(a, X)], [], Some(Atom::Con(h, X))) => w.unary.push((*a, h)),
            (_, [], Some(Atom::Con(h, X))) if at_x => w.nary.push((body(), h)),
            ([(q, X)], [], Some(Atom::Role(r, X, X))) => w.loops.push((*q, r)),
            ([(q, X)], [], Some(h)) => {
                let (f, role, fill) = match h {
                    Atom::Con(a, Term::Fun(f)) => (f, None, Some(a)),
                    Atom::Role(r, X, Term::Fun(f)) => (f, Some((r, false)), None),
                    Atom::Role(r, Term::Fun(f), X) => (f, Some((r, true)), None),
                    _ => return bad(),
                };
                let e = &mut fun[f as usize];
                if *e.body.get_or_insert(*q) != *q || (role.is_some() && e.role.is_some()) {
                    return bad();
                }
                e.role = e.role.or(role);
                e.fills.extend(fill);
            }
            ([], [(r, s, t)], Some(Atom::Con(h, X))) if s == t => {
                if *s != X {
                    return bad();
                }
                w.loop_gives.push((*r, h));
            }
            ([], [(r, s, t)], None) if s == t => {
                w.no_loop.insert(*r);
            }
            ([], [(r, s, t)], Some(h)) if s != t && matches!((s, t), (Term::Var(_), Term::Var(_))) => match h {
                Atom::Con(a, u) if u == *s => w.domain.push((*r, a)),
                Atom::Con(a, u) if u == *t => w.range.push((*r, a)),
                Atom::Role(q, u, v) if (u, v) == (*s, *t) => w.sub.push((*r, q)),
                Atom::Role(q, u, v) if (u, v) == (*t, *s) => w.sub_inv.push((*r, q)),
                _ => return bad(),
            },
            ([(a, u)], [(r, s, t)], Some(Atom::Con(h, v)))
                if s != t && matches!((s, t), (Term::Var(_), Term::Var(_))) && *u != v =>
            {
                if (*u, v) == (*s, *t) {
                    w.steps.push(Step { down: true, x: *a, role: *r, d: h });
                } else if (*u, v) == (*t, *s) {
                    w.steps.push(Step { down: false, x: *a, role: *r, d: h });
                } else {
                    return bad();
                }
            }
            ([], [(r, s, t), (q, u, v)], None) if s != t && (s, t) == (u, v) => w.disjoint.push((*r, *q)),
            ([], [(r, s, t), (q, u, v)], None) if s != t && (s, t) == (v, u) => w.antisym.push((*r, *q)),
            // A role chain. Its consumers are compiled into role automata; the frontend counts what it cannot compile.
            ([], [_, _, ..], Some(Atom::Role(h, u, v))) if u != v && roles.iter().all(|(_, s, t)| s != t) => w.chain_heads.push(h),
            _ => return bad(),
        }
    }
    let mut per_atom: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (f, e) in fun.iter().enumerate() {
        if let Some(q) = e.body {
            per_atom.entry(q).or_default().push(f as u32);
        }
    }
    for (q, fs) in per_atom {
        let all_differ = differ.get(&q).is_some_and(|p| p.len() == fs.len() * (fs.len() - 1) / 2);
        let first = &fun[fs[0] as usize];
        let key = |e: &Fun| (e.role, e.fills.iter().copied().collect::<BTreeSet<_>>());
        let alike = fs.iter().all(|f| key(&fun[*f as usize]) == key(first));
        for f in &fs {
            let e = &fun[*f as usize];
            let Some((role, inv)) = e.role else { return Err("existential without a role".into()) };
            let certain = if all_differ && alike { fs.len() as u32 } else { 1 };
            w.exist.push(Exist { q, role, inv, fills: e.fills.clone(), rec: NONE, weight: 1, certain });
        }
    }
    Ok(w)
}

/// `Q(x) -> r(x,x)`: every role clause for a role above r holds with s=t=x.
fn instantiate_loops(w: &mut Work) -> Result<(), Refusal> {
    let mut new: BTreeSet<Vec<u32>> = BTreeSet::new();
    let closure = |r: u32| {
        let mut above = BTreeSet::from([r]);
        loop {
            let n = above.len();
            for (a, b) in w.sub.iter().chain(&w.sub_inv) {
                if above.contains(a) {
                    above.insert(*b);
                }
            }
            if above.len() == n {
                return above;
            }
        }
    };
    // Two loops at one element: roles above the one and above the other hold on the same pair (x,x).
    // (r2 review, defect D2: the clash of two loops was looked for within one loop clause only.)
    for (i, &(q1, r1)) in w.loops.iter().enumerate() {
        let a1 = closure(r1);
        for &(q2, r2) in &w.loops[i + 1..] {
            let a2 = closure(r2);
            let both = |a: &u32, b: &u32| (a1.contains(a) && a2.contains(b)) || (a2.contains(a) && a1.contains(b));
            if w.disjoint.iter().chain(&w.antisym).any(|(a, b)| both(a, b)) {
                if q1 == q2 {
                    new.insert(vec![q1, BOT]);
                } else {
                    w.nary.push((vec![q1, q2], BOT));
                }
            }
        }
    }
    for &(q, r) in &w.loops {
        let above = closure(r);
        if w.pairs.iter().map(|p| p.1).chain(w.at_most.iter().map(|m| m.role)).any(|r| above.contains(&r)) {
            return Err("a counted role with Self".into());
        }
        if above.iter().any(|r| w.no_loop.contains(r))
            || w.disjoint.iter().chain(&w.antisym).any(|(a, b)| above.contains(a) && above.contains(b))
        {
            new.insert(vec![q, BOT]);
        }
        for (r, d) in w.loop_gives.iter().chain(&w.domain).chain(&w.range) {
            if above.contains(r) && *d != q {
                new.insert(vec![q, *d]);
            }
        }
        for s in &w.steps {
            if above.contains(&s.role) && s.x != s.d {
                new.insert(vec![q, s.x, s.d]);
            }
        }
    }
    for c in new {
        match c[..] {
            [q, BOT] => w.nary.push((vec![q], BOT)),
            [q, d] => w.unary.push((q, d)),
            [q, x, d] => w.nary.push((vec![q, x], d)),
            _ => unreachable!(),
        }
    }
    Ok(())
}

/// Removes the encodings of a role-path consumer that the complete minimised
/// automaton of the same role, source and consumer already covers.
fn drop_encodings(w: &mut Work) {
    let ids: FxHashMap<&str, u32> = w.names.iter().enumerate().map(|(i, s)| (s.as_str(), i as u32)).collect();
    let riab = riab_sources(w.unary.iter().copied(), &w.names);
    // (role, single source atom) with a minimised automaton
    let mut covered: FxHashMap<(&str, u32), Vec<&str>> = FxHashMap::default();
    for (group, src) in &riab {
        let role = &group[..group.rfind("__c").unwrap()];
        for s in src {
            covered.entry((role, *s)).or_default().push(group);
        }
    }
    for v in covered.values_mut() {
        v.sort_unstable();
    }
    // Group of every marker: old encodings by (role, source), new ones by automaton.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
    enum Group<'a> {
        Old(&'a str, u32),
        New(&'a str),
    }
    let split_marker = |name: &str| -> Option<(usize, u32)> {
        // (length of the role name, source) for `__trans__R__F` / `__chain__R__F`
        let rest = name.strip_prefix("__trans__").or_else(|| name.strip_prefix("__chain__"))?;
        rest.match_indices("__").find_map(|(i, _)| {
            let f = *ids.get(&rest[i + 2..])?;
            covered.contains_key(&(&rest[..i], f)).then_some((i, f))
        })
    };
    let positive = |name: &str| -> Option<(usize, usize, Option<u32>)> {
        // (start, end) of the group key inside `name`, source of an old encoding
        if let Some((g, _)) = riab_group(name) {
            return Some((8, 8 + g.len(), None));
        }
        if let Some((n, f)) = split_marker(name) {
            return Some((9, 9 + n, Some(f)));
        }
        ria_readings(name).into_iter().find_map(|(r, f)| {
            let f = *ids.get(f)?;
            covered.contains_key(&(r, f)).then_some((7, 7 + r.len(), Some(f)))
        })
    };
    let group = |a: u32| -> Option<(bool, Group)> {
        let full = w.names[a as usize].as_str();
        let (neg, name) = match full.strip_prefix("__not__") {
            Some(n) => (true, n),
            None => (false, full),
        };
        let (s, e, f) = positive(name)?;
        Some((neg, match f {
            Some(f) => Group::Old(&name[s..e], f),
            None => Group::New(&name[s..e]),
        }))
    };
    let of: Vec<Option<(bool, Group)>> = (0..w.names.len() as u32).map(group).collect();
    let mut consumers: FxHashMap<(bool, Group), BTreeSet<(Vec<u32>, u32)>> = FxHashMap::default();
    let mut clause = |body: &[u32], head: u32| {
        let gh = if head == BOT { None } else { of[head as usize] };
        let marked = body.iter().filter(|b| of[**b as usize].is_some()).count();
        for b in body {
            if let Some(g) = of[*b as usize] {
                if gh != Some(g) && !(head == BOT && marked == 2) {
                    let mut rest: Vec<u32> = body.iter().copied().filter(|x| x != b).collect();
                    rest.sort_unstable();
                    consumers.entry(g).or_default().insert((rest, head));
                }
            }
        }
    };
    for (a, b) in &w.unary {
        clause(&[*a], *b);
    }
    for (b, h) in &w.nary {
        clause(b, *h);
    }
    for s in &w.steps {
        clause(&[s.x], s.d);
    }
    let empty = BTreeSet::new();
    let mut kill: FxHashSet<Group> = FxHashSet::default();
    for g in of.iter().flatten().filter(|g| !g.0).collect::<BTreeSet<_>>() {
        if let Group::Old(role, f) = g.1 {
            let new: Vec<_> =
                covered[&(role, f)].iter().filter_map(|h| consumers.get(&(false, Group::New(h)))).collect();
            if consumers.get(g).unwrap_or(&empty).iter().all(|c| new.iter().any(|n| n.contains(c))) {
                kill.insert(g.1);
            }
        }
    }
    let gone: Vec<bool> = of.iter().map(|g| g.is_some_and(|g| kill.contains(&g.1))).collect();
    let live = |a: u32| a == BOT || !gone[a as usize];
    if w.exist.iter().any(|e| !live(e.q) || e.fills.iter().any(|f| !live(*f)))
        || w.disj.iter().any(|(b, h)| b.iter().chain(h).any(|a| !live(*a)))
    {
        return; // a marker used otherwise: leave everything as it is
    }
    w.unary.retain(|(a, b)| live(*a) && live(*b));
    w.nary.retain(|(b, h)| live(*h) && b.iter().all(|a| live(*a)));
    w.steps.retain(|s| live(s.x) && live(s.d));
}

/// Gives each `Q -> ex r.C` an atom `rec` for "x has an r-path to a C", made by
/// the clauses that recognise it, and lets every reader of Q read `neg[Q]`.
/// Returns `neg`.
fn split(w: &mut Work) -> FxHashMap<u32, u32> {
    let mut of: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for (i, e) in w.exist.iter().enumerate() {
        of.entry(e.q).or_default().push(i);
    }
    let riab = riab_sources(w.unary.iter().copied(), &w.names);
    let steps: FxHashSet<Step2> = w.steps.iter().map(|s| (s.down, s.x, s.role, s.d)).collect();
    let mut into: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for (a, b) in &w.unary {
        into.entry(*b).or_default().push(*a);
    }
    let (mut neg, mut rec, mut recm) = (FxHashMap::default(), FxHashMap::default(), FxHashMap::default());
    let mut moved_unary: FxHashSet<(u32, u32)> = FxHashSet::default();
    let mut moved_step: FxHashSet<Step2> = FxHashSet::default();
    let mut names = std::mem::take(&mut w.names);
    for (q, es) in of {
        let e = &w.exist[es[0]];
        if !internal(&names[q as usize]) || es.len() != 1 || e.fills.len() != 1 {
            continue;
        }
        let (r, c) = (e.role, e.fills[0]);
        let mut found = false;
        let step = (e.inv, c, r, q);
        if steps.contains(&step) {
            moved_step.insert(step);
            found = true;
        }
        if !e.inv {
            let role = &w.role_names[r as usize];
            for a in into.get(&q).into_iter().flatten() {
                let n = &names[*a as usize];
                let hit = match riab_group(n) {
                    Some((g, gr)) => gr == role && riab.get(g).is_some_and(|s| s.len() == 1 && s.contains(&c)),
                    None => {
                        let f = &names[c as usize];
                        *n == format!("__ria__{role}__q0__{f}") || *n == format!("__trans__{role}__{f}")
                    }
                };
                if hit {
                    moved_unary.insert((*a, q));
                    found = true;
                }
            }
        }
        if found {
            for (map, prefix) in [(&mut rec, "__rec__"), (&mut neg, "__neg__"), (&mut recm, "__recm__")] {
                map.insert(q, names.len() as u32);
                names.push(format!("{prefix}{}", names[q as usize]));
            }
        }
    }
    let g = |a: u32| neg.get(&a).copied().unwrap_or(a);
    for (a, b) in &mut w.unary {
        if moved_unary.contains(&(*a, *b)) {
            *b = recm[b];
        }
        *a = g(*a);
    }
    for (q, r) in &rec {
        w.unary.extend([(*q, neg[q]), (*r, neg[q]), (recm[q], neg[q])]);
    }
    for (b, _) in &mut w.nary {
        for a in b {
            *a = g(*a);
        }
    }
    for s in &mut w.steps {
        if moved_step.contains(&(s.down, s.x, s.role, s.d)) {
            s.d = rec[&s.d];
        }
        s.x = g(s.x);
    }
    for e in &mut w.exist {
        e.rec = rec.get(&e.q).copied().unwrap_or(NONE);
    }
    w.names = names;
    w.recm = recm.iter().map(|(q, m)| (*m, rec[q])).collect();
    neg
}
type Step2 = (bool, u32, u32, u32);

/// Reads the clause set and prepares it. `Err`: outside the supported shapes.
/// `classes` get an answer even if no clause mentions them.
pub fn prepare(clauses: &[JClause], classes: &[String]) -> Result<Program, Refusal> {
    prepare_with(clauses, classes, &[])
}

/// r2 review, defect D3. The chain and transitivity axioms are not among the clauses: every reader of a
/// non-simple role must have been compiled into an automaton by the frontend. For a recogniser
/// `C(y) & R(x,y) -> Q(x)` the frontend does that along named sub-roles only; where R contains a transitive or
/// chain-defined role through an inverse (`inv(r) <= s` read as `ex inv(s).C`, a symmetric super-role, ...)
/// no automaton is made and the entailment was lost on both bounds. Such a source is refused here.
/// `rbox`: the frontend's role records (`["transitive", r]`, `["chain", .., r]`, `["inverse", r, s]`).
fn unread_role_paths(w: &Work, rbox: &[Vec<String>]) -> Result<(), Refusal> {
    let ids: FxHashMap<&str, u32> = w.role_names.iter().enumerate().map(|(i, s)| (s.as_str(), i as u32)).collect();
    let n = w.role_names.len();
    let mut transitive = vec![false; n];
    // Only the transitive roles: for a proper chain the frontend builds a two-way automaton (measured, not proved:
    // variants v18-v20, v40-v56 of the review and its role-closure family). A chain clause in the clause list
    // itself is taken as one of these.
    let mut heads: BTreeSet<u32> = w.chain_heads.iter().copied().collect();
    let mut twins: FxHashSet<(u32, u32)> = FxHashSet::default();
    for rec in rbox {
        let id = |i: usize| rec.get(i).and_then(|s| ids.get(s.as_str())).copied();
        match rec.first().map(String::as_str) {
            Some("transitive") => {
                if let Some(r) = id(1) {
                    transitive[r as usize] = true;
                    heads.insert(r);
                }
            }
            Some("chain") => {
                if let Some(r) = id(rec.len() - 1) {
                    if rec.len() == 4 && rec[1] == rec[3] && rec[2] == rec[3] {
                        transitive[r as usize] = true;
                        heads.insert(r);
                    }
                }
            }
            Some("inverse") => {
                if let (Some(a), Some(b)) = (id(1), id(2)) {
                    twins.extend([(a, b), (b, a)]);
                }
            }
            _ => {}
        }
    }
    if heads.is_empty() {
        return Ok(());
    }
    let inv: FxHashSet<(u32, u32)> = w.sub_inv.iter().copied().collect();
    twins.extend(inv.iter().filter(|(a, b)| inv.contains(&(*b, *a))).copied());
    let mut next: Vec<Vec<(u32, bool)>> = vec![Vec::new(); n];
    w.sub.iter().for_each(|(a, b)| next[*a as usize].push((*b, false)));
    w.sub_inv.iter().for_each(|(a, b)| next[*a as usize].push((*b, true)));
    let mut twin: Vec<Vec<u32>> = vec![Vec::new(); n];
    twins.iter().for_each(|(a, b)| twin[*a as usize].push(*b));
    let marker = |a: u32| {
        let name = w.names[a as usize].strip_prefix("__not__").unwrap_or(&w.names[a as usize]);
        ["__forall__", "__riaf__", "__ria__", "__riab__", "__trans__", "__chain__"].iter().any(|p| name.starts_with(p))
    };
    let mut read = vec![false; n];
    for s in &w.steps {
        read[s.role as usize] |= !s.down && !marker(s.x) && !marker(s.d);
    }
    for h in heads {
        // (role, turned): what holds, and what the frontend follows by name.
        let reach = |named: bool| {
            let mut seen: FxHashSet<(u32, bool)> = FxHashSet::default();
            let mut work = vec![(h, false, transitive[h as usize])];
            while let Some((r, o, top)) = work.pop() {
                if !seen.insert((r, o)) && !top {
                    continue;
                }
                for (q, turn) in &next[r as usize] {
                    if !(named && *turn) && !seen.contains(&(*q, o ^ *turn)) {
                        work.push((*q, o ^ *turn, false));
                    }
                }
                if named && top {
                    for q in &twin[r as usize] {
                        if !seen.contains(&(*q, !o)) {
                            work.push((*q, !o, true));
                        }
                    }
                }
            }
            seen
        };
        let (all, named) = (reach(false), reach(true));
        if let Some((r, _)) = all.iter().find(|k| read[k.0 as usize] && !named.contains(k)) {
            return Err(format!(
                "a class reads role {} which contains the transitive role {} through an inverse: no automaton",
                w.role_names[*r as usize], w.role_names[h as usize]
            ));
        }
    }
    Ok(())
}

pub fn prepare_with(clauses: &[JClause], classes: &[String], rbox: &[Vec<String>]) -> Result<Program, Refusal> {
    let mut rd = Reader { con: Interner::default(), role: Interner::default(), fun: Interner::default() };
    let mut cl = Vec::with_capacity(clauses.len());
    for c in clauses {
        let mut vars = Vec::new();
        let mut side = |v: &[JAtom], rd: &mut Reader| v.iter().map(|a| rd.atom(a, &mut vars)).collect::<Result<Vec<_>, _>>();
        cl.push(Clause { body: side(&c.body, &mut rd)?, head: side(&c.head, &mut rd)? });
    }
    for c in classes {
        rd.con.id(c);
    }
    let cl = rename(cl, &mut rd.con, &rd.role.names);
    let mut w = convert(&cl, rd.con.names, rd.fun.names.len())?;
    drop(cl);
    w.role_names = rd.role.names;
    if std::env::var_os("KM_HC_NO_D3_REFUSAL").is_none() {
        unread_role_paths(&w, rbox)?;
    }
    instantiate_loops(&mut w)?;
    drop_encodings(&mut w);
    let neg = split(&mut w);
    let read = |a: u32| if a == NONE { NONE } else { neg.get(&a).copied().unwrap_or(a) };
    let disj: Vec<Disj> = w
        .disj
        .iter()
        // r2 review, defect D1: a disjunct counts as true only by its own atom. Reading the "recognised" side
        // (`read`) here let a fact sent by a successor that was later redirected or shared away close the
        // disjunction; with the atom itself the existential is skipped only with a checked witness (witness.rs).
        .map(|(b, h)| Disj { body: b.iter().map(|a| read(*a)).collect(), add: h.clone(), sat: h.clone() })
        .collect();
    let pairs: Vec<Pair> =
        w.pairs.iter().map(|&(d, role, inv, add)| Pair { d: read(d), role, inv, add, sat: add }).collect();
    let at_most: Vec<AtMost> = w.at_most.iter().map(|m| AtMost { trig: read(m.trig), d: read(m.d), ..m.clone() }).collect();
    let mut keep: Vec<bool> = w.names.iter().map(|n| !internal(n)).collect();
    let loops: Vec<(u32, u32)> = w.loops.iter().map(|(q, r)| (read(*q), *r)).collect();
    loops.iter().for_each(|(q, _)| keep[*q as usize] = true);
    let role_names = w.role_names.clone();
    let used = disj.iter().flat_map(|d| d.body.iter().chain(&d.add).chain(&d.sat));
    let used = used.chain(pairs.iter().flat_map(|p| [&p.d, &p.add, &p.sat]));
    for a in used.chain(at_most.iter().flat_map(|m| [&m.trig, &m.d])) {
        if *a != NONE {
            keep[*a as usize] = true;
        }
    }
    let mut simplifier = w.into_simplifier(keep);
    simplifier.loops = loops;
    let mut p = super::simplify::simplify(simplifier, disj, pairs, at_most);
    p.role_names = role_names;
    Ok(p)
}
