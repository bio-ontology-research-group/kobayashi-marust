//! The merge-role form of a clause set with loops and counted roles.
//!
//! This pass sits between the clausifier and the CB engine (`Reasoner::new`).
//! When a role with loops `R(x,x)` (Self, reflexive or irreflexive axioms),
//! or a role whose atoms must count as loop atoms, guards a variable of a
//! head equation (`≤ n R`, `Functional(R)`), the engine's run on the clauses
//! with loop atoms is supported only by probes. The Lean proof
//! (`lean/ContextCalculus/CBAlg/FrontSelfQ.lean`, theorems
//! `elimQ_entailsE_iff`, `km_selfQ_*`, `km_sriqgxq_*`) is about the run on
//! `elimQ O` instead, which this module builds:
//!
//! * for every clause and every set `T` of its neighbour variables the
//!   instance with `T` sent to `x` (`instQ`), with every loop `R(x,x)` (and
//!   every role atom over a variable of `T`) written as the fresh concept
//!   `R_self(x)` (`tQ`); a head equation with one side sent to `x` becomes
//!   the head atom `E(x, t)` of the fresh merge role `E` (`eqX`); a head
//!   equation with no side sent to `x` stays (`keepQ`); an instance where
//!   some head equation has both sides sent to `x` is a tautology and is left
//!   out (`trivT`);
//! * the congruence clauses of `E` (`congA`, `congF`, `congS`).
//!
//! Correspondence with the Lean definitions (docs/CB-ALGORITHM-PROOF.md,
//! section 4.49): `Con ⊕ Rol` is the concept names plus one fresh concept
//! `__self__<k>__<role>` per role, `Option Rol` is the role names plus the
//! fresh role `__merge__`; `svarsE` is the neighbour variables of the body and
//! head atoms in order of first occurrence (Lean's list may repeat a
//! variable, which only repeats instances); the instances come in the order
//! of Lean's `List.sublists`; the congruence clauses are listed once each in
//! order of first occurrence (Lean's `flatMap` may repeat them). The engine
//! reads a clause list as a set, so neither difference changes a run.
//!
//! The pass applies only when the input lies in `elimQ`'s source language
//! (`SClauseE` with `HneF`: terms are `x`, neighbour variables and `f(x)`;
//! role atoms have `x` on one side or are loops at `x`; head equations have
//! no `x` side; body equations, which the reader turns into head
//! inequations, are between Skolem terms) and when no loop-role set makes
//! every clause meet `FrontSelfE.LoopOK` (for those inputs the theorems of
//! `FrontSelfE` already speak about the clauses with loop atoms). Every other
//! input is returned unchanged, so the engine sees exactly the same clauses.

use crate::json_io::{JAtom, JClause, JTerm};
use std::collections::{HashMap, HashSet};

/// The fresh merge role `E` (Lean: `none : Option Rol`).
pub const MERGE_ROLE: &str = "__merge__";
/// Prefix of the fresh loop concepts `R_self` (Lean: `.inr R : Con ⊕ Rol`).
pub const SELF_PREFIX: &str = "__self__";

/// Largest number of neighbour variables of one clause for which the `2^k`
/// instances are built; above it the pass declines (the input is returned
/// unchanged and the engine runs on the clauses with loop atoms, as before).
pub const MAX_VARS: usize = 12;

/// What the pass did, for diagnostics and tests.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SelfQStats {
    pub clauses_in: usize,
    pub instances: usize,
    pub congruence: usize,
    pub max_vars: usize,
}

/// Why the pass left the input unchanged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Skip {
    Disabled,
    NoLoop,
    OutsideLanguage,
    LoopOk,
    TooManyVars(usize),
}

fn is_x(t: &JTerm) -> bool {
    matches!(t, JTerm::Var { name } if name == "x")
}

/// A neighbour variable (`OT.z`).
fn nvar(t: &JTerm) -> Option<&str> {
    match t {
        JTerm::Var { name } if name != "x" => Some(name),
        _ => None,
    }
}

/// A Skolem term `f(x)` (`OT.f`).
fn is_fx(t: &JTerm) -> bool {
    matches!(t, JTerm::Fun { arg, .. } if is_x(arg))
}

/// An ontology term `OT` (neighbour variable or `f(x)`).
fn is_ot(t: &JTerm) -> bool {
    nvar(t).is_some() || is_fx(t)
}

/// The atom is a loop `R(x,x)` (`SAt.self R`).
fn loop_role(a: &JAtom) -> Option<&str> {
    match a {
        JAtom::Role { role, source, target } if is_x(source) && is_x(target) => Some(role),
        _ => None,
    }
}

/// The atom is an `SAt` (`OA` or a loop).
fn is_sat(a: &JAtom) -> bool {
    match a {
        JAtom::Concept { term, .. } => is_x(term) || is_ot(term),
        JAtom::Role { source, target, .. } => {
            (is_x(source) && (is_x(target) || is_ot(target))) || (is_x(target) && is_ot(source))
        }
        JAtom::Eq { .. } => false,
    }
}

/// The clause is an `SClauseE` meeting `HneF`.
fn in_language(c: &JClause) -> bool {
    c.body.iter().all(|a| match a {
        JAtom::Eq { left, right } => is_fx(left) && is_fx(right),
        _ => is_sat(a),
    }) && c.head.iter().all(|a| match a {
        JAtom::Eq { left, right } => is_ot(left) && is_ot(right),
        _ => is_sat(a),
    })
}

/// The neighbour variable of a non-equation atom (`SAt.var?`).
fn atom_var(a: &JAtom) -> Option<&str> {
    match a {
        JAtom::Concept { term, .. } => nvar(term),
        JAtom::Role { source, target, .. } => nvar(source).or_else(|| nvar(target)),
        JAtom::Eq { .. } => None,
    }
}

/// The role of a role atom over the variable `v` (`SAt.roleAt`).
fn role_at<'a>(a: &'a JAtom, v: &str) -> Option<&'a str> {
    match a {
        JAtom::Role { role, source, target } => {
            if nvar(source) == Some(v) || nvar(target) == Some(v) {
                Some(role)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `svarsE`, without repetitions.
fn svars(c: &JClause) -> Vec<&str> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for a in c.body.iter().chain(c.head.iter()) {
        if matches!(a, JAtom::Eq { .. }) {
            continue;
        }
        if let Some(v) = atom_var(a) {
            if seen.insert(v) {
                out.push(v);
            }
        }
    }
    out
}

/// `eqVars`: the neighbour variables of the head equations (body equations
/// are between Skolem terms in the language).
fn eq_vars(c: &JClause) -> Vec<&str> {
    let mut out = Vec::new();
    for a in &c.head {
        if let JAtom::Eq { left, right } = a {
            for t in [left, right] {
                if let Some(v) = nvar(t) {
                    if !out.contains(&v) {
                        out.push(v);
                    }
                }
            }
        }
    }
    out
}

/// Some loop-role set `Lr` makes every clause meet `LoopOK Lr`
/// (`SelfQRoute.loopOKb`, `loopOK_of_b`). The
/// conditions on `Lr` other than the guard of the equation variables are
/// Horn (`R(x,x)` in a head puts `R` into `Lr`; a role atom over `v` whose
/// body guards of `v` all lie in `Lr` puts its role into `Lr`), and the
/// guard condition is antitone, so it suffices to test the least such set.
pub fn loop_ok_exists(clauses: &[JClause]) -> bool {
    let mut lr: HashSet<&str> = HashSet::new();
    for c in clauses {
        for a in &c.head {
            if let Some(r) = loop_role(a) {
                lr.insert(r);
            }
        }
    }
    let nguard = |lr: &HashSet<&str>, c: &JClause, v: &str| {
        c.body.iter().any(|g| matches!(role_at(g, v), Some(r) if !lr.contains(r)))
    };
    loop {
        let mut changed = false;
        for c in clauses {
            for v in svars(c) {
                if nguard(&lr, c, v) {
                    continue;
                }
                for a in c.body.iter().chain(c.head.iter()) {
                    if let Some(r) = role_at(a, v) {
                        changed |= lr.insert(r);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // `SelfQRoute.loopOKb lr` on every clause (conditions 2 and 3 hold by
    // the construction of `lr`; they are tested as the Lean test states them)
    clauses.iter().all(|c| {
        eq_vars(c).into_iter().all(|v| nguard(&lr, c, v))
            && c.body.iter().chain(c.head.iter()).all(|a| match atom_var(a) {
                Some(v) => match role_at(a, v) {
                    Some(r) => lr.contains(r) || nguard(&lr, c, v),
                    None => true,
                },
                None => true,
            })
            && c.head.iter().all(|a| loop_role(a).is_none_or(|r| lr.contains(r)))
    })
}

/// `List.sublists` order: `sublists [a,b] = [[], [a], [b], [a,b]]`.
fn sublists<'a>(vars: &[&'a str]) -> Vec<Vec<&'a str>> {
    let mut out: Vec<Vec<&'a str>> = vec![Vec::new()];
    for &v in vars {
        let n = out.len();
        for i in 0..n {
            let mut s = out[i].clone();
            s.push(v);
            out.push(s);
        }
    }
    out
}

struct Names {
    self_names: HashMap<String, String>,
    merge: String,
}

impl Names {
    fn new(clauses: &[JClause]) -> Names {
        let mut used: HashSet<String> = HashSet::new();
        let mut roles: Vec<String> = Vec::new();
        let mut seen_roles: HashSet<String> = HashSet::new();
        for c in clauses {
            for a in c.body.iter().chain(c.head.iter()) {
                match a {
                    JAtom::Concept { concept, .. } => {
                        used.insert(concept.clone());
                    }
                    JAtom::Role { role, .. } => {
                        used.insert(role.clone());
                        if seen_roles.insert(role.clone()) {
                            roles.push(role.clone());
                        }
                    }
                    JAtom::Eq { .. } => {}
                }
            }
        }
        let fresh = |used: &mut HashSet<String>, base: String| {
            let mut name = base.clone();
            let mut k = 0usize;
            while used.contains(&name) {
                k += 1;
                name = format!("{base}_{k}");
            }
            used.insert(name.clone());
            name
        };
        let merge = fresh(&mut used, MERGE_ROLE.to_string());
        let mut self_names = HashMap::new();
        for (k, role) in roles.iter().enumerate() {
            let short = role.rsplit(['#', '/']).next().unwrap_or(role);
            let short: String =
                short.chars().map(|ch| if ch.is_ascii_alphanumeric() || ch == '_' { ch } else { '_' }).collect();
            let name = fresh(&mut used, format!("{SELF_PREFIX}{k}__{short}"));
            self_names.insert(role.clone(), name);
        }
        Names { self_names, merge }
    }

    fn self_of(&self, role: &str) -> &str {
        &self.self_names[role]
    }
}

fn var(name: &str) -> JTerm {
    JTerm::Var { name: name.to_string() }
}

fn concept(name: &str, term: JTerm) -> JAtom {
    JAtom::Concept { concept: name.to_string(), term }
}

fn role(name: &str, source: JTerm, target: JTerm) -> JAtom {
    JAtom::Role { role: name.to_string(), source, target }
}

/// `xT`: the term is a variable sent to `x`.
fn x_t(t_set: &[&str], t: &JTerm) -> bool {
    matches!(nvar(t), Some(v) if t_set.contains(&v))
}

/// `tQ T`.
fn t_q(names: &Names, t_set: &[&str], a: &JAtom) -> JAtom {
    match a {
        JAtom::Concept { concept: b, term } => {
            if x_t(t_set, term) {
                concept(b, var("x"))
            } else {
                a.clone()
            }
        }
        JAtom::Role { role: r, source, target } => {
            if is_x(source) && is_x(target) {
                concept(names.self_of(r), var("x"))
            } else if x_t(t_set, source) || x_t(t_set, target) {
                concept(names.self_of(r), var("x"))
            } else {
                a.clone()
            }
        }
        JAtom::Eq { .. } => a.clone(),
    }
}

/// `instQ T oc`, or `None` when `trivT T oc`.
fn inst_q(names: &Names, t_set: &[&str], c: &JClause) -> Option<JClause> {
    let mut body = Vec::with_capacity(c.body.len());
    for a in &c.body {
        // body equations are between Skolem terms (`hne`): unchanged
        body.push(t_q(names, t_set, a));
    }
    let mut head = Vec::with_capacity(c.head.len());
    let mut merges = Vec::new();
    let mut kept = Vec::new();
    for a in &c.head {
        match a {
            JAtom::Eq { left, right } => {
                let (xl, xr) = (x_t(t_set, left), x_t(t_set, right));
                if xl && xr {
                    return None;
                } else if xl {
                    merges.push(role(&names.merge, var("x"), right.clone()));
                } else if xr {
                    merges.push(role(&names.merge, var("x"), left.clone()));
                } else {
                    kept.push(a.clone());
                }
            }
            _ => head.push(t_q(names, t_set, a)),
        }
    }
    head.extend(merges);
    head.extend(kept);
    Some(JClause { body, head })
}

/// `congA` of one atom.
fn cong_a(names: &Names, a: &JAtom, out: &mut Vec<JClause>) {
    let e = &names.merge;
    match a {
        JAtom::Concept { concept: b, term } if !is_x(term) => out.push(JClause {
            body: vec![role(e, var("x"), var("z")), concept(b, var("z"))],
            head: vec![concept(b, var("x"))],
        }),
        JAtom::Role { role: r, source, target } if !(is_x(source) && is_x(target)) => {
            let s = names.self_of(r);
            out.push(JClause {
                body: vec![role(e, var("x"), var("z")), role(r, var("x"), var("z"))],
                head: vec![concept(s, var("x"))],
            });
            out.push(JClause {
                body: vec![role(e, var("x"), var("z")), role(r, var("z"), var("x"))],
                head: vec![concept(s, var("x"))],
            });
        }
        _ => {}
    }
}

/// The instances of one clause (`instQ T oc` for every `T` with `!trivT`).
fn instances_of(names: &Names, c: &JClause) -> Vec<JClause> {
    sublists(&svars(c)).into_iter().filter_map(|t_set| inst_q(names, &t_set, c)).collect()
}

/// The congruence clauses, each once, in order of first occurrence.
fn congruence(names: &Names, clauses: &[JClause]) -> Vec<JClause> {
    let mut cong = Vec::new();
    for c in clauses {
        for a in c.body.iter().chain(c.head.iter()) {
            cong_a(names, a, &mut cong);
        }
    }
    let e = &names.merge;
    cong.push(JClause {
        body: vec![role(e, var("x"), var("z0")), role(e, var("x"), var("z1"))],
        head: vec![JAtom::Eq { left: var("z0"), right: var("z1") }],
    });
    cong.push(JClause { body: vec![role(e, var("x"), var("z"))], head: vec![role(e, var("z"), var("x"))] });
    let mut seen: HashSet<JClause> = HashSet::new();
    cong.retain(|c| seen.insert(c.clone()));
    cong
}

/// `elimQ O` as a JSON clause list (no applicability test).
pub fn elim_q(clauses: &[JClause]) -> (Vec<JClause>, SelfQStats) {
    let names = Names::new(clauses);
    let mut out = Vec::new();
    let mut stats = SelfQStats { clauses_in: clauses.len(), ..SelfQStats::default() };
    for c in clauses {
        stats.max_vars = stats.max_vars.max(svars(c).len());
        let inst = instances_of(&names, c);
        stats.instances += inst.len();
        out.extend(inst);
    }
    let cong = congruence(&names, clauses);
    stats.congruence = cong.len();
    out.extend(cong);
    (out, stats)
}

/// A Lean check that this module's `elim_q` is Lean's `FrontSelfQ.elimQ` on
/// `clauses` (as sets of clauses), with names and Skolem functions numbered:
/// `example : sameSet (elimQ O) E = true := by decide`, where `O` is the
/// input in Lean's syntax and `E` is this module's output translated back.
/// `None` when the input is outside `elimQ`'s source language.
pub fn lean_differential(tag: &str, clauses: &[JClause]) -> Option<String> {
    if !clauses.iter().all(in_language) {
        return None;
    }
    let names = Names::new(clauses);
    let mut con: HashMap<String, usize> = HashMap::new();
    let mut rol: HashMap<String, usize> = HashMap::new();
    let mut fun: HashMap<String, usize> = HashMap::new();
    let idx = |m: &mut HashMap<String, usize>, k: &str| {
        let n = m.len();
        *m.entry(k.to_string()).or_insert(n)
    };
    for c in clauses {
        for a in c.body.iter().chain(c.head.iter()) {
            let terms: Vec<&JTerm> = match a {
                JAtom::Concept { concept, term } => {
                    idx(&mut con, concept);
                    vec![term]
                }
                JAtom::Role { role, source, target } => {
                    idx(&mut rol, role);
                    vec![source, target]
                }
                JAtom::Eq { left, right } => vec![left, right],
            };
            for t in terms {
                if let JTerm::Fun { function, .. } = t {
                    idx(&mut fun, function);
                }
            }
        }
    }
    let self_role: HashMap<&str, &str> =
        names.self_names.iter().map(|(r, s)| (s.as_str(), r.as_str())).collect();
    // clause-local variable numbering, by first occurrence
    fn vmap(c: &JClause) -> HashMap<String, usize> {
        let mut m = HashMap::new();
        let mut see = |t: &JTerm| {
            if let Some(v) = nvar(t) {
                let n = m.len();
                m.entry(v.to_string()).or_insert(n);
            }
        };
        for a in c.body.iter().chain(c.head.iter()) {
            match a {
                JAtom::Concept { term, .. } => see(term),
                JAtom::Role { source, target, .. } | JAtom::Eq { left: source, right: target } => {
                    see(source);
                    see(target)
                }
            }
        }
        m
    }
    let term = |t: &JTerm, vm: &HashMap<String, usize>| -> String {
        match t {
            JTerm::Fun { function, .. } => format!("(.f {})", fun[function]),
            _ => format!("(.z {})", vm[nvar(t).expect("neighbour variable")]),
        }
    };
    let mut src = Vec::new();
    for c in clauses {
        let vm = vmap(c);
        let sat = |a: &JAtom| -> String {
            match a {
                JAtom::Concept { concept, term: t } if is_x(t) => format!(".o (.cx {})", con[concept]),
                JAtom::Concept { concept, term: t } => format!(".o (.cn {} {})", con[concept], term(t, &vm)),
                JAtom::Role { role, source, target } if is_x(source) && is_x(target) => {
                    format!(".self {}", rol[role])
                }
                JAtom::Role { role, source, target } if is_x(source) => {
                    format!(".o (.out {} {})", rol[role], term(target, &vm))
                }
                JAtom::Role { role, source, .. } => format!(".o (.inn {} {})", rol[role], term(source, &vm)),
                JAtom::Eq { .. } => unreachable!(),
            }
        };
        let body: Vec<String> = c.body.iter().filter(|a| !matches!(a, JAtom::Eq { .. })).map(sat).collect();
        let head: Vec<String> = c.head.iter().filter(|a| !matches!(a, JAtom::Eq { .. })).map(sat).collect();
        let eqs = |atoms: &[JAtom]| -> Vec<String> {
            atoms
                .iter()
                .filter_map(|a| match a {
                    JAtom::Eq { left, right } => Some(format!("({}, {})", term(left, &vm), term(right, &vm))),
                    _ => None,
                })
                .collect()
        };
        let heq = eqs(&c.head);
        let hne = eqs(&c.body);
        src.push(format!("⟨[{}], [{}], [{}], [{}]⟩", body.join(", "), head.join(", "), heq.join(", "), hne.join(", ")));
    }
    // this module's output, translated back; instances keep the variable
    // numbering of their source clause, congruence clauses use Lean's
    let mut outs = Vec::new();
    let mut emit = |c: &JClause, vm: &HashMap<String, usize>| {
        let oa = |a: &JAtom| -> String {
            let cn = |name: &str| match self_role.get(name) {
                Some(r) => format!("(.inr {})", rol[*r]),
                None => format!("(.inl {})", con[name]),
            };
            let rn = |name: &str| {
                if name == names.merge {
                    "none".to_string()
                } else {
                    format!("(some {})", rol[name])
                }
            };
            match a {
                JAtom::Concept { concept, term: t } if is_x(t) => format!(".cx {}", cn(concept)),
                JAtom::Concept { concept, term: t } => format!(".cn {} {}", cn(concept), term(t, vm)),
                JAtom::Role { role, source, target } if is_x(source) => {
                    format!(".out {} {}", rn(role), term(target, vm))
                }
                JAtom::Role { role, source, .. } => format!(".inn {} {}", rn(role), term(source, vm)),
                JAtom::Eq { .. } => unreachable!(),
            }
        };
        let body: Vec<String> = c.body.iter().filter(|a| !matches!(a, JAtom::Eq { .. })).map(oa).collect();
        let head: Vec<String> = c.head.iter().filter(|a| !matches!(a, JAtom::Eq { .. })).map(oa).collect();
        let eqs = |atoms: &[JAtom]| -> Vec<String> {
            atoms
                .iter()
                .filter_map(|a| match a {
                    JAtom::Eq { left, right } => Some(format!("({}, {})", term(left, vm), term(right, vm))),
                    _ => None,
                })
                .collect()
        };
        let heq = eqs(&c.head);
        let hne = eqs(&c.body);
        outs.push(format!("⟨[{}], [{}], [{}], [{}]⟩", body.join(", "), head.join(", "), heq.join(", "), hne.join(", ")));
    };
    for c in clauses {
        let vm = vmap(c);
        for inst in instances_of(&names, c) {
            emit(&inst, &vm);
        }
    }
    let cvm: HashMap<String, usize> =
        [("z".to_string(), 0), ("z0".to_string(), 0), ("z1".to_string(), 1)].into_iter().collect();
    for c in congruence(&names, clauses) {
        emit(&c, &cvm);
    }
    Some(format!(
        "/-- `{tag}`: {} source clauses, {} clauses out. -/\nexample : sameSet (elimQ (F := ℕ) (Con := ℕ) (Rol := ℕ)\n    [{}])\n    [{}] = true := by decide\n",
        clauses.len(),
        outs.len(),
        src.join(",\n     "),
        outs.join(",\n     ")
    ))
}

/// Decide whether the pass applies, without building anything.
pub fn applies(clauses: &[JClause]) -> Result<(), Skip> {
    if std::env::var_os("KM_NO_SELFQ").is_some()
        || std::env::var_os("KM_CB_LIVE_STATE").is_some()
        || std::env::var_os("KM_CB_LEAN_REQUIRED").is_some()
    {
        return Err(Skip::Disabled);
    }
    if !has_loop(clauses) {
        return Err(Skip::NoLoop);
    }
    if !clauses.iter().all(in_language) {
        return Err(Skip::OutsideLanguage);
    }
    if loop_ok_exists(clauses) {
        return Err(Skip::LoopOk);
    }
    let k = clauses.iter().map(|c| svars(c).len()).max().unwrap_or(0);
    if k > MAX_VARS {
        return Err(Skip::TooManyVars(k));
    }
    Ok(())
}

/// Certified mode (`KM_CB_CBALG_CHECKER`, docs/CB-RUST-REFINEMENT.md 5.0i):
/// an input with loops runs on Lean's `FrontSelf.elimS` (with an equation:
/// `FrontSelfQ.elimQ`, as `elim_q`) with
/// the loop symbol of `R` named `__self__<k>__<R>` (`FrontSelfN.elimN`):
/// every instance of every clause with a set of its neighbour variables sent
/// to `x`, no merge role and no congruence clauses.  Returns the clauses and
/// the loop concept of every role of the input.  The checker recomputes
/// `elimN` from the input (carried in the snapshot) and compares, so this
/// pass is not trusted.  `None` (run on the input as it is) when the input
/// has no loop, lies outside the language, or has a clause
/// with more than `MAX_VARS` neighbour variables.
pub fn certified_elim_s(clauses: &[JClause]) -> Option<(Vec<JClause>, Vec<(String, String)>)> {
    if std::env::var_os("KM_CB_CBALG_CHECKER").is_none() || !has_loop(clauses) {
        return None;
    }
    if !clauses.iter().all(in_language) {
        return None;
    }
    if clauses.iter().map(|c| svars(c).len()).max().unwrap_or(0) > MAX_VARS {
        return None;
    }
    let names = Names::new(clauses);
    // with an equation: Lean's `elimQ` (merge role and congruence clauses,
    // `FrontSelfNQ.elimNQ`); without: `elimS` (`FrontSelfN.elimN`)
    if clauses.iter().any(|c| c.body.iter().chain(c.head.iter()).any(|a| matches!(a, JAtom::Eq { .. }))) {
        let (out, _) = elim_q(clauses);
        let mut map: Vec<(String, String)> =
            names.self_names.iter().map(|(r, c)| (r.clone(), c.clone())).collect();
        map.sort();
        return Some((out, map));
    }
    let mut out = Vec::new();
    for c in clauses {
        out.extend(instances_of(&names, c));
    }
    let mut map: Vec<(String, String)> =
        names.self_names.iter().map(|(r, c)| (r.clone(), c.clone())).collect();
    map.sort();
    Some((out, map))
}

/// Some clause has a loop atom `R(x,x)`.
pub fn has_loop(clauses: &[JClause]) -> bool {
    clauses.iter().any(|c| c.body.iter().chain(c.head.iter()).any(|a| loop_role(a).is_some()))
}

/// Some clause has an equation in its head.
pub fn has_head_eq(clauses: &[JClause]) -> bool {
    clauses.iter().any(|c| c.head.iter().any(|a| matches!(a, JAtom::Eq { .. })))
}

/// The clauses the CB engine runs on: `elimQ` of the input when the pass
/// applies, `None` (use the input as it is) otherwise.
pub fn prepare(clauses: &[JClause]) -> Option<Vec<JClause>> {
    let decision = applies(clauses);
    let diag = std::env::var_os("KM_DIAG_SELFQ").is_some();
    match decision {
        Ok(()) => {
            let (out, stats) = elim_q(clauses);
            if diag {
                eprintln!(
                    "KM_DIAG_SELFQ applied clauses_in={} instances={} congruence={} max_vars={}",
                    stats.clauses_in, stats.instances, stats.congruence, stats.max_vars
                );
            }
            Some(out)
        }
        Err(skip) => {
            if diag && skip != Skip::NoLoop {
                eprintln!("KM_DIAG_SELFQ skipped {skip:?}");
            }
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn x() -> JTerm {
        var("x")
    }
    fn f(name: &str) -> JTerm {
        JTerm::Fun { function: name.to_string(), arg: Box::new(x()) }
    }
    fn cl(body: Vec<JAtom>, head: Vec<JAtom>) -> JClause {
        JClause { body, head }
    }
    fn same(a: &[JClause], b: &[JClause]) {
        let show = |v: &[JClause]| serde_json::to_string_pretty(v).unwrap();
        assert!(a == b, "got\n{}\nexpected\n{}", show(a), show(b));
    }

    /// The probe `s30_probes/l8`: `Functional(r)`, `A ⊑ ∃r.Self`, `s ⊑ r`,
    /// `A ⊑ ∃s.C`, `∃s.Self ⊑ B` (KM's clauses without the definers).
    fn l8() -> Vec<JClause> {
        vec![
            cl(vec![concept("A", x())], vec![role("r", x(), x())]),
            cl(vec![concept("A", x())], vec![role("s", x(), f("f1"))]),
            cl(vec![concept("A", x())], vec![concept("C", f("f1"))]),
            cl(vec![role("s", x(), x())], vec![concept("B", x())]),
            cl(
                vec![role("r", x(), var("y0")), role("r", x(), var("y1"))],
                vec![JAtom::Eq { left: var("y0"), right: var("y1") }],
            ),
            cl(vec![role("s", x(), var("y"))], vec![role("r", x(), var("y"))]),
        ]
    }

    #[test]
    fn sublists_follow_lean_order() {
        let _test_env = crate::test_env::read();
        assert_eq!(sublists(&["a", "b"]), vec![vec![], vec!["a"], vec!["b"], vec!["a", "b"]]);
        assert_eq!(sublists(&["a", "b", "c"]).len(), 8);
    }

    #[test]
    fn l8_triggers_and_matches_elim_q() {
        let _test_env = crate::test_env::read();
        let o = l8();
        assert!(!loop_ok_exists(&o));
        assert!(o.iter().all(in_language));
        let (out, stats) = elim_q(&o);
        // instances: 1 + 1 + 1 + 1 + (4 - 1 trivial) + 2
        assert_eq!(stats.instances, 9);
        let r_self = "__self__0__r";
        let s_self = "__self__1__s";
        let e = MERGE_ROLE;
        let expect_inst = vec![
            cl(vec![concept("A", x())], vec![concept(r_self, x())]),
            cl(vec![concept("A", x())], vec![role("s", x(), f("f1"))]),
            cl(vec![concept("A", x())], vec![concept("C", f("f1"))]),
            cl(vec![concept(s_self, x())], vec![concept("B", x())]),
            cl(
                vec![role("r", x(), var("y0")), role("r", x(), var("y1"))],
                vec![JAtom::Eq { left: var("y0"), right: var("y1") }],
            ),
            cl(vec![concept(r_self, x()), role("r", x(), var("y1"))], vec![role(e, x(), var("y1"))]),
            cl(vec![role("r", x(), var("y0")), concept(r_self, x())], vec![role(e, x(), var("y0"))]),
            cl(vec![role("s", x(), var("y"))], vec![role("r", x(), var("y"))]),
            cl(vec![concept(s_self, x())], vec![concept(r_self, x())]),
        ];
        same(&out[..9], &expect_inst);
        let cong = &out[9..];
        let z = || var("z");
        let expect_cong = vec![
            cl(vec![role(e, x(), z()), role("s", x(), z())], vec![concept(s_self, x())]),
            cl(vec![role(e, x(), z()), role("s", z(), x())], vec![concept(s_self, x())]),
            cl(vec![role(e, x(), z()), concept("C", z())], vec![concept("C", x())]),
            cl(vec![role(e, x(), z()), role("r", x(), z())], vec![concept(r_self, x())]),
            cl(vec![role(e, x(), z()), role("r", z(), x())], vec![concept(r_self, x())]),
            cl(
                vec![role(e, x(), var("z0")), role(e, x(), var("z1"))],
                vec![JAtom::Eq { left: var("z0"), right: var("z1") }],
            ),
            cl(vec![role(e, x(), z())], vec![role(e, z(), x())]),
        ];
        same(cong, &expect_cong);
        assert_eq!(stats.congruence, 7);
    }

    #[test]
    fn loop_ok_inputs_are_left_alone() {
        let _test_env = crate::test_env::read();
        // `Functional(s)`, a loop on an unrelated role `r` read by `∃r.B ⊑ C`
        // (the witness of `NVLoopRun`): `Lr = {r}` meets `LoopOK`.
        let o = vec![
            cl(vec![concept("A", x())], vec![role("r", x(), x())]),
            cl(vec![role("r", x(), var("y")), concept("B", var("y"))], vec![concept("C", x())]),
            cl(
                vec![role("s", x(), var("y0")), role("s", x(), var("y1"))],
                vec![JAtom::Eq { left: var("y0"), right: var("y1") }],
            ),
        ];
        assert!(loop_ok_exists(&o));
        // a counted super-role of the loop role does not meet it
        let mut o2 = o.clone();
        o2.push(cl(vec![role("r", x(), var("y"))], vec![role("s", x(), var("y"))]));
        assert!(!loop_ok_exists(&o2));
        // no loop at all: untouched
        assert!(!has_loop(&o[2..]));
    }

    #[test]
    fn outside_the_language_is_left_alone() {
        let _test_env = crate::test_env::read();
        let o = vec![
            cl(vec![concept("A", x())], vec![role("r", x(), x())]),
            cl(vec![concept("A", x())], vec![JAtom::Eq { left: x(), right: JTerm::Ind { name: "o".into() } }]),
        ];
        assert!(!o.iter().all(in_language));
        let o = vec![cl(
            vec![role("r", x(), var("y")), role("r", x(), var("z"))],
            vec![JAtom::Eq { left: x(), right: var("y") }],
        )];
        assert!(!in_language(&o[0]));
    }

    #[test]
    fn fresh_names_avoid_clashes() {
        let _test_env = crate::test_env::read();
        let o = vec![
            cl(vec![concept("__self__0__r", x())], vec![role("r", x(), x())]),
            cl(vec![role("__merge__", x(), var("y"))], vec![concept("B", var("y"))]),
        ];
        let n = Names::new(&o);
        assert_eq!(n.merge, "__merge___1");
        assert_eq!(n.self_of("r"), "__self__0__r_1");
        let n2 = Names::new(&[cl(vec![], vec![role("http://ex.org/a#r-x", x(), x())])]);
        assert_eq!(n2.self_of("http://ex.org/a#r-x"), "__self__0__r_x");
        assert!(crate::calc::is_internal_concept(n2.self_of("http://ex.org/a#r-x")));
    }

    /// Writes Lean checks for the JSON clause files listed in
    /// `KM_SELFQ_LEAN_IN` (one path per line) to `KM_SELFQ_LEAN_OUT`.
    #[test]
    #[ignore]
    fn export_lean_differential() {
        let _test_env = crate::test_env::read();
        let Ok(list) = std::env::var("KM_SELFQ_LEAN_IN") else { return };
        let out = std::env::var("KM_SELFQ_LEAN_OUT").expect("KM_SELFQ_LEAN_OUT");
        let mut text = String::new();
        for path in std::fs::read_to_string(list).unwrap().lines().filter(|l| !l.is_empty()) {
            let input: crate::json_io::JInput =
                serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
            let tag = std::path::Path::new(path).file_stem().unwrap().to_string_lossy().to_string();
            let applies = applies(&input.clauses);
            match lean_differential(&tag, &input.clauses) {
                Some(check) => {
                    text.push_str(&format!("-- {tag}: pass {:?}\n", applies));
                    text.push_str(&check);
                    text.push('\n');
                }
                None => text.push_str(&format!("-- {tag}: outside the language ({:?})\n\n", applies)),
            }
        }
        std::fs::write(out, text).unwrap();
    }
}
