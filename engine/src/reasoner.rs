//! Adapter: parse the JSON DL-clause input into the calculus representation,
//! run the disjunctive context-calculus `Engine`, and expose subsumptions,
//! derived clauses, and consistency.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use rayon::prelude::*;

use crate::calc::*;
use crate::clause::OntologyClause;
use crate::engine::{Engine, PreparedOntology, RetainedInsertBoundary, RetainedInsertStats};
use crate::json_io::{JAtom, JClause, JTerm};

fn short(name: &str) -> &str {
    name.rsplit(['#', '/']).next().unwrap_or(name)
}

/// Outcome of one branch of the Direction-B splitting search
/// (docs/DISJUNCTION-SPLITTING.md).
enum SplitBranch {
    /// The branch derived ⊥ — impossible under its decisions.
    Closed,
    /// A leaf model; the concept iris forced as `⊤ → B(x)` units in it.
    Open(BTreeSet<Iri>),
    /// A residual disjunction could not be split (a role/equality/successor
    /// disjunct, or the per-query node budget was exhausted): the driver falls
    /// back to the complete default engine for this query.
    Foreign,
}

/// Reasoner: parses input clauses, then classifies by running the verified
/// context-calculus `Engine` over disjoint chunks of the named query concepts
/// **in parallel** (rayon), merging the per-chunk results.  Each query's
/// subsumptions are independent of the others (the shared successor context is
/// only an optimisation), so chunked classification is sound and deterministic;
/// the engine core is unchanged.  Set `KM_THREADS=1` to force sequential mode.
pub struct Reasoner {
    sig0: Sig,
    clauses0: Vec<OntologyClause>,
    dropped: usize,
    subs: BTreeMap<String, BTreeSet<String>>,
    inconsistent: bool,
    incomplete: bool,
    num_ctx: usize,
    /// Present only when KM_CB_LIVE_STATE requests proof evidence. Certified
    /// emission must observe one complete engine, so this mode uses the exact
    /// sequential schedule and retains that engine until serialization.
    certificate_engine: Option<Box<Engine>>,
    /// Present only when `KM_EXPORT_MODEL_ACTIVE` is set: context-graph shards
    /// extracted directly from the answering run's saturated `Engine` workers.
    export_shards: Vec<Result<crate::engine::CbExportShard, String>>,
    export_mutual_unit_groups: Vec<(String, Vec<String>)>,
    /// Certified mode with loops (`selfq::certified_elim_s`): the input
    /// clauses with their loop atoms, interned with the run's symbols, and the
    /// loop concept of each role (role id, concept id).  Written into the
    /// snapshot (`loop_source`, `loop_concepts`) for the checker.
    loop_source: Vec<OntologyClause>,
    loop_concepts: Vec<(Iri, Iri)>,
    /// Anytime mode (`orchestrate::anytime`): the engines write their derived
    /// subsumptions to snapshot files while they run. Off unless the
    /// production call site enables it and the anytime supervisor asked.
    anytime_input: Option<std::sync::Arc<str>>,
}

#[derive(Clone)]
struct Builder {
    sig: Sig,
    /// global function-symbol interner (function name -> f index >= 1)
    fn_id: HashMap<String, i32>,
    /// individual interner (name -> id >= 1); only populated in nominal mode
    ind_id: HashMap<String, i32>,
    /// KM_NOMINALS: accept individual terms (ALCHOIQ nominal rules,
    /// docs/NOMINALS-CB.md Phase 1). Off: clauses with individuals are
    /// dropped and counted, as before.
    nominals: bool,
    dropped: usize,
}

/// Exact production parser state needed to bind a typed CB source to the same
/// symbols and normalized clauses that `Reasoner::new` consumes. Keeping this
/// adapter beside `Builder` prevents the certificate compiler from duplicating
/// interning, variable allocation, sorting, or equality handling.
pub(crate) struct CbProductionInput {
    pub(crate) concept_names: Vec<String>,
    pub(crate) role_names: Vec<String>,
    pub(crate) function_ids: HashMap<String, i32>,
    pub(crate) individual_ids: HashMap<String, i32>,
    pub(crate) clauses: Vec<OntologyClause>,
    pub(crate) dropped: usize,
}

pub(crate) fn cb_production_input(input: &[JClause]) -> CbProductionInput {
    let mut builder = Builder::new();
    let clauses = builder.clauses(input);
    CbProductionInput {
        concept_names: builder.sig.concept_names,
        role_names: builder.sig.role_names,
        function_ids: builder.fn_id,
        individual_ids: builder.ind_id,
        clauses,
        dropped: builder.dropped,
    }
}

pub(crate) fn load_clauses_for_cb_model(
    input: &[JClause],
) -> Result<(Sig, Vec<OntologyClause>, usize), String> {
    let mut builder = Builder::new();
    let clauses = builder.clauses(input);
    if builder.dropped > 0 {
        return Err(format!("cb-horn builder dropped {} clause(s)", builder.dropped));
    }
    let nf = builder.fn_id.len();
    Ok((builder.sig, clauses, nf))
}

/// Number of individuals from which the data-sort marker is ordered last
/// (`Builder::intern_data_sort_last`).
const DATA_SORT_LAST_MIN_INDIVIDUALS: usize = 64;

impl Builder {
    /// Give the data-sort marker `__data__` (`frontend::sorts::DATA_SORT`)
    /// the largest concept id, keeping the relative order of every other
    /// concept. Internal concepts are totally ordered by id in the Sequoia
    /// regimes (`calc::pred_lteq_base`), so this makes `D(t)` the maximal
    /// literal of a relativized fact `→ C(t) ∨ D(t)` on its term. On every
    /// object term (any term with an object-sorted unit `A(t)`, where
    /// `A ⊓ D ⊑ ⊥`), Hyper then resolves `D(t)` away at once and the unit
    /// `→ C(t)` subsumes the relativized clause; with the marker below the
    /// definers, `D(t)` rides along as a non-maximal literal in every
    /// consequence of `C(t)` (ore_ont_7610: 46,944 ground-context clauses,
    /// twice the count without the sort clauses). The ordered-resolution
    /// arguments hold for every total order on internal concepts
    /// (`CompletenessOrdered.lean` is stated for an arbitrary
    /// `LinearOrder`; R2 of the context regime filters ground atoms by
    /// individuals, not by concept), and ids are assigned by first
    /// occurrence in the clause stream, which carries no meaning of its own.
    /// Only nominal mode emits the marker; the method is a no-op otherwise.
    ///
    /// The order is a choice among exact orders, made for speed: it pays
    /// where the ground context instantiates the relativized facts at many
    /// individuals (each pinned to the object sort), and it costs where
    /// objectness of a context's central term is known only late (the
    /// generated seed m2313 takes 0.2 s with the first-occurrence order and
    /// 47 s with the marker last). It is therefore applied from
    /// `DATA_SORT_LAST_MIN_INDIVIDUALS` individuals on.
    fn intern_data_sort_last(&mut self, input: &[JClause]) {
        const MARKER: &str = crate::frontend::sorts::DATA_SORT;
        if !self.nominals
            || !self.sig.concept_names.is_empty()
            || std::env::var_os("KM_DATA_SORT_FIRST_SEEN").is_some()
        {
            return;
        }
        let mentions = |atoms: &[JAtom]| {
            atoms.iter().any(|a| matches!(a, JAtom::Concept { concept, .. } if concept == MARKER))
        };
        if !input.iter().any(|c| mentions(&c.body) || mentions(&c.head)) {
            return;
        }
        // Intern exactly as the real pass does, on a scratch builder, to
        // learn the first-occurrence order of every concept.
        let mut probe = Builder {
            sig: Sig::default(),
            fn_id: HashMap::new(),
            ind_id: HashMap::new(),
            nominals: self.nominals,
            dropped: 0,
        };
        for clause in input {
            let _ = probe.clause(clause);
        }
        if probe.sig.concept_names.last().map(String::as_str) == Some(MARKER)
            || probe.ind_id.len() < DATA_SORT_LAST_MIN_INDIVIDUALS
        {
            return;
        }
        for name in probe.sig.concept_names.iter().filter(|name| name.as_str() != MARKER) {
            self.sig.concept(name);
        }
        self.sig.concept(MARKER);
    }

    fn new() -> Builder {
        Builder {
            sig: Sig::default(),
            fn_id: HashMap::new(),
            ind_id: HashMap::new(),
            nominals: std::env::var_os("KM_NOMINALS").is_some(),
            dropped: 0,
        }
    }

    fn function(&mut self, name: &str) -> i32 {
        if let Some(&id) = self.fn_id.get(name) {
            return id;
        }
        let id = self.fn_id.len() as i32 + 1;
        self.fn_id.insert(name.to_string(), id);
        id
    }

    fn individual(&mut self, name: &str) -> i32 {
        if let Some(&id) = self.ind_id.get(name) {
            return id;
        }
        let id = self.ind_id.len() as i32 + 1;
        self.ind_id.insert(name.to_string(), id);
        id
    }

    /// Map a JTerm to a calculus Term using a per-clause variable map.
    /// Returns None if the term is an unsupported individual/nominal/aux.
    fn term(&mut self, t: &JTerm, varmap: &mut HashMap<String, Term>) -> Option<Term> {
        match t {
            JTerm::Var { name } => {
                if name == "x" {
                    return Some(X);
                }
                // The normalized frontend reserves `y` for the distinguished
                // predecessor/neighbour variable used by Succ/Pred. Further
                // variables start at z₁ below. Without this branch `y` was
                // accidentally allocated as z₁, leaving Y unused and making
                // the production ontology differ from both the calculus rules
                // and the certified source encoding.
                if name == "y" {
                    return Some(Y);
                }
                if let Some(&v) = varmap.get(name) {
                    return Some(v);
                }
                // assign next neighbour variable z_i (i >= 1), i.e. ids -2, -3, ...
                let next = varmap
                    .values()
                    .filter(|&&v| is_neighbour(v) && v != Y)
                    .count() as i32
                    + 1;
                let v = zvar(next);
                varmap.insert(name.clone(), v);
                Some(v)
            }
            JTerm::Fun { function, arg } => {
                // function terms must be f(x)
                match arg.as_ref() {
                    JTerm::Var { name } if name == "x" => {}
                    _ => return None,
                }
                Some(fterm(self.function(function)))
            }
            // individuals: accepted in nominal mode (ALCHOIQ rules,
            // docs/NOMINALS-CB.md Phase 1); otherwise unsupported and the
            // clause is dropped+counted as before. Aux constants stay
            // unsupported.
            JTerm::Ind { name } => {
                if self.nominals {
                    Some(ind_term(self.individual(name)))
                } else {
                    None
                }
            }
            JTerm::Aux { .. } => None,
        }
    }

    fn atom_pred(&mut self, a: &JAtom, varmap: &mut HashMap<String, Term>) -> Option<Pred> {
        match a {
            JAtom::Concept { concept, term } => {
                let t = self.term(term, varmap)?;
                let iri = self.sig.concept(concept);
                // Only the canonical OWL vocabulary denotes bottom. A source
                // class in another namespace may legitimately have the local
                // name `Nothing`; treating that class as bottom makes ordinary
                // subclass axioms spuriously unsatisfiable.
                if concept == "owl:Nothing" || concept == "http://www.w3.org/2002/07/owl#Nothing" {
                    self.sig.bottom = Some(iri);
                }
                Some(Pred::Concept { iri, t })
            }
            JAtom::Role {
                role,
                source,
                target,
            } => {
                let s = self.term(source, varmap)?;
                let t = self.term(target, varmap)?;
                let iri = self.sig.role(role);
                Some(Pred::Role { iri, s, t })
            }
            JAtom::Eq { .. } => None,
        }
    }

    fn atom_lit(&mut self, a: &JAtom, varmap: &mut HashMap<String, Term>) -> Option<Lit> {
        match a {
            JAtom::Eq { left, right } => {
                let l = self.term(left, varmap)?;
                let r = self.term(right, varmap)?;
                Some(Lit::eq(l, r))
            }
            _ => self.atom_pred(a, varmap).map(Lit::P),
        }
    }

    /// Parse a JClause to an OntologyClause; None if unsupported / non-normal.
    fn clause(&mut self, c: &JClause) -> Option<OntologyClause> {
        let mut varmap: HashMap<String, Term> = HashMap::new();
        // A ground negative role assertion `R(a,b) → ⊥` has no normal form
        // here: the former rewrite `R(x,b) → x ≉ a` was refuted by any
        // `R(a,c)`, because Hyper binds the non-central individual `b` like a
        // variable (`{r(a,b), ¬r(a,c)}` came out inconsistent). The frontend
        // emits the exact guarded form `{a}(x) ∧ R(x,y) ∧ {b}(y) → ⊥`
        // (`preprocess::guarded_negative_role_assertions`); any other producer
        // of the ground form gets it dropped and counted.
        if self.nominals && c.head.is_empty() {
            if let [JAtom::Role { source: JTerm::Ind { .. }, target: JTerm::Ind { .. }, .. }] =
                c.body.as_slice()
            {
                return None;
            }
        }
        if self.nominals {
            match ground_concept_body(c) {
                GroundBody::None => {}
                // `C₁(a) ∧ … ∧ Cₖ(a) → Δ` is `∀x. C₁(x) ∧ … ∧ Cₖ(x) → x ≉ a ∨ Δ[a/x]`:
                // the same central-variable guard as the negative role
                // assertion above. Hyper binds a non-central body term like a
                // variable, so the ground form would fire on every term.
                GroundBody::Guard(guarded) => return self.clause(&guarded),
                // Any other ground body atom (several individuals, a
                // variable next to an individual, a role with one individual
                // endpoint) has no such normal form here: drop and count it,
                // so the published answer reports it.
                GroundBody::Unsupported => return None,
            }
        }
        let mut body: Vec<Pred> = Vec::new();
        // A body equality `a ≈ b` is a negative equality literal: the clause
        // `{a≈b} ∧ Γ → Δ` is logically `Γ → Δ ∨ a ≉ b`.  We move such body
        // equalities to the head as inequalities (this is how the normaliser
        // encodes the distinctness of number-restriction witnesses, e.g.
        // `{f_i ≈ f_j, Q} → ⊥` meaning `f_i ≠ f_j`).
        let mut body_ineqs: Vec<Lit> = Vec::new();
        for a in &c.body {
            match a {
                JAtom::Eq { left, right } => {
                    // `y ≈ a` with a non-central variable `y` would become the
                    // head literal `y ≉ a` on a neighbour; that shape is not
                    // treated exactly (an individual is matched like a
                    // variable off the central position). Drop and count it.
                    let off_center = |t: &JTerm| matches!(t, JTerm::Var { name } if name != "x");
                    let ind = |t: &JTerm| matches!(t, JTerm::Ind { .. });
                    if (ind(left) && off_center(right)) || (ind(right) && off_center(left)) {
                        return None;
                    }
                    let l = self.term(left, &mut varmap)?;
                    let r = self.term(right, &mut varmap)?;
                    body_ineqs.push(Lit::ineq(l, r));
                }
                _ => {
                    let p = self.atom_pred(a, &mut varmap)?;
                    body.push(p);
                }
            }
        }
        // Normal-form requirement: every body *role* mentions the central
        // variable.  Body concepts may be on a neighbour variable (e.g. `C(y)`
        // in `R(x,y) ∧ C(y) -> D(x)`), which is guarded by a body role.  Only
        // role-chain / transitivity clauses with a `R(z_i, z_j)` body role
        // (no central variable) are out of the ALCHIQ clause normal form; they
        // require the role-automaton transformation, so we drop them soundly
        // and report the count.
        let normal = body.iter().all(|p| match p {
            Pred::Concept { .. } => true,
            Pred::Role { s, t, .. } => is_central(*s) || is_central(*t),
        });
        if !normal {
            return None;
        }
        let mut head: Vec<Lit> = body_ineqs;
        for a in &c.head {
            let l = self.atom_lit(a, &mut varmap)?;
            head.push(l);
        }
        // Guard requirement: every neighbour variable of the clause occurs in
        // a body role atom with the central variable. Hyper instantiates a
        // neighbour variable only with a term of the context, so an
        // unguarded one (the value singleton `v(y₀) ∧ v(y₁) → y₀ ≈ y₁`,
        // which the frontend keeps for a value it cannot elide) would be
        // matched within one context only, while it speaks about all
        // elements of the model: the probe s29_probes/v2 lost
        // `A ⊑ ⊥` that way. The completeness theorems assume this guard
        // (`GuardedE`, docs/CB-ALGORITHM-PROOF.md section 4.43), so such a
        // clause is dropped and counted, and the route declines.
        if !guarded_neighbours(&body, &head) {
            return None;
        }
        Some(OntologyClause::new(body, head))
    }

    fn clauses(&mut self, input: &[JClause]) -> Vec<OntologyClause> {
        self.intern_data_sort_last(input);
        let mut clauses = Vec::with_capacity(input.len());
        // Concept names of dropped clauses keep a query: a class named only
        // by a dropped clause (a ground ABox fact outside nominal mode) would
        // otherwise have no context, and the answer would publish it with no
        // superclass even when `⊤` has one. `C(x) → C(x)` adds no constraint.
        // See results/agents/2026-11-03/cb-s974 (forced `ht_rules` route).
        let mut orphans: Vec<String> = Vec::new();
        let localized = localized_value_singletons(input);
        for clause in input {
            if !localized.is_empty() && value_singleton_of(clause).is_some_and(|v| localized.contains(v)) {
                continue;
            }
            match self.clause(clause) {
                Some(clause) => clauses.push(clause),
                None => {
                    self.dropped += 1;
                    for atom in clause.body.iter().chain(clause.head.iter()) {
                        if let JAtom::Concept { concept, .. } = atom {
                            if !crate::calc::is_internal_concept(concept) {
                                orphans.push(concept.clone());
                            }
                        }
                    }
                }
            }
        }
        orphans.sort_unstable();
        orphans.dedup();
        for concept in orphans {
            let atom = JAtom::Concept {
                concept,
                term: JTerm::Var { name: "x".to_string() },
            };
            if let Some(tautology) = self.clause(&JClause { body: vec![atom.clone()], head: vec![atom] }) {
                clauses.push(tautology);
            }
        }
        clauses
    }
}

/// The value `v` of a value singleton clause `v(y₀) ∧ v(y₁) → y₀ ≈ y₁`
/// (`datatypes::singleton_clause`).
fn value_singleton_of(c: &JClause) -> Option<&str> {
    let ([JAtom::Concept { concept: a, term: s }, JAtom::Concept { concept: b, term: t }], [JAtom::Eq { left, right }]) =
        (c.body.as_slice(), c.head.as_slice())
    else {
        return None;
    };
    let var = |t: &JTerm| matches!(t, JTerm::Var { name } if name != "x");
    (a == b && a.starts_with("__dt__val__") && var(s) && var(t) && s != t
        && ((left == s && right == t) || (left == t && right == s)))
        .then_some(a.as_str())
}

/// The values whose guarded local singletons
/// `p(x,y₀) ∧ q(x,y₁) ∧ v(y₀) ∧ v(y₁) → y₀ ≈ y₁` the frontend wrote
/// (`datatypes::SingletonMode::Local`: a fully decided value, no key, no
/// rule). For them the local singletons give the answers of the unguarded
/// singleton clause (`lean/ContextCalculus/DataSingLocal.lean`), so the
/// reader leaves the singleton clause out without counting it; every other
/// singleton clause is dropped and counted (`guarded_neighbours`).
fn localized_value_singletons(input: &[JClause]) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    for c in input {
        let ([JAtom::Eq { left, right }], 4) = (c.head.as_slice(), c.body.len()) else { continue };
        let var = |t: &JTerm, x: bool| matches!(t, JTerm::Var { name } if (name == "x") == x);
        if left == right || !var(left, false) || !var(right, false) {
            continue;
        }
        // Each of `y₀`, `y₁` has one role atom from `x` and one value atom.
        let mut value: Option<&str> = None;
        let ok = [left, right].iter().all(|y| {
            let roles = c.body.iter().filter(|a| matches!(a,
                JAtom::Role { source, target, .. } if var(source, true) && target == *y)).count();
            let values: Vec<&str> = c.body.iter().filter_map(|a| match a {
                JAtom::Concept { concept, term } if term == *y && concept.starts_with("__dt__val__") =>
                    Some(concept.as_str()),
                _ => None,
            }).collect();
            roles == 1 && values.len() == 1 && *value.get_or_insert(values[0]) == values[0]
        });
        if ok {
            if let Some(v) = value {
                out.insert(v);
            }
        }
    }
    out
}

/// Every neighbour variable of the clause `body → head` occurs in a body role
/// atom together with the central variable (the guard of `GuardedE` in
/// `lean/ContextCalculus/CBAlg/EqGlobal.lean`; `DataSingRoute.nbrGuardB`).
fn guarded_neighbours(body: &[Pred], head: &[Lit]) -> bool {
    let guarded = |v: Term| {
        body.iter().any(|p| match p {
            Pred::Role { s, t, .. } => (*s == v && is_central(*t)) || (*t == v && is_central(*s)),
            Pred::Concept { .. } => false,
        })
    };
    let ok = |t: Term| !is_neighbour(t) || guarded(t);
    body.iter().all(|p| match p {
        Pred::Concept { t, .. } => ok(*t),
        Pred::Role { s, t, .. } => ok(*s) && ok(*t),
    }) && head.iter().all(|l| match l {
        Lit::P(Pred::Concept { t, .. }) => ok(*t),
        Lit::P(Pred::Role { s, t, .. }) | Lit::Eq { s, t } | Lit::Ineq { s, t } => ok(*s) && ok(*t),
    })
}

/// Shape of a clause's ground (individual-bearing) body atoms, for the
/// nominal loader. Body equalities between individuals
/// (`DifferentIndividuals`) and the all-ground negative role assertion are
/// handled elsewhere and are not reported here.
enum GroundBody {
    /// No body concept or role atom mentions an individual.
    None,
    /// Every body atom is a concept atom on one individual `a` and the head
    /// mentions no variable: the guarded clause
    /// `C₁(x) ∧ … ∧ Cₖ(x) ∧ x≈a → Δ[a/x]` (the body equality becomes the head
    /// literal `x ≉ a`).
    Guard(JClause),
    /// A ground body atom outside that shape.
    Unsupported,
}

fn ground_concept_body(c: &JClause) -> GroundBody {
    fn ind(t: &JTerm) -> Option<&str> {
        match t {
            JTerm::Ind { name } => Some(name),
            _ => None,
        }
    }
    fn mentions_ind(t: &JTerm) -> bool {
        match t {
            JTerm::Ind { .. } => true,
            JTerm::Fun { arg, .. } => mentions_ind(arg),
            _ => false,
        }
    }
    fn mentions_var(t: &JTerm) -> bool {
        match t {
            JTerm::Var { .. } => true,
            JTerm::Fun { arg, .. } => mentions_var(arg),
            _ => false,
        }
    }
    let ground = c.body.iter().any(|a| match a {
        JAtom::Concept { term, .. } => mentions_ind(term),
        JAtom::Role { source, target, .. } => mentions_ind(source) || mentions_ind(target),
        JAtom::Eq { .. } => false,
    });
    if !ground {
        return GroundBody::None;
    }
    // The all-ground negative role assertion keeps its dedicated rewrite.
    if c.head.is_empty()
        && matches!(c.body.as_slice(), [JAtom::Role { source: JTerm::Ind { .. }, target: JTerm::Ind { .. }, .. }])
    {
        return GroundBody::None;
    }
    let mut individual: Option<&str> = None;
    for atom in &c.body {
        let JAtom::Concept { term, .. } = atom else { return GroundBody::Unsupported };
        let Some(name) = ind(term) else { return GroundBody::Unsupported };
        if individual.is_some_and(|seen| seen != name) {
            return GroundBody::Unsupported;
        }
        individual = Some(name);
    }
    let head_has_var = c.head.iter().any(|a| match a {
        JAtom::Concept { term, .. } => mentions_var(term),
        JAtom::Role { source, target, .. } => mentions_var(source) || mentions_var(target),
        JAtom::Eq { left, right } => mentions_var(left) || mentions_var(right),
    });
    if head_has_var {
        return GroundBody::Unsupported;
    }
    let a = individual.expect("a ground body has an individual").to_string();
    let x = || JTerm::Var { name: "x".to_string() };
    let subst = |t: &JTerm| match t {
        JTerm::Ind { name } if *name == a => x(),
        other => other.clone(),
    };
    let mut body: Vec<JAtom> = c.body.iter().map(|atom| match atom {
        JAtom::Concept { concept, .. } => JAtom::Concept { concept: concept.clone(), term: x() },
        other => other.clone(),
    }).collect();
    body.push(JAtom::Eq { left: x(), right: JTerm::Ind { name: a.clone() } });
    let head = c.head.iter().map(|atom| match atom {
        JAtom::Concept { concept, term } => JAtom::Concept { concept: concept.clone(), term: subst(term) },
        JAtom::Role { role, source, target } => JAtom::Role {
            role: role.clone(), source: subst(source), target: subst(target),
        },
        JAtom::Eq { left, right } => JAtom::Eq { left: subst(left), right: subst(right) },
    }).collect();
    GroundBody::Guard(JClause { body, head })
}

/// Does some clause with a variable or a Skolem term mention an individual?
/// Only then can a non-ground context acquire a ground interface with the
/// nominal ground context (`calc::set_ground_interfaces`).
fn has_ground_interface(clauses: &[OntologyClause]) -> bool {
    clauses.iter().any(|clause| {
        let mut individual = false;
        let mut other = false;
        let mut see = |t: Term| {
            if is_individual(t) {
                individual = true;
            } else {
                other = true;
            }
        };
        for p in &clause.body {
            match *p {
                Pred::Concept { t, .. } => see(t),
                Pred::Role { s, t, .. } => {
                    see(s);
                    see(t)
                }
            }
        }
        for l in &clause.head {
            match *l {
                Lit::P(Pred::Concept { t, .. }) => see(t),
                Lit::P(Pred::Role { s, t, .. }) | Lit::Eq { s, t } | Lit::Ineq { s, t } => {
                    see(s);
                    see(t)
                }
            }
        }
        individual && other
    })
}

fn has_internal_definer_disjunction(sig: &Sig, clauses: &[OntologyClause]) -> bool {
    clauses.iter().any(|clause| {
        let mut concepts = 0usize;
        let mut internal = false;
        for literal in &clause.head {
            if let Lit::P(Pred::Concept { iri, .. }) = literal {
                concepts += 1;
                internal |= sig.is_internal(*iri);
            }
        }
        concepts >= 2 && internal
    })
}

/// Omit an exact set of private definitional concepts from canonical query roots
/// while leaving their predicates in the ontology. Excluded concepts can still
/// be derived as supersumers of retained roots. This changes only which subject
/// rows are requested, not the fixpoint for any retained query.
fn exclude_query_names(
    sig: &Sig,
    queries: &mut Vec<Iri>,
    excluded: &std::collections::HashSet<String>,
) {
    if excluded.is_empty() {
        return;
    }
    queries.retain(|&iri| {
        let name = &sig.concept_names[iri as usize];
        !excluded.contains(name) || crate::calc::is_abox_probe_concept(name)
    });
}

/// A proof boundary encountered while attempting retained CB insertion.  The
/// ordinary fresh `Reasoner` remains an exact fallback for every case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RetainedCbBoundary {
    UnsupportedClauses { dropped: usize },
    OrderingRouterChanged,
    Engine(RetainedInsertBoundary),
    IncompleteFixpoint,
}

/// A completed sequential CB engine whose context graph survives monotone
/// ontology insertions.  Updates are evaluated on a deep fork and committed
/// only after the resumed engine reaches a complete fixpoint, so a rejected or
/// resource-bounded revision leaves the live classification unchanged.
pub(crate) struct RetainedCbReasoner {
    builder: Builder,
    engine: Engine,
    internal_definer_disjunction: bool,
    /// `has_ground_interface` of the retained clause set: R2 of the context
    /// regime is fixed per engine, because clause maxima are cached.
    ground_interface: bool,
    /// The engine runs on the merge-role form of the input (`selfq`).
    selfq: bool,
    /// The input has a loop atom `R(x,x)`.
    base_loop: bool,
    /// The engine runs on the input without its Skolem inequation clauses
    /// (`ineqdrop`).
    ineqdrop: bool,
    /// The engine runs on the input with complementary `Q_` definers eliminated
    /// (`cb_emelim`).
    cb_emelim: bool,
}

impl RetainedCbReasoner {
    pub(crate) fn available_for_current_route() -> bool {
        std::env::var_os("KM_SPLIT").is_none()
            && std::env::var_os("KM_ROOT_ORDERED").is_none()
            && std::env::var_os("KM_QUERIES").is_none()
    }

    pub(crate) fn new(input: &[JClause]) -> RetainedCbReasoner {
        let merged = crate::selfq::prepare(input);
        let selfq = merged.is_some();
        let base_loop = crate::selfq::has_loop(input);
        let input = merged.as_deref().unwrap_or(input);
        // Skolem inequations on the ground route: `dropNe` (`ineqdrop`).
        let dropped = if selfq { None } else { crate::ineqdrop::prepare(input) };
        let ineqdrop = dropped.is_some();
        let input = dropped.as_deref().unwrap_or(input);
        let emelim_buf = crate::cb_emelim::prepare(input);
        let cb_emelim = emelim_buf.is_some();
        let input = emelim_buf.as_deref().unwrap_or(input);
        let mut builder = Builder::new();
        let clauses = builder.clauses(input);
        let internal_definer_disjunction = has_internal_definer_disjunction(&builder.sig, &clauses);
        let ground_interface = has_ground_interface(&clauses);
        set_seq_order_auto(internal_definer_disjunction);
        set_ground_interfaces(ground_interface);
        let mut engine = Engine::new(builder.sig.clone(), clauses, builder.dropped);
        let queries = engine.named_queries();
        engine.run_for(&queries);
        RetainedCbReasoner {
            builder,
            engine,
            internal_definer_disjunction,
            ground_interface,
            selfq,
            base_loop,
            ineqdrop,
            cb_emelim,
        }
    }

    pub(crate) fn dropped_unsupported(&self) -> usize {
        self.builder.dropped
    }

    pub(crate) fn incomplete(&self) -> bool {
        self.engine.incomplete()
    }

    pub(crate) fn subsumptions(&self) -> Vec<(String, Vec<String>)> {
        self.engine.subsumptions()
    }

    pub(crate) fn inconsistent(&self) -> bool {
        self.engine.inconsistent()
    }

    pub(crate) fn add_clauses(
        &mut self,
        additions: &[JClause],
    ) -> Result<RetainedInsertStats, RetainedCbBoundary> {
        // The merge-role form is built for the whole clause set; an addition
        // that could change whether it applies goes to a fresh engine.
        if self.selfq || self.base_loop || crate::selfq::has_loop(additions) {
            return Err(RetainedCbBoundary::OrderingRouterChanged);
        }
        // Likewise for the inequation pass on the ground route and cb_emelim.
        // Whenever `cb_emelim` triggered at construction (or an addition
        // introduces a new candidate pair), `add_clauses` returns
        // `RetainedCbBoundary::OrderingRouterChanged`; incremental sessions
        // (`engine/src/incremental.rs`) catch this boundary and fall back to a
        // sound full rebuild rather than reusing the pre-elimination state.
        if self.ineqdrop
            || (std::env::var_os("KM_NOMINALS").is_some() && crate::ineqdrop::has_equation(additions))
            || self.cb_emelim
            || crate::cb_emelim::has_candidate(additions)
        {
            return Err(RetainedCbBoundary::OrderingRouterChanged);
        }
        let mut builder = self.builder.clone();
        let dropped_before = builder.dropped;
        let clauses = builder.clauses(additions);
        if builder.dropped != dropped_before {
            return Err(RetainedCbBoundary::UnsupportedClauses {
                dropped: builder.dropped - dropped_before,
            });
        }

        let next_internal = self.internal_definer_disjunction
            || has_internal_definer_disjunction(&builder.sig, &clauses);
        let ordering_forced = std::env::var_os("KM_SEQ_ORDER").is_some()
            || std::env::var_os("KM_NO_SEQ_ORDER").is_some();
        if !ordering_forced && next_internal != self.internal_definer_disjunction {
            return Err(RetainedCbBoundary::OrderingRouterChanged);
        }
        let next_interface = self.ground_interface || has_ground_interface(&clauses);
        if next_interface != self.ground_interface {
            return Err(RetainedCbBoundary::OrderingRouterChanged);
        }
        if let Some(boundary) = self.engine.retained_insert_boundary(&clauses) {
            return Err(RetainedCbBoundary::Engine(boundary));
        }

        set_seq_order_auto(next_internal);
        let mut candidate = self.engine.clone();
        let mut stats = candidate.insert_ontology_clauses_retained(builder.sig.clone(), clauses);
        let queries = candidate.named_queries();
        candidate.run_for(&queries);
        if candidate.incomplete() {
            set_seq_order_auto(self.internal_definer_disjunction);
            return Err(RetainedCbBoundary::IncompleteFixpoint);
        }
        let final_counts = candidate.retained_state_counts();
        stats.contexts_after = final_counts.contexts_after;
        stats.context_clauses_after = final_counts.context_clauses_after;
        stats.edges_after = final_counts.edges_after;
        self.builder = builder;
        self.engine = candidate;
        self.internal_definer_disjunction = next_internal;
        Ok(stats)
    }
}

impl Reasoner {
    /// Construct a CB reasoner over `input`.
    ///
    /// Note for direct Rust library callers passing hand-built `JClause`s:
    /// `cb_emelim::prepare` treats concept names matching `Q_<digits>` as
    /// internal frontend definers (valid OWL 2 DL IRIs always contain `:` and
    /// never match). Set `KM_NO_CB_EMELIM=1` if raw `Q_<digits>` concept names
    /// are intended to remain queryable.
    pub fn new(input: &[JClause]) -> Reasoner {
        // Counted roles with loops: run on the merge-role form `elimQ`
        // (`selfq`, lean/ContextCalculus/CBAlg/FrontSelfQ.lean); every other
        // input is used as it is.
        let merged = crate::selfq::prepare(input);
        let input = merged.as_deref().unwrap_or(input);
        // On the ground route, Skolem inequations without head equations are
        // left out (`ineqdrop`, lean/ContextCalculus/CBAlg/AtLeastGround.lean).
        let dropped = if merged.is_some() { None } else { crate::ineqdrop::prepare(input) };
        let input = dropped.as_deref().unwrap_or(input);
        // Model-equivalent complementary `Q_` definer elimination (`cb_emelim`):
        // skipped in Lean-certified, trace, and export modes.
        let emelim_buf = crate::cb_emelim::prepare(input);
        let input = emelim_buf.as_deref().unwrap_or(input);
        // Certified mode: loops without equality run on `elimN` (`selfq`).
        let original = input;
        let looped = if merged.is_some() || dropped.is_some() {
            None
        } else {
            crate::selfq::certified_elim_s(input)
        };
        let input = looped.as_ref().map(|(e, _)| e.as_slice()).unwrap_or(input);
        let mut b = Builder::new();
        let clauses = b.clauses(input);
        let mut loop_source = Vec::new();
        let mut loop_concepts = Vec::new();
        if let Some((_, map)) = &looped {
            // the input interned with the run's symbols; a role that only
            // occurs in loops is added to the role table (no clause uses it)
            let mut b2 = b.clone();
            let src = b2.clauses(original);
            if b2.sig.concept_names == b.sig.concept_names
                && b2.dropped == b.dropped
                && b2.fn_id.len() == b.fn_id.len()
            {
                for r in b2.sig.role_names[b.sig.role_names.len()..].iter() {
                    b.sig.role(r);
                }
                for (r, c) in map {
                    if let (Some(&ri), Some(&ci)) = (b.sig.role_id.get(r), b.sig.concept_id.get(c)) {
                        loop_concepts.push((ri, ci));
                    }
                }
                loop_source = src;
            }
        }
        Reasoner {
            loop_source,
            loop_concepts,
            sig0: b.sig,
            clauses0: clauses,
            dropped: b.dropped,
            subs: BTreeMap::new(),
            inconsistent: false,
            incomplete: false,
            num_ctx: 0,
            certificate_engine: None,
            export_shards: Vec::new(),
            export_mutual_unit_groups: Vec::new(),
            anytime_input: None,
        }
    }

    /// Let this classification write anytime snapshots
    /// (`orchestrate::anytime::CbSnapshotter`) when the anytime supervisor
    /// asked for them. `input` is the input the engine was built from: its
    /// fingerprint is registered, and the supervisor uses the snapshots only
    /// if that input is part of the ontology's own clause set. Snapshots only
    /// read the engine's root contexts; what is derived is unchanged.
    pub fn enable_anytime_snapshots(&mut self, input: &crate::json_io::JInput) {
        self.anytime_input = crate::orchestrate::anytime::register_input(input, false);
    }

    fn requested_threads() -> usize {
        std::env::var("KM_THREADS")
            .ok()
            .and_then(|value| value.trim().parse::<usize>().ok())
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
            })
            .max(1)
    }

    /// Independent saturation tasks needed for the available CPU budget.
    /// Rayon bounds active threads already, but scheduling sixteen separate
    /// engines on one worker repeats the same nominal ground saturation.
    fn want_threads() -> usize {
        let available = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        let budget = std::env::var("RAYON_NUM_THREADS")
            .ok()
            .and_then(|value| value.trim().parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or(available);
        Self::requested_threads().min(available).min(budget)
    }

    /// Finalize the ontology once per classification.  Every engine built from
    /// the result shares one clause arena, signature and nominal-certificate
    /// map, so the query-parallel paths below no longer hold one private copy of
    /// the (up to million-clause) ontology per worker thread.
    fn prepare(&self) -> PreparedOntology {
        Engine::prepare(self.sig0.clone(), self.clauses0.clone(), self.dropped)
    }

    pub(crate) fn absorb(
        &mut self,
        subs: Vec<(String, Vec<String>)>,
        inc: bool,
        incomplete: bool,
        nctx: usize,
    ) {
        if inc {
            self.inconsistent = true;
        }
        self.incomplete |= incomplete;
        self.num_ctx += nctx;
        for (a, supers) in subs {
            let set = self.subs.entry(a).or_default();
            set.extend(supers);
        }
    }

    /// Collapse named query concepts that the input clause set explicitly proves
    /// equivalent through a strongly connected component of unit implications:
    ///
    /// `A(x) -> B(x)` and `B(x) -> A(x)`.
    ///
    /// Classifying one representative is exact for every member because the
    /// every path is a valid subclass chain, and paths in both directions make
    /// the interpretations equal in every model. This is only query scheduling:
    /// the representative runs through the unchanged calculus, and
    /// `expand_mutual_unit_aliases` restores one output row per requested
    /// concept.
    fn collapse_mutual_unit_queries(&self, queries: &[Iri]) -> (Vec<Iri>, Vec<(Iri, Vec<Iri>)>) {
        if queries.len() < 2 || std::env::var_os("KM_NO_QUERY_EQUIV").is_some() {
            return (queries.to_vec(), Vec::new());
        }

        let query_set: HashSet<Iri> = queries.iter().copied().collect();
        let mut forward = vec![Vec::<Iri>::new(); self.sig0.concept_names.len()];
        let mut reverse = vec![Vec::<Iri>::new(); self.sig0.concept_names.len()];
        let mut edge_count = 0usize;
        for clause in &self.clauses0 {
            if clause.body.len() != 1 || clause.head.len() != 1 {
                continue;
            }
            let Pred::Concept { iri: from, t: bt } = clause.body[0] else {
                continue;
            };
            let Lit::P(Pred::Concept { iri: to, t: ht }) = clause.head[0] else {
                continue;
            };
            if bt == X
                && ht == X
                && from != to
                && query_set.contains(&from)
                && query_set.contains(&to)
            {
                forward[from as usize].push(to);
                reverse[to as usize].push(from);
                edge_count += 1;
            }
        }
        if edge_count == 0 {
            return (queries.to_vec(), Vec::new());
        }

        // Iterative Kosaraju avoids recursion depth proportional to a large
        // taxonomy chain. The first pass records postorder on the forward
        // graph; the reverse pass assigns each SCC its least stable signature
        // id as representative.
        let mut seen = vec![false; forward.len()];
        let mut finish = Vec::with_capacity(queries.len());
        for &start in queries {
            if seen[start as usize] {
                continue;
            }
            seen[start as usize] = true;
            let mut stack = vec![(start, 0usize)];
            while let Some((node, next)) = stack.last_mut() {
                if *next < forward[*node as usize].len() {
                    let target = forward[*node as usize][*next];
                    *next += 1;
                    if !seen[target as usize] {
                        seen[target as usize] = true;
                        stack.push((target, 0));
                    }
                } else {
                    finish.push(*node);
                    stack.pop();
                }
            }
        }

        let mut representative = vec![Iri::MAX; forward.len()];
        for &start in finish.iter().rev() {
            if representative[start as usize] != Iri::MAX {
                continue;
            }
            let mut component = Vec::new();
            let mut stack = vec![start];
            representative[start as usize] = start;
            while let Some(node) = stack.pop() {
                component.push(node);
                for &target in &reverse[node as usize] {
                    if representative[target as usize] == Iri::MAX {
                        representative[target as usize] = start;
                        stack.push(target);
                    }
                }
            }
            let root = component.iter().copied().min().unwrap_or(start);
            for member in component {
                representative[member as usize] = root;
            }
        }

        let mut members: BTreeMap<Iri, Vec<Iri>> = BTreeMap::new();
        for &query in queries {
            let root = representative[query as usize];
            members.entry(root).or_default().push(query);
        }
        let groups: Vec<(Iri, Vec<Iri>)> = members
            .into_iter()
            .filter(|(_, group)| group.len() > 1)
            .collect();
        if groups.is_empty() {
            return (queries.to_vec(), Vec::new());
        }
        let aliases: HashSet<Iri> = groups
            .iter()
            .flat_map(|(representative, group)| {
                group
                    .iter()
                    .copied()
                    .filter(move |member| member != representative)
            })
            .collect();
        let representatives = queries
            .iter()
            .copied()
            .filter(|query| !aliases.contains(query))
            .collect();
        (representatives, groups)
    }

    /// Restore output rows omitted by `collapse_mutual_unit_queries`.
    fn expand_mutual_unit_aliases(&mut self, groups: &[(Iri, Vec<Iri>)]) {
        for &(representative, ref members) in groups {
            let representative_name = self.sig0.concept_names[representative as usize].clone();
            let Some(representative_supers) = self.subs.get(&representative_name).cloned() else {
                continue;
            };
            for &member in members {
                if member == representative {
                    continue;
                }
                let member_name = self.sig0.concept_names[member as usize].clone();
                let mut supers = representative_supers.clone();
                // Engine output omits reflexive subsumption. Translating the
                // representative row to an alias therefore removes the alias
                // and adds the representative.
                supers.remove(&member_name);
                supers.insert(representative_name.clone());
                self.subs.insert(member_name, supers);
            }
        }
    }

    /// Direction B increment 2 splitting recursion. A fresh engine per node gives
    /// branch isolation; `classify_split_run` runs the ordered (tame) closure
    /// under the current per-core `decisions` (assumed disjunct facts, reproduced
    /// because cores are deterministic); a fact-disjunction in any chain-unique
    /// context with no already-assumed disjunct is the next split point. A
    /// subsumer is forced iff it is a query unit in EVERY open branch (the
    /// intersection); a query is unsatisfiable iff every branch closes. Sound by
    /// construction (proof by cases over an exhaustive disjunction, restricted to
    /// chain-unique contexts so a shared split is a single-element case analysis);
    /// it falls back to the complete default engine on any disjunction it cannot
    /// soundly split (`Foreign`).
    fn split_recurse(
        &self,
        prepared: &PreparedOntology,
        query: Iri,
        decisions: &HashMap<Vec<Pred>, Vec<Iri>>,
        budget: &mut usize,
    ) -> SplitBranch {
        if *budget == 0 {
            return SplitBranch::Foreign;
        }
        *budget -= 1;
        if std::env::var_os("KM_PROF").is_some() && *budget % 100 == 0 {
            eprintln!(
                "KM_PROF split node budget_left={} depth={}",
                *budget,
                decisions.len()
            );
        }
        let mut e = Engine::from_prepared(prepared);
        // Branch closures run under the tame ordered regime.
        set_branch_ordered(true);
        e.set_branch_decisions(decisions.clone());
        let cf = e.classify_split_run(query);
        if cf.unsat {
            return SplitBranch::Closed;
        }
        if cf.foreign {
            return SplitBranch::Foreign;
        }
        // Pick an undecided split point: a (core, disjuncts) for which we have
        // not already assumed one of the disjuncts in that core.
        let pick = cf
            .split_points
            .iter()
            .find(|(core, ds)| match decisions.get(core) {
                None => true,
                Some(assumed) => !ds.iter().any(|d| assumed.contains(d)),
            })
            .cloned();
        match pick {
            // Leaf: no open split point → every fact-disjunction is decided, so
            // the ordered closure surfaces every forced query unit.
            None => SplitBranch::Open(cf.units.into_iter().collect()),
            Some((core, ds)) => {
                let mut acc: Option<BTreeSet<Iri>> = None;
                for &d in &ds {
                    let mut dd = decisions.clone();
                    dd.entry(core.clone()).or_default().push(d);
                    match self.split_recurse(prepared, query, &dd, budget) {
                        SplitBranch::Foreign => return SplitBranch::Foreign,
                        SplitBranch::Closed => {}
                        SplitBranch::Open(s) => {
                            acc = Some(match acc {
                                None => s,
                                Some(a) => a.intersection(&s).copied().collect(),
                            });
                        }
                    }
                }
                match acc {
                    None => SplitBranch::Closed, // every disjunct closed
                    Some(s) => SplitBranch::Open(s),
                }
            }
        }
    }

    /// Direction B (`KM_SPLIT`) classification driver: split-classify each query,
    /// falling back to the default engine for queries whose closure carries a
    /// disjunction the propositional-on-x driver cannot split.
    fn saturate_split(&mut self, prepared: &PreparedOntology, queries: &[Iri]) {
        // Global inconsistency (⊤ ⊑ ⊥), detected once via an empty-query run
        // under the complete (unordered) regime.
        set_branch_ordered(false);
        // The branch engines below (one per search node) share the caller's
        // finalized ontology instead of re-indexing and re-cloning the clause
        // set per node.
        let (inc, inc_incomplete) = {
            let mut e = Engine::from_prepared(prepared);
            e.run_for(&[]);
            (e.inconsistent(), e.incomplete())
        };
        let node_budget: usize = std::env::var("KM_SPLIT_BUDGET")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(200_000);
        let mut subs: Vec<(String, Vec<String>)> = Vec::new();
        let mut fallback: Vec<Iri> = Vec::new();
        for &q in queries {
            let mut budget = node_budget;
            let init: HashMap<Vec<Pred>, Vec<Iri>> = HashMap::new();
            match self.split_recurse(prepared, q, &init, &mut budget) {
                SplitBranch::Foreign => fallback.push(q),
                SplitBranch::Closed => {
                    let a = self.sig0.concept_names[q as usize].clone();
                    subs.push((a, vec!["owl:Nothing".to_string()]));
                }
                SplitBranch::Open(set) => {
                    let a = self.sig0.concept_names[q as usize].clone();
                    let supers: Vec<String> = set
                        .into_iter()
                        .filter(|&i| i != q)
                        .map(|i| self.sig0.concept_names[i as usize].clone())
                        .collect();
                    subs.push((a, supers));
                }
            }
        }
        if std::env::var_os("KM_PROF").is_some() {
            eprintln!(
                "KM_PROF split: queries={} split_classified={} fallback={}",
                queries.len(),
                queries.len() - fallback.len(),
                fallback.len()
            );
        }
        self.absorb(subs, inc, inc_incomplete, 0);
        if !fallback.is_empty() {
            // Fallback queries run under the complete (unordered) regime.
            set_branch_ordered(false);
            let mut e = Engine::from_prepared(prepared);
            e.run_for(&fallback);
            let (s, i, incomplete, n) = (
                e.subsumptions(),
                e.inconsistent(),
                e.incomplete(),
                e.num_contexts(),
            );
            self.absorb(s, i, incomplete, n);
        }
    }

    /// Direction A (`KM_ROOT_ORDERED`, docs/ROOT-ORDERED-RESOLUTION.md):
    /// classify under the ordered same-term concept regime (root contexts for
    /// mode 1, every context for mode 2), then restore the subsumption readout
    /// completeness that the bare total order loses with the complement-guard
    /// refutation residue readout. Single-threaded (the ordering mode is
    /// thread-local), gated, default OFF.
    ///
    /// Input augmentation: for every named concept `B`, a fresh internal
    /// concept `__notb__B` and the guard clause `B ⊓ NotB ⊑ ⊥`. The guards are
    /// jointly conservative — every model of the input extends to a model of
    /// the guarded input by interpreting each `NotB` as the complement of `B` —
    /// and inert outside refutation cores (`NotB` occurs in no head, so it is
    /// never derivable). Source names beginning with `__` are escaped to
    /// `km_src_` by the frontend registry, so `__notb__` cannot collide with a
    /// source class.
    fn saturate_root_ordered(&mut self, queries: &[Iri]) {
        let mut sig = self.sig0.clone();
        let mut clauses = self.clauses0.clone();
        let mut not_of: HashMap<Iri, Iri> = HashMap::new();
        let named: Vec<Iri> = (0..sig.concept_names.len() as Iri)
            .filter(|&i| !sig.is_internal(i) && !sig.is_nothing_concept(i))
            .collect();
        for b in named {
            let name = format!("__notb__{}", sig.concept_names[b as usize]);
            let nb = sig.concept(&name);
            clauses.push(OntologyClause::new(
                vec![
                    Pred::Concept { iri: b, t: X },
                    Pred::Concept { iri: nb, t: X },
                ],
                vec![],
            ));
            not_of.insert(b, nb);
        }
        let mut e = Engine::new(sig, clauses, self.dropped);
        e.run_for(queries);
        let repaired = e.ordered_residue_repair(&not_of);
        if std::env::var_os("KM_PROF").is_some() {
            eprintln!(
                "KM_PROF root-ordered: queries={} repaired_pairs={}",
                queries.len(),
                repaired.len()
            );
            for (q, b) in &repaired {
                eprintln!(
                    "KM_PROF root-ordered repair: {} ⊑ {}",
                    short(&self.sig0.concept_names[*q as usize]),
                    short(&self.sig0.concept_names[*b as usize])
                );
            }
        }
        let (subs, inc, incomplete, n) = (
            e.subsumptions(),
            e.inconsistent(),
            e.incomplete(),
            e.num_contexts(),
        );
        self.absorb(subs, inc, incomplete, n);
        for (q, b) in repaired {
            let a = self.sig0.concept_names[q as usize].clone();
            let bn = self.sig0.concept_names[b as usize].clone();
            self.subs.entry(a).or_default().insert(bn);
        }
    }

    /// `DISJ_INT >= 1`: does any clause head hold a disjunction (>= 2 concept
    /// literals) in which at least one concept is an internal (normaliser-
    /// introduced) definer? This is the routing feature for `KM_SEQ_ORDER`:
    /// only such ontologies benefit from the Sequoia definer ordering (see
    /// `calc::set_seq_order_auto`).
    pub fn has_internal_definer_disjunction(&self) -> bool {
        has_internal_definer_disjunction(&self.sig0, &self.clauses0)
    }

    pub fn saturate(&mut self) {
        self.saturate_inner(false);
    }

    /// Classify a one-shot input and release the converted source clauses once
    /// the immutable prepared ontology and query-equivalence groups have been
    /// built.  The CLI never saturates the same `Reasoner` twice, so retaining
    /// `clauses0` there only duplicates the (up to million-clause) ontology at
    /// the context-saturation peak.  Reusable library callers keep the normal
    /// `saturate` contract above.
    pub fn saturate_releasing_input(&mut self) {
        self.saturate_inner(true);
    }

    fn saturate_inner(&mut self, release_input: bool) {
        // Auto-route the Sequoia definer ordering before any saturation (the
        // parallel workers below all read the resulting global). Env overrides
        // win inside `set_seq_order_auto`.
        set_seq_order_auto(self.has_internal_definer_disjunction());
        set_ground_interfaces(has_ground_interface(&self.clauses0));
        // Finalize the ontology once. Every engine below (the sequential run,
        // each static chunk, each work-stealing worker) is built from this one
        // immutable copy, so the clause arena, signature and nominal
        // certificates exist once per classification rather than once per
        // worker thread. The query list also comes from it, which drops the
        // throw-away engine that used to be built just to enumerate queries.
        let prepared = self.prepare();
        let certified = std::env::var_os("KM_CB_LEAN_REQUIRED").is_some();
        let mut queries = if certified {
            prepared.certification_queries()
        } else {
            prepared.named_queries()
        };
        // Certified CBAlg mode: one root per nominal proxy `__nom__o` as well.
        // The checker reads from it that `{o}` is satisfiable (FrontNom,
        // docs/CB-RUST-REFINEMENT.md); the proxies' rows are internal and
        // never published.
        if std::env::var_os("KM_CB_CBALG_CHECKER").is_some() {
            for (iri, name) in self.sig0.concept_names.iter().enumerate() {
                let iri = iri as Iri;
                if name.starts_with("__nom__") && !queries.contains(&iri) {
                    queries.push(iri);
                }
            }
        }
        // KM_QUERIES: classify only the named subjects listed (comma-
        // separated internal names) — the certified-EL hybrid's residue path:
        // elc answers every subject its certificate determined, and the
        // context engine resolves just the leftovers (one root context each,
        // sound and complete per query independently of the subset).
        if let Ok(qs) = std::env::var("KM_QUERIES") {
            let want: std::collections::HashSet<&str> = qs.split(',').collect();
            queries.retain(|&iri| {
                let name = self.sig0.concept_names[iri as usize].as_str();
                want.contains(name) || crate::calc::is_abox_probe_concept(name)
            });
        }
        // File-backed form for large certificate residues.  A contemporary
        // biomedical ontology can leave tens of thousands of exact-CB query
        // subjects, which exceeds the operating system's environment/argument
        // limit when encoded as one comma-separated `KM_QUERIES` value.
        if let Some(path) = std::env::var_os("KM_QUERIES_FILE") {
            let text = std::fs::read_to_string(&path).unwrap_or_else(|err| {
                panic!(
                    "KM_QUERIES_FILE {} cannot be read: {err}",
                    path.to_string_lossy()
                )
            });
            let want: std::collections::HashSet<&str> = text.lines().collect();
            queries.retain(|&iri| {
                let name = self.sig0.concept_names[iri as usize].as_str();
                want.contains(name) || crate::calc::is_abox_probe_concept(name)
            });
        }
        if let Some(path) = std::env::var_os("KM_QUERY_EXCLUDE_FILE") {
            let text = std::fs::read_to_string(&path).unwrap_or_else(|err| {
                panic!(
                    "KM_QUERY_EXCLUDE_FILE {} cannot be read: {err}",
                    path.to_string_lossy()
                )
            });
            let excluded: std::collections::HashSet<String> = text
                .lines()
                .filter(|line| !line.is_empty())
                .map(str::to_owned)
                .collect();
            exclude_query_names(&self.sig0, &mut queries, &excluded);
        }
        // Direction B (docs/DISJUNCTION-SPLITTING.md): split-classify when
        // KM_SPLIT is set. Gated, default OFF.
        if std::env::var_os("KM_SPLIT").is_some() {
            self.saturate_split(&prepared, &queries);
            return;
        }
        // Direction A (docs/ROOT-ORDERED-RESOLUTION.md): ordered resolution in
        // root contexts (`KM_ROOT_ORDERED=1`) or every context
        // (`KM_ROOT_ORDERED=all`) with the refutation residue readout. Gated,
        // default OFF; tests select it via `set_root_ordered` on their thread.
        let rom = match std::env::var("KM_ROOT_ORDERED").ok().as_deref() {
            Some("all") | Some("2") => 2u8,
            Some(s) if !s.is_empty() && s != "0" => 1u8,
            _ => root_ordered_mode(),
        };
        if rom != 0 {
            set_root_ordered(rom);
            self.saturate_root_ordered(&queries);
            set_root_ordered(0);
            return;
        }
        // Alias restoration has no root context for the restored aliases.
        // Certified runs retain every query root until that post-processing
        // argument is represented in Lean.
        // Every requested query, kept for `complete_inconsistent_rows`.
        let requested_queries = queries.clone();
        // The CBAlg checker (`KM_CB_CBALG_CHECKER`) reads only rows that have
        // a root context: an alias row restored from its representative would
        // be published unchecked, and a nominal proxy merged into an
        // equivalent name would have no root for `FrontNom`'s check.
        let cbalg = std::env::var_os("KM_CB_CBALG_CHECKER").is_some();
        let (queries, mutual_unit_groups) = if certified || cbalg {
            (queries, Vec::new())
        } else {
            self.collapse_mutual_unit_queries(&queries)
        };
        if release_input {
            self.clauses0.clear();
            self.clauses0.shrink_to_fit();
        }
        if std::env::var_os("KM_PROF").is_some() && !mutual_unit_groups.is_empty() {
            let aliases: usize = mutual_unit_groups
                .iter()
                .map(|(_, members)| members.len() - 1)
                .sum();
            eprintln!(
                "KM_PROF query-equivalence representatives={} aliases={} groups={}",
                queries.len(),
                aliases,
                mutual_unit_groups.len()
            );
        }
        let retain_export_model = std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some();
        if retain_export_model {
            self.export_mutual_unit_groups = mutual_unit_groups
                .iter()
                .map(|&(rep, ref members)| {
                    (
                        self.sig0.concept_names[rep as usize].clone(),
                        members
                            .iter()
                            .map(|&m| self.sig0.concept_names[m as usize].clone())
                            .collect(),
                    )
                })
                .collect();
        }
        let retain_certificate_engine = std::env::var_os("KM_CB_LIVE_STATE").is_some()
            || std::env::var_os("KM_CB_LEAN_REQUIRED").is_some();
        let nominal_static = std::env::var_os("KM_NOMINALS").is_some()
            && std::env::var_os("KM_NOMINAL_DYNAMIC").is_none();
        // Query-task size controls context lifetime independently of the Rayon
        // CPU pool. Certificate emission must retain one engine containing the
        // whole classification and therefore overrides this scheduling hint.
        let query_task_size = (!retain_certificate_engine).then(|| {
            std::env::var("KM_QUERY_TASK_SIZE").ok()
                .and_then(|value| value.parse::<usize>().ok())
                .filter(|&value| value > 0)
        }).flatten();
        let threads = if retain_certificate_engine {
            1
        } else {
            // Preserve the established schedule outside small static nominal
            // inputs. Large query partitions bound conditional labels, while
            // non-nominal engines also rely on the parallel-path context
            // lifecycle even when Rayon executes its tasks on one CPU.
            let tasks = if !nominal_static || queries.len() > 4_096 {
                Self::requested_threads()
            } else {
                Self::want_threads()
            };
            tasks.min(queries.len().max(1))
        };
        // Sequential path: one engine over all queries (preserves cross-query
        // context sharing -- fastest when single-threaded).
        if (threads <= 1 && query_task_size.is_none()) || queries.len() <= 1 {
            let mut e = Engine::from_prepared(&prepared);
            // A retained certificate engine must stay saturated; a one-shot
            // run may stop at a global refutation (the answer is fixed).
            e.set_stop_on_global_refutation(!retain_certificate_engine);
            // Anytime mode: the engine writes snapshots of its derived
            // subsumptions while it runs (`anytime::engine_progress`).
            let _snap = crate::orchestrate::anytime::EngineSnapGuard::install(self.anytime_input.clone());
            e.run_for(&queries);
            if retain_export_model {
                self.export_shards.push(e.extract_cb_export_shard(0));
            }
            let (subs, inc, incomplete, n) = (
                e.subsumptions(),
                e.inconsistent(),
                e.incomplete(),
                e.num_contexts(),
            );
            self.absorb(subs, inc, incomplete, n);
            self.expand_mutual_unit_aliases(&mutual_unit_groups);
            if !retain_certificate_engine {
                self.complete_inconsistent_rows(&requested_queries);
            }
            if retain_certificate_engine {
                self.certificate_engine = Some(Box::new(e));
            }
            return;
        }
        // Exact nominal roots all communicate through one ground context.  A
        // long-lived work-stealing engine accumulates the conditional labels
        // of several non-contiguous query grabs; those clauses remain logically
        // separate, but multiply later ground r-Pred joins.  Konclude likewise
        // separates nominal-influenced saturation tasks from the completed base
        // nominal label.  Until KM can physically share that completed label,
        // use one fixed contiguous query slice per engine for nominal runs.  It
        // computes the same per-query fixpoints while bounding how many
        // influenced labels coexist in one ground context.
        //
        // KM_STATIC_SCHED selects this schedule for any mechanism.  The nominal
        // route selects it automatically; KM_NOMINAL_DYNAMIC restores the
        // general work-stealing scheduler for direct A/B measurements.
        if query_task_size.is_some() || std::env::var_os("KM_STATIC_SCHED").is_some() || nominal_static {
            let chunk_len = query_task_size.unwrap_or_else(|| queries.len().div_ceil(threads));
            let chunks: Vec<&[Iri]> = queries.chunks(chunk_len).collect();
            let anytime = self.anytime_input.clone();
        let anytime = &anytime;
            // Diagnostic scheduling gate: finish the inter-context message
            // fixpoint periodically instead of accumulating one queue over an
            // entire static worker slice. Reusing the same Engine preserves all
            // contexts and clauses; run_for merely reaches the same monotone,
            // confluent fixpoint earlier between root batches. Default is the
            // established one-shot schedule until real-ontology A/B evidence
            // establishes a useful batch size.
            let query_batch = std::env::var("KM_QUERY_BATCH")
                .ok()
                .and_then(|value| value.parse::<usize>().ok())
                .filter(|&value| value > 0);
            let partials: Vec<(
                Vec<(String, Vec<String>)>,
                bool,
                bool,
                usize,
                Option<Result<crate::engine::CbExportShard, String>>,
            )> = chunks
                .par_iter()
                .enumerate()
                .map(|(shard_idx, chunk)| {
                    let mut e = Engine::from_prepared(&prepared);
                    e.set_stop_on_global_refutation(true);
                    let _snap = crate::orchestrate::anytime::EngineSnapGuard::install(anytime.clone());
                    if let Some(batch) = query_batch {
                        for query_batch in chunk.chunks(batch) {
                            e.run_for(query_batch);
                        }
                    } else {
                        e.run_for(chunk);
                    }
                    let export_shard = retain_export_model.then(|| e.extract_cb_export_shard(shard_idx));
                    (
                        e.subsumptions(),
                        e.inconsistent(),
                        e.incomplete(),
                        e.num_contexts(),
                        export_shard,
                    )
                })
                .collect();
            for (subs, inc, incomplete, n, export_shard) in partials {
                self.absorb(subs, inc, incomplete, n);
                if let Some(shard) = export_shard {
                    self.export_shards.push(shard);
                }
            }
            self.expand_mutual_unit_aliases(&mutual_unit_groups);
            self.complete_inconsistent_rows(&requested_queries);
            return;
        }
        // Dynamic work-stealing path (default): `threads` long-lived engines
        // drain a shared atomic cursor over the query list in guided-size grabs
        // (large early — low atomic contention and intra-engine cross-query
        // context sharing — shrinking to 1 near the tail for load balance). A
        // worker that finishes its grab immediately steals the next, so a single
        // heavy query or a *cluster* of heavy queries that the static scheduler
        // bins into one contiguous chunk (the measured ore_ont_12141 imbalance,
        // where the hard concepts were adjacent in the named ordering and one
        // chunk serialised the whole run) no longer idles the other workers.
        //
        // Each engine is independent (its own context graph), and a query's
        // subsumers do not depend on which other queries are co-classified
        // (run_for's contract), so the union of per-engine subsumptions is the
        // full, correct result for any partition. This is a pure scheduling
        // change: the derived set is partition-independent (confluent), so the
        // output matches the sequential path and no Lean re-certification is
        // needed.
        use std::sync::atomic::{AtomicUsize, Ordering};
        let n = queries.len();
        let cursor = AtomicUsize::new(0);
        // A larger guided grab amortizes the inter-context Pred fixpoint over
        // more query roots; a smaller one bounds each worker's transient
        // message wave. This is scheduling-only: every query is claimed once
        // and each long-lived engine still reaches a complete monotone
        // fixpoint after every grab. Keep the established 64 default while
        // allowing resource-profiled routes to spend memory for throughput.
        let guided_grab_max = std::env::var("KM_GUIDED_GRAB_MAX")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .filter(|&value| value > 0)
            .unwrap_or(64)
            .clamp(1, 1024);
        let prepared_ref: &PreparedOntology = &prepared;
        let queries_ref: &[Iri] = &queries;
        let partials: std::sync::Mutex<
            Vec<(
                Vec<(String, Vec<String>)>,
                bool,
                bool,
                usize,
                Option<Result<crate::engine::CbExportShard, String>>,
            )>,
        > = std::sync::Mutex::new(Vec::with_capacity(threads));
        let cursor_ref = &cursor;
        let partials_ref = &partials;
        let anytime = self.anytime_input.clone();
        let anytime = &anytime;
        rayon::scope(|s| {
            for shard_idx in 0..threads {
                s.spawn(move |_| {
                    let mut engine = Engine::from_prepared(prepared_ref);
                    engine.set_stop_on_global_refutation(true);
                    let _snap = crate::orchestrate::anytime::EngineSnapGuard::install(anytime.clone());
                    let mut did_any = false;
                    loop {
                        if did_any && engine.inconsistent() {
                            // Every later grab of this engine stops at once;
                            // the inconsistent answer is already fixed.
                            break;
                        }
                        let seen = cursor_ref.load(Ordering::Relaxed);
                        if seen >= n {
                            break;
                        }
                        // Guided self-scheduling: grab ~1/(2·threads) of what is
                        // left, clamped to the configured resource envelope.
                        let grab = ((n - seen) / (2 * threads)).clamp(1, guided_grab_max);
                        let start = cursor_ref.fetch_add(grab, Ordering::Relaxed);
                        if start >= n {
                            break;
                        }
                        let end = (start + grab).min(n);
                        engine.run_for(&queries_ref[start..end]);
                        did_any = true;
                    }
                    if did_any {
                        let export_shard =
                            retain_export_model.then(|| engine.extract_cb_export_shard(shard_idx));
                        let part = (
                            engine.subsumptions(),
                            engine.inconsistent(),
                            engine.incomplete(),
                            engine.num_contexts(),
                            export_shard,
                        );
                        partials_ref.lock().unwrap().push(part);
                    }
                });
            }
        });
        for (subs, inc, incomplete, n, export_shard) in partials.into_inner().unwrap() {
            self.absorb(subs, inc, incomplete, n);
            if let Some(shard) = export_shard {
                self.export_shards.push(shard);
            }
        }
        self.expand_mutual_unit_aliases(&mutual_unit_groups);
        self.complete_inconsistent_rows(&requested_queries);
    }

    pub(crate) fn export_cb_model(
        &self,
        input: &crate::json_io::JInput,
        deadline: Option<std::time::Instant>,
    ) -> Result<crate::engine::CbExportModel, String> {
        if self.incomplete {
            return Err("cb-horn saturation truncated by message cap".to_string());
        }
        if self.dropped > 0 {
            return Err(format!("cb-horn builder dropped {} clause(s)", self.dropped));
        }
        if self.inconsistent {
            return Ok(crate::engine::CbExportModel {
                contexts: Vec::new(),
                labels: Vec::new(),
                edges: Vec::new(),
                inconsistent: true,
                partial_reason: None,
            });
        }
        if self.export_shards.is_empty() {
            return Err("cb-horn answering run did not retain context shards".to_string());
        }
        let mut ok_shards = Vec::with_capacity(self.export_shards.len());
        for shard in &self.export_shards {
            match shard {
                Ok(s) => ok_shards.push(s.clone()),
                Err(e) => return Err(e.clone()),
            }
        }
        crate::engine::build_cb_export_model_from_shards(
            &ok_shards,
            &self.export_mutual_unit_groups,
            input,
            deadline,
        )
    }

    /// Give every requested query the row `owl:Nothing` when the run proved
    /// the ontology inconsistent.
    ///
    /// The one-shot paths above stop at a global refutation
    /// (`Engine::set_stop_on_global_refutation`, b88c6253), so the engines
    /// may never create, or never finish, the root contexts of later
    /// queries, and a work-stealing worker stops claiming queries. Their
    /// rows were then missing or lacked `owl:Nothing`, and the set of rows
    /// depended on the schedule (the incremental CB oracle reported
    /// `{A: [owl:Nothing]}` for an inconsistent ontology over A, B and C;
    /// docs/PER-CONTEXT-ORDERING.md section 13). An inconsistent ontology has
    /// no model, so every concept is unsatisfiable: each added
    /// `owl:Nothing` is entailed, every other row entry was derived, and
    /// the rows no longer depend on where the run stopped. A consumer that
    /// reads the rows without the flag (the incremental `IncrementalResult`,
    /// the HT backend's `result_from_inconsistent_queries` shape) sees every
    /// query below `owl:Nothing`. No rule, order or redundancy test changes,
    /// and the flag itself is unchanged.
    fn complete_inconsistent_rows(&mut self, queries: &[Iri]) {
        if !self.inconsistent || self.incomplete {
            return;
        }
        for &query in queries {
            let name = self.sig0.concept_names[query as usize].clone();
            self.subs
                .entry(name)
                .or_default()
                .insert("owl:Nothing".to_string());
        }
    }

    pub fn subsumptions(&self) -> BTreeMap<String, BTreeSet<String>> {
        self.subs.clone()
    }

    /// Move the final classification out instead of cloning it. The map holds
    /// one owned `String` per subsumption pair, so on large outputs the clone
    /// in `subsumptions()` doubles the answer exactly at peak RSS (the full
    /// map, its clone, and the serialised bytes would coexist). End-of-run
    /// extraction paths use this; the reasoner's own map is left empty, so it
    /// can be taken once per run.
    pub fn take_subsumptions(&mut self) -> BTreeMap<String, BTreeSet<String>> {
        std::mem::take(&mut self.subs)
    }

    pub fn emit_clauses(&self) -> Vec<JClause> {
        fn ax(name: &str) -> JAtom {
            JAtom::Concept {
                concept: name.to_string(),
                term: JTerm::Var {
                    name: "x".to_string(),
                },
            }
        }
        let mut out = Vec::new();
        for (a, supers) in &self.subs {
            for d in supers {
                if d == "owl:Nothing" {
                    out.push(JClause {
                        body: vec![ax(a)],
                        head: vec![],
                    });
                } else {
                    out.push(JClause {
                        body: vec![ax(a)],
                        head: vec![ax(d)],
                    });
                }
            }
        }
        out
    }

    pub fn inconsistent(&self) -> bool {
        self.inconsistent
    }

    /// True when at least one worker hit a resource backstop before reaching
    /// its monotone fixpoint. The accumulated consequences are sound but must
    /// not be exposed as a complete classification.
    pub fn incomplete(&self) -> bool {
        self.incomplete
    }

    /// Write the deterministic snapshot of the single production engine kept
    /// for CB certification. Ordinary parallel classifications intentionally
    /// have no such snapshot: merging worker answers is exact, but it is not
    /// one context graph and cannot be represented as one terminal certificate.
    pub fn write_live_terminal_snapshot(
        &self,
        path: impl AsRef<std::path::Path>,
    ) -> Result<(), String> {
        let snapshot = self.live_terminal_snapshot()?;
        if !self.loop_source.is_empty() {
            // the run on `elimN` (`selfq::certified_elim_s`): append the input
            // with its loops and the loop concepts to the snapshot object
            let mut bytes = serde_json::to_vec(&snapshot)
                .map_err(|error| format!("cannot serialize CB live-state snapshot: {error}"))?;
            if bytes.last() != Some(&b'}') {
                return Err("CB live-state snapshot is not a JSON object".to_string());
            }
            bytes.pop();
            let src: Vec<crate::engine::CbLiveClause> = self.loop_source.iter().map(Into::into).collect();
            let extra = serde_json::json!({ "loop_source": src, "loop_concepts": self.loop_concepts });
            let extra = serde_json::to_vec(&extra)
                .map_err(|error| format!("cannot serialize the loop source: {error}"))?;
            bytes.push(b',');
            bytes.extend_from_slice(&extra[1..]);
            bytes.push(b'\n');
            return std::fs::write(path.as_ref(), bytes).map_err(|error| {
                format!("cannot write CB live-state snapshot {}: {error}", path.as_ref().display())
            });
        }
        let file = std::fs::File::create(path.as_ref()).map_err(|error| {
            format!(
                "cannot create CB live-state snapshot {}: {error}",
                path.as_ref().display()
            )
        })?;
        let mut writer = std::io::BufWriter::new(file);
        serde_json::to_writer(&mut writer, &snapshot)
            .map_err(|error| format!("cannot serialize CB live-state snapshot: {error}"))?;
        use std::io::Write;
        writer
            .write_all(b"\n")
            .map_err(|error| format!("cannot finish CB live-state snapshot: {error}"))?;
        writer
            .flush()
            .map_err(|error| format!("cannot flush CB live-state snapshot: {error}"))
    }

    /// Return the deterministic terminal snapshot retained for mandatory Lean
    /// checking.  Keeping this accessor on `Reasoner` ensures the certificate
    /// bundle is built from the same engine whose answer would be published.
    pub fn live_terminal_snapshot(&self) -> Result<crate::engine::CbLiveTerminalSnapshot, String> {
        let engine = self.certificate_engine.as_deref().ok_or_else(|| {
            "CB live-state evidence requires certified mode and a sequential production run"
                .to_string()
        })?;
        if engine.incomplete() {
            return Err("CB live-state emission refused an incomplete engine".to_string());
        }
        Ok(engine.live_terminal_snapshot())
    }

    pub fn dropped_unsupported(&self) -> usize {
        self.dropped
    }

    pub fn num_contexts(&self) -> usize {
        self.num_ctx
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json_io::{JAtom, JClause, JTerm};

    fn vx() -> JTerm {
        JTerm::Var { name: "x".into() }
    }
    fn vn(n: &str) -> JTerm {
        JTerm::Var { name: n.into() }
    }
    fn fx(f: &str) -> JTerm {
        JTerm::Fun {
            function: f.into(),
            arg: Box::new(vx()),
        }
    }
    fn c(name: &str, t: JTerm) -> JAtom {
        JAtom::Concept {
            concept: name.into(),
            term: t,
        }
    }
    fn r(name: &str, s: JTerm, t: JTerm) -> JAtom {
        JAtom::Role {
            role: name.into(),
            source: s,
            target: t,
        }
    }
    fn cl(body: Vec<JAtom>, head: Vec<JAtom>) -> JClause {
        JClause { body, head }
    }

    fn run(clauses: Vec<JClause>) -> Reasoner {
        let mut rr = Reasoner::new(&clauses);
        rr.saturate();
        rr
    }

    fn ind(n: &str) -> JTerm {
        JTerm::Ind { name: n.into() }
    }

    #[test]
    fn unguarded_value_singleton_is_dropped_and_counted() {
        let _test_env = crate::test_env::read();
        let eq = |a: JTerm, b: JTerm| JAtom::Eq { left: a, right: b };
        // The kept value singleton `v(y0) ∧ v(y1) → y0 ≈ y1` (probe
        // s29_probes/v2): no body role joins `y0`, `y1` to `x`.
        let singleton = cl(vec![c("__dt__val__v", vn("y0")), c("__dt__val__v", vn("y1"))],
            vec![eq(vn("y0"), vn("y1"))]);
        // Guarded shapes stay: `≤ 1 R` and `∀R.C` over neighbour variables.
        let at_most = cl(vec![c("A", vx()), r("R", vx(), vn("y0")), r("R", vx(), vn("y1"))],
            vec![eq(vn("y0"), vn("y1"))]);
        let forall = cl(vec![c("A", vx()), r("R", vn("y"), vx())], vec![c("C", vn("y"))]);
        // An unguarded variable only in the head is dropped too.
        let head_only = cl(vec![c("A", vx())], vec![c("C", vn("z"))]);
        let rr = Reasoner::new(&[singleton.clone(), at_most.clone(), forall.clone(), head_only]);
        assert_eq!(rr.dropped_unsupported(), 2);
        let rr = Reasoner::new(&[at_most, forall]);
        assert_eq!(rr.dropped_unsupported(), 0);
        // With a local singleton of the value (`datatypes::SingletonMode::Local`)
        // the singleton clause is left out without being counted.
        let local = cl(vec![r("p", vx(), vn("y0")), r("q", vx(), vn("y1")),
            c("__dt__val__v", vn("y0")), c("__dt__val__v", vn("y1"))], vec![eq(vn("y0"), vn("y1"))]);
        let rr = Reasoner::new(&[singleton.clone(), local.clone()]);
        assert_eq!(rr.dropped_unsupported(), 0);
        // A local singleton of another value does not cover it.
        let other = cl(vec![r("p", vx(), vn("y0")), r("q", vx(), vn("y1")),
            c("__dt__val__w", vn("y0")), c("__dt__val__w", vn("y1"))], vec![eq(vn("y0"), vn("y1"))]);
        let rr = Reasoner::new(&[singleton, other]);
        assert_eq!(rr.dropped_unsupported(), 1);
    }

    #[test]
    fn ground_concept_body_becomes_a_central_guard() {
        let _test_env = crate::test_env::read();
        // D(a) -> ⊥   ==>   D(x) ∧ x≈a -> ⊥   (x ≉ a in the head)
        let GroundBody::Guard(guarded) = ground_concept_body(&cl(vec![c("D", ind("a"))], vec![]))
            else { panic!("expected a guard") };
        let show = |c: &JClause| serde_json::to_string(c).unwrap();
        assert!(guarded == cl(vec![c("D", vx()), JAtom::Eq { left: vx(), right: ind("a") }], vec![]),
            "{}", show(&guarded));
        // C(a) ∧ E(a) -> F(a) ∨ r(a,b)   ==>   C(x) ∧ E(x) ∧ x≈a -> F(x) ∨ r(x,b)
        let GroundBody::Guard(guarded) = ground_concept_body(&cl(
            vec![c("C", ind("a")), c("E", ind("a"))],
            vec![c("F", ind("a")), r("r", ind("a"), ind("b"))],
        )) else { panic!("expected a guard") };
        assert!(guarded == cl(
            vec![c("C", vx()), c("E", vx()), JAtom::Eq { left: vx(), right: ind("a") }],
            vec![c("F", vx()), r("r", vx(), ind("b"))],
        ), "{}", show(&guarded));
        // Ordinary and already-handled shapes are left alone.
        assert!(matches!(ground_concept_body(&cl(vec![c("C", vx())], vec![c("D", ind("a"))])), GroundBody::None));
        assert!(matches!(ground_concept_body(&cl(vec![r("r", ind("a"), ind("b"))], vec![])), GroundBody::None));
        assert!(matches!(ground_concept_body(&cl(
            vec![JAtom::Eq { left: ind("a"), right: ind("b") }], vec![])), GroundBody::None));
        // Shapes without a single-individual guard are unsupported (dropped).
        for clause in [
            cl(vec![c("C", ind("a")), c("E", ind("b"))], vec![]),
            cl(vec![c("C", ind("a")), c("E", vx())], vec![]),
            cl(vec![c("C", ind("a"))], vec![c("D", vx())]),
            cl(vec![r("r", vx(), ind("a"))], vec![c("D", vx())]),
            cl(vec![r("r", ind("a"), ind("b"))], vec![c("D", ind("a"))]),
        ] {
            assert!(matches!(ground_concept_body(&clause), GroundBody::Unsupported));
        }
    }

    #[test]
    fn normalized_variables_use_the_calculus_reserved_namespace() {
        let _test_env = crate::test_env::read();
        let mut builder = Builder::new();
        let mut variables = HashMap::new();
        assert_eq!(builder.term(&vn("x"), &mut variables), Some(X));
        assert_eq!(builder.term(&vn("y"), &mut variables), Some(Y));
        assert_eq!(builder.term(&vn("z"), &mut variables), Some(zvar(1)));
        assert_eq!(builder.term(&vn("w"), &mut variables), Some(zvar(2)));
        assert_eq!(builder.term(&vn("z"), &mut variables), Some(zvar(1)));
    }

    #[test]
    fn one_shot_saturation_releases_converted_input_after_preparation() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
        ];
        let mut retained = Reasoner::new(&clauses);
        retained.saturate();
        let mut released = Reasoner::new(&clauses);
        released.saturate_releasing_input();

        assert_eq!(released.subsumptions(), retained.subsumptions());
        assert!(released.clauses0.is_empty());
        assert!(!retained.clauses0.is_empty());
    }

    fn supers(rr: &Reasoner, a: &str) -> std::collections::BTreeSet<String> {
        rr.subsumptions().get(a).cloned().unwrap_or_default()
    }

    #[test]
    fn concept_hierarchy() {
        let _test_env = crate::test_env::read();
        // A ⊑ B, B ⊑ C  ⟹  A ⊑ B, A ⊑ C
        let rr = run(vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
        ]);
        assert!(supers(&rr, "A").contains("B"));
        assert!(supers(&rr, "A").contains("C"));
    }

    #[test]
    fn private_query_name_filter_retains_predicates_as_conclusions() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("urn:km:private:P", vx())]),
            cl(vec![c("urn:km:private:P", vx())], vec![c("B", vx())]),
        ];
        let reasoner = Reasoner::new(&clauses);
        let prepared = reasoner.prepare();
        let mut queries = prepared.named_queries();
        let excluded = std::collections::HashSet::from(["urn:km:private:P".to_string()]);
        exclude_query_names(&reasoner.sig0, &mut queries, &excluded);
        assert_eq!(queries.len(), 2, "only A and B remain query roots");

        let mut engine = Engine::from_prepared(&prepared);
        engine.run_for(&queries);
        let rows: BTreeMap<_, BTreeSet<_>> = engine
            .subsumptions()
            .into_iter()
            .map(|(subject, supers)| (subject, supers.into_iter().collect()))
            .collect();
        assert!(rows["A"].contains("urn:km:private:P"));
        assert!(rows["A"].contains("B"));
        assert!(!rows.contains_key("urn:km:private:P"));
    }

    #[test]
    fn private_query_name_filter_preserves_unlisted_roots() {
        let _test_env = crate::test_env::read();
        let clauses = vec![cl(vec![c("urn:km:private:P", vx())], vec![c("B", vx())])];
        let reasoner = Reasoner::new(&clauses);
        let prepared = reasoner.prepare();
        let mut queries = prepared.named_queries();
        let excluded = std::collections::HashSet::from(["urn:km:private:Other".to_string()]);
        exclude_query_names(&reasoner.sig0, &mut queries, &excluded);
        assert!(queries
            .iter()
            .any(|&iri| { reasoner.sig0.concept_names[iri as usize] == "urn:km:private:P" }));
    }

    #[test]
    fn mutual_unit_queries_share_one_representative_and_restore_rows() {
        let _test_env = crate::test_env::read();
        // A ≡ B, B ≡ C and C ⊑ D. The unit SCC forms one equivalence group.
        // Classification runs one root for the
        // group, then restores the exact non-reflexive row for every alias.
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("A", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
            cl(vec![c("C", vx())], vec![c("B", vx())]),
            cl(vec![c("C", vx())], vec![c("D", vx())]),
        ];
        let mut probe = Reasoner::new(&clauses);
        let queries = probe.prepare().named_queries();
        let (representatives, groups) = probe.collapse_mutual_unit_queries(&queries);
        assert_eq!(queries.len(), 4);
        assert_eq!(representatives.len(), 2, "A/B/C plus D need two roots");
        assert_eq!(groups.len(), 1);

        probe.saturate();
        assert_eq!(
            supers(&probe, "A"),
            ["B", "C", "D"].into_iter().map(String::from).collect()
        );
        assert_eq!(
            supers(&probe, "B"),
            ["A", "C", "D"].into_iter().map(String::from).collect()
        );
        assert_eq!(
            supers(&probe, "C"),
            ["A", "B", "D"].into_iter().map(String::from).collect()
        );
    }

    #[test]
    fn cyclic_unit_paths_collapse_without_direct_opposite_edges() {
        let _test_env = crate::test_env::read();
        // No edge has its direct opposite, but A -> B -> C -> A proves all
        // three concepts equivalent. The SCC scheduler must see that proof.
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
            cl(vec![c("C", vx())], vec![c("A", vx())]),
            cl(vec![c("C", vx())], vec![c("D", vx())]),
        ];
        let mut probe = Reasoner::new(&clauses);
        let queries = probe.prepare().named_queries();
        let (representatives, groups) = probe.collapse_mutual_unit_queries(&queries);
        assert_eq!(representatives.len(), 2);
        assert_eq!(groups.len(), 1);
        assert_eq!(groups[0].1.len(), 3);

        probe.saturate();
        assert_eq!(
            supers(&probe, "A"),
            ["B", "C", "D"].into_iter().map(String::from).collect()
        );
        assert_eq!(
            supers(&probe, "B"),
            ["A", "C", "D"].into_iter().map(String::from).collect()
        );
        assert_eq!(
            supers(&probe, "C"),
            ["A", "B", "D"].into_iter().map(String::from).collect()
        );
    }

    #[test]
    fn one_way_unit_implications_do_not_collapse_queries() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
        ];
        let probe = Reasoner::new(&clauses);
        let queries = probe.prepare().named_queries();
        let (representatives, groups) = probe.collapse_mutual_unit_queries(&queries);
        assert_eq!(representatives, queries);
        assert!(groups.is_empty());
    }

    #[test]
    fn repeated_run_for_batches_match_one_shot_fixpoint() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![r("R", vx(), fx("f"))]),
            cl(vec![c("A", vx())], vec![c("B", fx("f"))]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
            cl(
                vec![r("R", vx(), vn("y")), c("C", vn("y"))],
                vec![c("D", vx())],
            ),
            cl(vec![c("E", vx())], vec![c("A", vx())]),
        ];
        let reasoner = Reasoner::new(&clauses);
        let prepared = reasoner.prepare();
        let queries = prepared.named_queries();

        let mut one_shot = Engine::from_prepared(&prepared);
        one_shot.run_for(&queries);
        let mut batched = Engine::from_prepared(&prepared);
        for batch in queries.chunks(2) {
            batched.run_for(batch);
        }

        assert_eq!(batched.subsumptions(), one_shot.subsumptions());
        assert_eq!(batched.inconsistent(), one_shot.inconsistent());
        assert_eq!(batched.incomplete(), one_shot.incomplete());
    }

    #[test]
    fn disjointness_unsat() {
        let _test_env = crate::test_env::read();
        // A ⊑ B, A ⊑ C, B ⊓ C ⊑ ⊥  ⟹  A unsatisfiable
        let rr = run(vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("A", vx())], vec![c("C", vx())]),
            cl(vec![c("B", vx()), c("C", vx())], vec![]),
        ]);
        assert!(supers(&rr, "A").contains("owl:Nothing"));
    }

    #[test]
    fn direct_bottom_class_reported_unsat() {
        let _test_env = crate::test_env::read();
        let rr = run(vec![
            cl(vec![c("C", vx())], vec![]),
            cl(vec![c("D", vx())], vec![c("C", vx())]),
            cl(vec![c("A", vx())], vec![c("B", vx())]),
        ]);
        assert!(supers(&rr, "C").contains("owl:Nothing"));
        assert!(supers(&rr, "D").contains("owl:Nothing"));
        assert!(!supers(&rr, "A").contains("owl:Nothing"));
        assert!(!supers(&rr, "B").contains("owl:Nothing"));
        assert!(supers(&rr, "A").contains("B"));
    }

    #[test]
    fn user_class_named_nothing_is_not_bottom() {
        let _test_env = crate::test_env::read();
        let rr = run(vec![
            cl(vec![c("A", vx())], vec![c("Nothing", vx())]),
            cl(vec![c("B", vx())], vec![c("A", vx())]),
        ]);
        assert!(supers(&rr, "A").contains("Nothing"));
        assert!(supers(&rr, "B").contains("A"));
        assert!(!supers(&rr, "A").contains("owl:Nothing"));
        assert!(!supers(&rr, "B").contains("owl:Nothing"));
        assert!(!rr.inconsistent());
    }

    #[test]
    fn disjunction_no_spurious_subsumption() {
        let _test_env = crate::test_env::read();
        // A ⊑ B ⊔ C must NOT yield A ⊑ B or A ⊑ C (this was the soundness bug).
        let rr = run(vec![cl(
            vec![c("A", vx())],
            vec![c("B", vx()), c("C", vx())],
        )]);
        assert!(!supers(&rr, "A").contains("B"));
        assert!(!supers(&rr, "A").contains("C"));
        assert!(!rr.inconsistent());
    }

    #[test]
    fn existential_subsumption() {
        let _test_env = crate::test_env::read();
        // A ⊑ ∃R.B, B ⊑ C, ∃R.C ⊑ D  ⟹  A ⊑ D  (exercises Succ + Pred).
        let rr = run(vec![
            cl(vec![c("A", vx())], vec![r("R", vx(), fx("f"))]),
            cl(vec![c("A", vx())], vec![c("B", fx("f"))]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
            cl(
                vec![r("R", vx(), vn("y")), c("C", vn("y"))],
                vec![c("D", vx())],
            ),
        ]);
        assert!(
            supers(&rr, "A").contains("D"),
            "expected A ⊑ D, got {:?}",
            supers(&rr, "A")
        );
    }

    #[test]
    fn take_subsumptions_moves_the_final_map_once() {
        let _test_env = crate::test_env::read();
        // The moving accessor must return exactly the map the cloning accessor
        // returns (end-of-run extraction paths use it to avoid doubling the
        // answer at peak RSS), and it can only be taken once.
        let mut rr = run(vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
        ]);
        let cloned = rr.subsumptions();
        let taken = rr.take_subsumptions();
        assert_eq!(cloned, taken);
        assert!(taken
            .get("A")
            .is_some_and(|s| s.contains("B") && s.contains("C")));
        assert!(rr.subsumptions().is_empty());
        assert!(rr.take_subsumptions().is_empty());
    }

    /// KM_ROOT_ORDERED test driver: select the mode on this thread (the
    /// gated driver is single-threaded, so the thread-local is authoritative)
    /// and classify. `saturate` resets the mode before returning.
    fn run_root_ordered(clauses: Vec<JClause>, mode: u8) -> Reasoner {
        let mut rr = Reasoner::new(&clauses);
        set_root_ordered(mode);
        rr.saturate();
        rr
    }

    /// The `KM_ORDERED_ALL` trap (calc.rs verdict): with `X` interned before
    /// `B`, the entailed named unit `B` is non-maximal behind the maximal `B`
    /// in `⊤ → X ∨ B`... precisely: from `A ⊑ X ⊔ B` and `X ⊑ B`, `B` is
    /// entailed, but under the total order `B` is maximal and unresolvable, so
    /// `X ⊑ B` never fires and `⊤ → B(x)` never surfaces. The refutation
    /// residue readout must recover it in both modes.
    #[test]
    fn root_ordered_recovers_trapped_named_unit() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("X", vx()), c("B", vx())]),
            cl(vec![c("X", vx())], vec![c("B", vx())]),
        ];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            assert!(
                supers(&rr, "A").contains("B"),
                "mode {}: expected A ⊑ B (trapped unit recovered), got {:?}",
                mode,
                supers(&rr, "A")
            );
            assert!(
                !supers(&rr, "A").contains("X"),
                "mode {}: A ⊑ X is not entailed, got {:?}",
                mode,
                supers(&rr, "A")
            );
            assert!(!rr.inconsistent());
        }
    }

    /// Same ontology with the opposite interning order (`B` before `X`): the
    /// maximal disjunct `X` IS resolvable, so ordered resolution consumes it
    /// directly and the unit surfaces without repair. Result must be identical.
    #[test]
    fn root_ordered_trap_other_interning_order() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("B", vx()), c("X", vx())]),
            cl(vec![c("X", vx())], vec![c("B", vx())]),
        ];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            assert!(supers(&rr, "A").contains("B"));
            assert!(!supers(&rr, "A").contains("X"));
        }
    }

    /// Trapped unit chained through a second named super: A ⊑ X ⊔ B, X ⊑ B,
    /// B ⊑ C entails A ⊑ B and A ⊑ C; under the order both are trapped
    /// (C maximal-unresolvable in ⊤ → X ∨ C) and both must be recovered.
    #[test]
    fn root_ordered_recovers_chained_trapped_units() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("X", vx()), c("B", vx())]),
            cl(vec![c("X", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
        ];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            let s = supers(&rr, "A");
            assert!(s.contains("B") && s.contains("C"), "mode {mode}: got {s:?}");
            assert!(!s.contains("X"), "mode {mode}: got {s:?}");
        }
    }

    /// The soundness direction: a bare disjunction must not turn into a
    /// subsumption through the refutation readout (candidates that are not
    /// entailed must fail their refutation).
    #[test]
    fn root_ordered_no_spurious_subsumption() {
        let _test_env = crate::test_env::read();
        let clauses = vec![cl(vec![c("A", vx())], vec![c("B", vx()), c("C", vx())])];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            assert!(!supers(&rr, "A").contains("B"));
            assert!(!supers(&rr, "A").contains("C"));
            assert!(!rr.inconsistent());
        }
    }

    /// Exclusive global disjunction (the live-family shape): ⊤ ⊑ P ⊔ N with
    /// P ⊓ N ⊑ ⊥ and A ⊑ P. Expect exactly A ⊑ P (never the sibling), and no
    /// inconsistency, in both modes.
    #[test]
    fn root_ordered_exclusive_global_disjunction() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![], vec![c("P", vx()), c("N", vx())]),
            cl(vec![c("P", vx()), c("N", vx())], vec![]),
            cl(vec![c("A", vx())], vec![c("P", vx())]),
        ];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            let s = supers(&rr, "A");
            assert!(s.contains("P"), "mode {mode}: got {s:?}");
            assert!(!s.contains("N"), "mode {mode}: got {s:?}");
            assert!(!rr.inconsistent());
        }
    }

    /// Unsat query under the ordered regime: the ⊥ readout is order-robust.
    #[test]
    fn root_ordered_unsat_query() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("B", vx())]),
            cl(vec![c("A", vx())], vec![c("C", vx())]),
            cl(vec![c("B", vx()), c("C", vx())], vec![]),
        ];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            assert!(supers(&rr, "A").contains("owl:Nothing"), "mode {mode}");
        }
    }

    /// Disjunction over a successor (the historical KM_ORDERED_ALL probe,
    /// calc.rs + lean disjsucc): A ⊑ ∃R.Q, Q ⊑ C ⊔ D, C ⊑ E, D ⊑ E,
    /// ∃R.E ⊑ G ⟹ A ⊑ G. Mode 1 leaves successors on the complete
    /// incomparable regime; mode 2 orders them and must still export G via the
    /// disjunct-by-disjunct consumption chain (pred triggers sit at the bottom
    /// of the order).
    #[test]
    fn root_ordered_disjunction_over_successor() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![r("R", vx(), fx("f"))]),
            cl(vec![c("A", vx())], vec![c("Q", fx("f"))]),
            cl(vec![c("Q", vx())], vec![c("C", vx()), c("D", vx())]),
            cl(vec![c("C", vx())], vec![c("E", vx())]),
            cl(vec![c("D", vx())], vec![c("E", vx())]),
            cl(
                vec![r("R", vx(), vn("y")), c("E", vn("y"))],
                vec![c("G", vx())],
            ),
        ];
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            assert!(
                supers(&rr, "A").contains("G"),
                "mode {}: expected A ⊑ G, got {:?}",
                mode,
                supers(&rr, "A")
            );
        }
    }

    /// End-to-end equivalence on a mixed ontology (disjunction + existential +
    /// disjointness + hierarchy): the ordered modes must produce exactly the
    /// default engine's subsumption map.
    #[test]
    fn root_ordered_matches_default_engine() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            cl(vec![c("A", vx())], vec![c("X", vx()), c("B", vx())]),
            cl(vec![c("X", vx())], vec![c("B", vx())]),
            cl(vec![c("B", vx())], vec![c("C", vx())]),
            cl(vec![c("H", vx())], vec![r("R", vx(), fx("f"))]),
            cl(vec![c("H", vx())], vec![c("Q", fx("f"))]),
            cl(vec![c("Q", vx())], vec![c("C2", vx()), c("D2", vx())]),
            cl(vec![c("C2", vx())], vec![c("E", vx())]),
            cl(vec![c("D2", vx())], vec![c("E", vx())]),
            cl(
                vec![r("R", vx(), vn("y")), c("E", vn("y"))],
                vec![c("G", vx())],
            ),
            cl(vec![], vec![c("P", vx()), c("N", vx())]),
            cl(vec![c("P", vx()), c("N", vx())], vec![]),
            cl(vec![c("U", vx())], vec![c("P", vx())]),
            cl(vec![c("W", vx())], vec![c("B", vx())]),
            cl(vec![c("W", vx())], vec![c("N", vx())]),
        ];
        let base = run(clauses.clone());
        for mode in [1u8, 2u8] {
            let rr = run_root_ordered(clauses.clone(), mode);
            assert_eq!(
                rr.subsumptions(),
                base.subsumptions(),
                "mode {mode}: ordered readout differs from the default engine"
            );
            assert_eq!(rr.inconsistent(), base.inconsistent(), "mode {mode}");
        }
    }

    #[test]
    fn factor_number_restriction_clash() {
        let _test_env = crate::test_env::read();
        // Three pairwise-distinct witnesses f,g,h (head inequalities, encoded as
        // body equalities) together with the ≤2 conclusion "at least two of the
        // three coincide" (a head disjunction of equalities) is unsatisfiable.
        // Requires Factor + Eq/Ineq.
        let eqa = |a: JTerm, b: JTerm| JAtom::Eq { left: a, right: b };
        let rr = run(vec![
            // A -> f≈g ∨ f≈h ∨ g≈h
            cl(
                vec![c("A", vx())],
                vec![
                    eqa(fx("f"), fx("g")),
                    eqa(fx("f"), fx("h")),
                    eqa(fx("g"), fx("h")),
                ],
            ),
            // {A, f≈g} -> ⊥   (i.e. A -> f≉g)
            cl(vec![c("A", vx()), eqa(fx("f"), fx("g"))], vec![]),
            cl(vec![c("A", vx()), eqa(fx("f"), fx("h"))], vec![]),
            cl(vec![c("A", vx()), eqa(fx("g"), fx("h"))], vec![]),
        ]);
        assert!(
            supers(&rr, "A").contains("owl:Nothing"),
            "expected A unsatisfiable, got {:?}",
            supers(&rr, "A")
        );
    }

    #[test]
    fn min_cardinality_recognition() {
        let _test_env = crate::test_env::read();
        // P ⊑ ∃r.J1, P ⊑ ∃r.J2, J1 ⊑ J, J2 ⊑ J, J1 ⊓ J2 ⊑ ⊥, ≥2 r.J ⊑ G
        // (recognition clause: r(x,y1) ∧ J(y1) ∧ r(x,y2) ∧ J(y2) → G(x) ∨ y1≈y2)
        // ⟹ P ⊑ G: the merged-witness disjunct dies via disjointness.
        let eqa = |a: JTerm, b: JTerm| JAtom::Eq { left: a, right: b };
        let rr = run(vec![
            cl(vec![c("P", vx())], vec![r("r", vx(), fx("f1"))]),
            cl(vec![c("P", vx())], vec![c("J1", fx("f1"))]),
            cl(vec![c("P", vx())], vec![r("r", vx(), fx("f2"))]),
            cl(vec![c("P", vx())], vec![c("J2", fx("f2"))]),
            cl(vec![c("J1", vx())], vec![c("J", vx())]),
            cl(vec![c("J2", vx())], vec![c("J", vx())]),
            cl(vec![c("J1", vx()), c("J2", vx())], vec![]),
            cl(
                vec![
                    r("r", vx(), vn("y1")),
                    c("J", vn("y1")),
                    r("r", vx(), vn("y2")),
                    c("J", vn("y2")),
                ],
                vec![c("G", vx()), eqa(vn("y1"), vn("y2"))],
            ),
        ]);
        assert!(
            supers(&rr, "P").contains("G"),
            "expected P ⊑ G, got {:?}",
            supers(&rr, "P")
        );
    }

    #[test]
    fn min_cardinality_recognition_three_witnesses() {
        let _test_env = crate::test_env::read();
        // Same as min_cardinality_recognition but with three pairwise-disjoint
        // witnesses and a ≥3 recognition clause (3 equality disjuncts in the
        // head).  Pins the central-strategy fact-core fix: refuting the
        // disjuncts needs per-disjunct conditional refutations from the
        // successor context ([A1,A2]→⊥ etc.), which a union core (A1,A2,A3
        // asserted at once) cannot supply.
        let eqa = |a: JTerm, b: JTerm| JAtom::Eq { left: a, right: b };
        let mut clauses = vec![cl(
            vec![
                r("r", vx(), vn("y1")),
                c("J", vn("y1")),
                r("r", vx(), vn("y2")),
                c("J", vn("y2")),
                r("r", vx(), vn("y3")),
                c("J", vn("y3")),
            ],
            vec![
                c("G", vx()),
                eqa(vn("y1"), vn("y2")),
                eqa(vn("y1"), vn("y3")),
                eqa(vn("y2"), vn("y3")),
            ],
        )];
        for i in 1..=3 {
            let (ai, fi) = (format!("A{}", i), format!("f{}", i));
            clauses.push(cl(vec![c("P", vx())], vec![r("r", vx(), fx(&fi))]));
            clauses.push(cl(vec![c("P", vx())], vec![c(&ai, fx(&fi))]));
            clauses.push(cl(vec![c(&ai, vx())], vec![c("J", vx())]));
        }
        for i in 1..=3 {
            for j in (i + 1)..=3 {
                clauses.push(cl(
                    vec![c(&format!("A{}", i), vx()), c(&format!("A{}", j), vx())],
                    vec![],
                ));
            }
        }
        let rr = run(clauses);
        assert!(
            supers(&rr, "P").contains("G"),
            "expected P ⊑ G, got {:?}",
            supers(&rr, "P")
        );
    }

    #[test]
    fn role_hierarchy_and_domain() {
        let _test_env = crate::test_env::read();
        // R ⊑ S, ∃S.⊤ ⊑ A, and B ⊑ ∃R.⊤  ⟹  B ⊑ A
        let rr = run(vec![
            cl(vec![r("R", vx(), vn("y"))], vec![r("S", vx(), vn("y"))]),
            cl(vec![r("S", vx(), vn("y"))], vec![c("A", vx())]),
            cl(vec![c("B", vx())], vec![r("R", vx(), fx("g"))]),
        ]);
        assert!(
            supers(&rr, "B").contains("A"),
            "expected B ⊑ A, got {:?}",
            supers(&rr, "B")
        );
    }

    #[test]
    fn incomplete_worker_state_is_sticky() {
        let _test_env = crate::test_env::read();
        let mut rr = Reasoner::new(&[]);
        assert!(!rr.incomplete());
        rr.absorb(Vec::new(), false, true, 0);
        assert!(rr.incomplete());
        rr.absorb(Vec::new(), false, false, 0);
        assert!(rr.incomplete());
    }
}
