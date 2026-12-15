//! Core data structures for the disjunctive context calculus of
//! Tena-Cucala, Cuenca Grau, and Horrocks (CB reasoning for ALCHOIQ / SROIQ),
//! as implemented in the Sequoia reasoner.
//!
//! Faithful Rust port of the term / predicate / literal / clause representation
//! and the *context literal ordering* (`clauses/package.scala`,
//! `clauses/Term.scala`).
//!
//! Term encoding preserves Sequoia's integer term order in a `u32` layout:
//!   * neighbour variables `z_i`, predecessor `y`, and central `x` occupy the
//!     first 2^16 ids, in that order;
//!   * named individuals follow `x`;
//!   * successor terms `f_i(x)` start at `FTERM_BASE`;
//!   * grounded successors `f_i(o_k)` start at `COMP_BASE`.
//! Thus `z_i < y < x < o_k < f_i(x)`
//! < f_i(o_k); function terms are maximal, which orients paramodulation
//! downward. Individuals (nominal constants, ALCHOIQ calculus — see
//! docs/NOMINALS-CB.md) sit between x and the function terms: this total
//! order satisfies Def 3 of arXiv:1805.01396 given the pred-trigger-bottom
//! refinement in `pred_lteq` (its condition 6 only needs predecessor-trigger
//! atoms not to dominate non-trivial terms, which that refinement enforces).
//! Composite `f(o)` terms (root-context successors) live above all `f(x)`
//! terms and embed the (function, individual) pair order positionally so the
//! congruence condition `f(o1) ≻ f(o2) ⟺ o1 ≻ o2` holds on the raw ids. Using
//! the full unsigned 32-bit space avoids the old signed packing ceiling hit by
//! assertion-heavy ontologies while keeping every stored term four bytes.

use std::collections::HashMap;
use std::sync::OnceLock;

/// A term is just its ordered unsigned integer id (see module docs).
pub type Term = u32;

/// Leave 2^16 ordered slots for Sequoia's variables. In normalized OWL clauses
/// the actual neighbour-variable count is tiny, but the explicit guard in
/// `zvar` makes exhaustion fail loudly rather than wrap.
pub const X: Term = (1 << 16) - 1;
pub const Y: Term = X - 1;
const IND_BASE: Term = X;
/// Individuals occupy `X + 1 .. FTERM_BASE` (983,040 available ids).
pub const FTERM_BASE: Term = 1 << 20;
/// `f(x)` Skolem terms occupy `FTERM_BASE .. COMP_BASE`.
pub const COMP_BASE: Term = 1 << 22;
/// Composite `f(o)` terms occupy `COMP_BASE ..`, **owner-major**: the raw
/// individual id in the bits above `COMP_FN_BITS`, `(f - FTERM_BASE)` in the
/// low bits. The numeric order of term ids is KM's term order, so Skolem
/// terms are ordered by their individual first and by their function second:
/// `f(o) < g(o')` whenever `o < o'`. The completeness proof with merged
/// individuals needs this (docs/CB-ALGORITHM-PROOF.md section 4.56): the
/// normal form of a Skolem term of a representative `b` is then a term of `b`
/// (or an individual), never a Skolem term of an individual merged into `b`
/// (s42 run d310: function-major ids made `f2(o4)` the normal form of
/// `f4(o3)` after `o4 ≈ o3`). The default 15-bit function field covers 32,767
/// Skolem functions and 130,943 individuals simultaneously, including ORE
/// 15846 (129,647 individuals / 20,932 functions). A worker may select another
/// split through `KM_COMP_FN_BITS` before saturation. The orchestrator derives
/// that value from exact normalized-clause symbol counts; for example, a
/// 17-bit function field covers ORE 1194 (18,055 individuals / 130,303
/// normalized Skolem functions).
pub const COMP_FN_BITS: u32 = 15;
static ACTIVE_COMP_FN_BITS: OnceLock<u32> = OnceLock::new();

#[inline]
fn comp_fn_bits() -> u32 {
    *ACTIVE_COMP_FN_BITS.get_or_init(|| {
        let bits = std::env::var("KM_COMP_FN_BITS")
            .ok()
            .and_then(|value| value.parse::<u32>().ok())
            .unwrap_or(COMP_FN_BITS);
        assert!((1..32).contains(&bits), "KM_COMP_FN_BITS must be in 1..32");
        bits
    })
}

/// Active low-bit (function) width used by the packed `f(o)` representation.
/// Certificate evidence records this value so its consumer can decode the
/// exact terms that participated in saturation instead of assuming the
/// default layout.
#[inline]
pub(crate) fn active_comp_fn_bits() -> u32 {
    comp_fn_bits()
}

/// The number of individual ids (counting from 0) that fit above a function
/// field of `bits` bits.
#[inline]
pub fn comp_individual_capacity(bits: u32) -> u64 {
    ((Term::MAX - COMP_BASE) as u64 + 1) >> bits
}

/// Pick a positional split that represents every dense function and
/// individual id. Prefer the default 15-bit function field whenever it fits.
pub fn choose_comp_fn_bits(functions: u64, individuals: u64) -> Option<u32> {
    let fits = |bits: u32| functions < (1u64 << bits) && individuals < comp_individual_capacity(bits);
    if fits(COMP_FN_BITS) {
        return Some(COMP_FN_BITS);
    }
    let minimum = if functions == 0 {
        1
    } else {
        (u64::BITS - functions.leading_zeros()).max(1)
    };
    (minimum..32).find(|&bits| fits(bits))
}

/// Pick the widest function field that still represents a dense individual
/// domain when the frontend did not retain an exact normalized-function count.
///
/// Ordinary classification intentionally omits the expensive clause-profile
/// scan. The widest function field that keeps every individual id leaves the
/// largest possible room for functions. It cannot make a representable
/// `(function, individual)` pair unrepresentable: every narrower split has no
/// more function capacity. The encoded order remains individual first and
/// function second.
pub fn choose_comp_fn_bits_unknown_functions(individuals: u64) -> Option<u32> {
    (1..32).rev().find(|&bits| individuals < comp_individual_capacity(bits))
}

#[inline]
pub fn zvar(i: i32) -> Term {
    assert!(
        i >= 1 && (i as Term) < Y,
        "neighbour-variable term space exhausted"
    );
    Y - i as Term
}
#[inline]
pub fn fterm(i: i32) -> Term {
    assert!(
        i >= 1 && (i as Term) < COMP_BASE - FTERM_BASE,
        "Skolem-function term space exhausted"
    );
    FTERM_BASE + i as Term
}
/// Individual (nominal constant) term, id `k >= 1`.
#[inline]
pub fn ind_term(k: i32) -> Term {
    assert!(
        k >= 1 && (k as Term) < FTERM_BASE - IND_BASE,
        "named-individual term space exhausted"
    );
    IND_BASE + k as Term
}
/// Recover the dense named-individual id used by the frontend interner.
#[inline]
pub fn ind_id(t: Term) -> i32 {
    debug_assert!(is_individual(t));
    (t - IND_BASE) as i32
}
#[inline]
pub fn is_central(t: Term) -> bool {
    t == X
}
#[inline]
pub fn is_pred_var(t: Term) -> bool {
    t == Y
}
#[inline]
pub fn is_neighbour(t: Term) -> bool {
    t < X
}
#[inline]
pub fn is_var(t: Term) -> bool {
    t <= X
}
#[inline]
pub fn is_individual(t: Term) -> bool {
    t > IND_BASE && t < FTERM_BASE
}
/// `true` for Skolem terms: both `f(x)` and root-context `f(o)` composites.
#[inline]
pub fn is_function(t: Term) -> bool {
    t >= FTERM_BASE
}
/// Composite `f(o)` term for `f = fterm(i)` and individual `o = ind_term(k)`.
/// Panics (never silently wraps) when the ontology exceeds the packed ranges;
/// nominal-mode scale limits are reported, not approximated.
#[inline]
pub fn comp_term(f: Term, o: Term) -> Term {
    debug_assert!(is_function(f) && f < COMP_BASE && is_individual(o));
    let fi = f - FTERM_BASE;
    let oi = o - IND_BASE;
    let bits = comp_fn_bits();
    let packed = ((oi as u64) << bits) + fi as u64;
    assert!(
        (fi as u64) < (1u64 << bits) && packed <= (Term::MAX - COMP_BASE) as u64,
        "nominal mode: f(o) term space exhausted (f id {fi}, individual {})",
        ind_id(o)
    );
    COMP_BASE + packed as Term
}
#[inline]
pub fn is_comp(t: Term) -> bool {
    t >= COMP_BASE
}
/// Decompose a composite `f(o)` term into `(f, o)` (the `fterm` and the
/// individual).
#[inline]
pub fn comp_parts(t: Term) -> (Term, Term) {
    debug_assert!(is_comp(t));
    let v = t - COMP_BASE;
    let bits = comp_fn_bits();
    (FTERM_BASE + (v & ((1 << bits) - 1)), IND_BASE + (v >> bits))
}
#[inline]
pub fn term_max(a: Term, b: Term) -> Term {
    a.max(b)
}

/// Interned IRI id with a flag for whether the concept/role is a *named*
/// (query-classifiable) symbol of the input ontology or an *internal*
/// auxiliary introduced by normalisation (e.g. the `Q_i` disjuncts).
pub type Iri = u32;

/// Predicate atom: `Concept(iri, t)` or `Role(iri, s, t)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Pred {
    /// `iri(t)`
    Concept { iri: Iri, t: Term },
    /// `iri(s, t)`
    Role { iri: Iri, s: Term, t: Term },
}

impl Pred {
    #[inline]
    pub fn max_term(&self) -> Term {
        match *self {
            Pred::Concept { t, .. } => t,
            Pred::Role { s, t, .. } => term_max(s, t),
        }
    }
    #[inline]
    pub fn has_central_variable(&self) -> bool {
        match *self {
            Pred::Concept { t, .. } => is_central(t),
            Pred::Role { .. } => true,
        }
    }
    #[inline]
    pub fn is_function_free(&self) -> bool {
        match *self {
            Pred::Concept { t, .. } => !is_function(t),
            Pred::Role { s, t, .. } => !is_function(s) && !is_function(t),
        }
    }
    /// `true` iff every term is an individual or an `f(o)` composite — a
    /// ground atom of the nominal calculus (B(o), S(o,o'), …). Ground body
    /// atoms are copied verbatim by the Pred rule rather than resolved
    /// against the predecessor (arXiv:1805.01396 Table 2).
    pub fn is_ground(&self) -> bool {
        fn g(t: Term) -> bool {
            is_individual(t) || is_comp(t)
        }
        match *self {
            Pred::Concept { t, .. } => g(t),
            Pred::Role { s, t, .. } => g(s) && g(t),
        }
    }
    pub fn apply(&self, sigma: &dyn Fn(Term) -> Term) -> Pred {
        match *self {
            Pred::Concept { iri, t } => Pred::Concept { iri, t: sigma(t) },
            Pred::Role { iri, s, t } => Pred::Role {
                iri,
                s: sigma(s),
                t: sigma(t),
            },
        }
    }
}

/// Head literal: a predicate, or an (in)equality with `s >= t` in the term order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Lit {
    P(Pred),
    /// `s == t`, normalised so `s >= t`.
    Eq {
        s: Term,
        t: Term,
    },
    /// `s != t`, normalised so `s >= t`.
    Ineq {
        s: Term,
        t: Term,
    },
}

impl Lit {
    pub fn eq(a: Term, b: Term) -> Lit {
        if a >= b {
            Lit::Eq { s: a, t: b }
        } else {
            Lit::Eq { s: b, t: a }
        }
    }
    pub fn ineq(a: Term, b: Term) -> Lit {
        if a >= b {
            Lit::Ineq { s: a, t: b }
        } else {
            Lit::Ineq { s: b, t: a }
        }
    }
    #[inline]
    pub fn max_term(&self) -> Term {
        match *self {
            Lit::P(p) => p.max_term(),
            Lit::Eq { s, .. } | Lit::Ineq { s, .. } => s,
        }
    }
    #[inline]
    pub fn is_valid_equation(&self) -> bool {
        matches!(*self, Lit::Eq { s, t } if s == t)
    }
    #[inline]
    pub fn is_invalid_equation(&self) -> bool {
        matches!(*self, Lit::Ineq { s, t } if s == t)
    }
    #[inline]
    pub fn is_function_free(&self) -> bool {
        match *self {
            Lit::P(p) => p.is_function_free(),
            Lit::Eq { s, t } | Lit::Ineq { s, t } => !is_function(s) && !is_function(t),
        }
    }
    pub fn apply(&self, sigma: &dyn Fn(Term) -> Term) -> Lit {
        match *self {
            Lit::P(p) => Lit::P(p.apply(sigma)),
            Lit::Eq { s, t } => Lit::eq(sigma(s), sigma(t)),
            Lit::Ineq { s, t } => Lit::ineq(sigma(s), sigma(t)),
        }
    }
    /// Rewrite the maximal side `l` of this literal to `r` (paramodulation).
    pub fn rewrite(&self, l: Term, r: Term) -> Option<Lit> {
        match *self {
            Lit::P(Pred::Concept { iri, t }) if t == l => Some(Lit::P(Pred::Concept { iri, t: r })),
            Lit::P(Pred::Role { iri, s, t }) => {
                if s == l {
                    Some(Lit::P(Pred::Role { iri, s: r, t }))
                } else if t == l {
                    Some(Lit::P(Pred::Role { iri, s, t: r }))
                } else {
                    None
                }
            }
            Lit::Eq { s, t } if s == l => Some(Lit::eq(r, t)),
            Lit::Ineq { s, t } if s == l => Some(Lit::ineq(r, t)),
            _ => None,
        }
    }
    pub fn contains_at_rewrite_position(&self, l: Term) -> bool {
        match *self {
            Lit::P(Pred::Concept { t, .. }) => t == l,
            Lit::P(Pred::Role { s, t, .. }) => s == l || t == l,
            Lit::Eq { s, .. } | Lit::Ineq { s, .. } => s == l,
        }
    }
}

/// Global, immutable trigger / classification information about the ontology
/// signature, used to decide Succ/Pred triggers and the ordering.
#[derive(Default, Clone)]
pub struct Sig {
    /// `iri` of every concept name in interning order; reverse map for output.
    pub concept_names: Vec<String>,
    pub role_names: Vec<String>,
    pub concept_id: HashMap<String, Iri>,
    pub role_id: HashMap<String, Iri>,
    /// `true` if concept iri is an internal auxiliary (not a query concept).
    pub concept_internal: Vec<bool>,
    /// Su / Pr trigger sets (computed from ontology clause bodies).
    pub concept_succ_trigger: Vec<bool>,
    /// `true` if concept iri is a transitivity/role-chain *reachability*
    /// bookkeeping concept (`__trans__…` / `__chain__…`).  These never occur as
    /// existential fillers — they are only ever derived in clause heads on the
    /// central variable — so a `reach(f)` fact on a successor `f` is always a
    /// redundant push-back of what `f`'s own (sub-)context already derived
    /// natively.  Excluding them from Succ triggers keeps the successor's core
    /// from growing on pushed-back reachability (which otherwise spawns a
    /// combinatorial cascade of grown-core contexts that overruns the message
    /// budget and drops deep reachability), without losing any derivation.
    pub concept_reach: Vec<bool>,
    pub forward_role_succ_trigger: Vec<bool>,
    pub backward_role_succ_trigger: Vec<bool>,
    /// concept iris asserted unsatisfiable (body length 1, empty head).
    pub nothing: Vec<bool>,
    /// the special `owl:Nothing` concept id, if present.
    pub bottom: Option<Iri>,
    /// Forward predecessor central class labels to successor contexts as
    /// edge-conditioned neighbour hypotheses. Enabled automatically for source
    /// clauses with roles directed into the central variable; KM_RSUCC can
    /// additionally request it for diagnostic runs.
    pub rsucc: bool,
    /// Concepts whose label on an individual `o` the ground context offers to
    /// the successors `f(o)` of `o` (`rsucc_offered_over`): those a source
    /// clause reads on a neighbour joined to the centre by an edge that can
    /// lead from a successor to its predecessor (`grounded_label_concepts`).
    pub grounded_label: Vec<bool>,
    /// The r-Succ rule of arXiv:1805.01396 (`Su^r` contains `B(o)`): every
    /// context offers its maximal labels `B(o)` on individuals over every
    /// successor edge, keeping the constant (`CBRSuccClosure.IndividualLabels`
    /// with `everyEdge`). `grounded_label` then holds every concept a source
    /// clause reads on a neighbour (`grounded_label_concepts`).
    pub individual_labels_every_edge: bool,
    /// Demand-driven label offers (Lean `CBRSuccClosure.labelReaders`): for
    /// a concept `B`, the central role atoms a source clause joins to a body
    /// atom `B(v)` on a neighbour (`true`: `role(x, v)`; `false`: `role(v, x)`).
    pub label_readers: Vec<Vec<(Iri, bool)>>,
    /// Concepts whose labels are offered without demand (read on a constant
    /// or on a term that no central role atom binds; `labelAlways`).
    pub label_always: Vec<bool>,
    /// Reverse of `label_readers`: per role, the concepts it reads `(concept, x -> v)`.
    pub role_label_readers: std::collections::HashMap<Iri, Vec<(Iri, bool)>>,
    /// r-Succ is on only for the labels of individuals: the ontology alone
    /// does not enable it (`clause_enables_rsucc`), so central labels stay out
    /// of the r-Succ pool and the root-edge offers, as without r-Succ. The
    /// wire then lists no central reach concepts.
    pub rsucc_labels_only: bool,
}

impl Sig {
    pub fn concept(&mut self, name: &str) -> Iri {
        if let Some(&id) = self.concept_id.get(name) {
            return id;
        }
        let id = self.concept_names.len() as Iri;
        self.concept_names.push(name.to_string());
        self.concept_id.insert(name.to_string(), id);
        let internal = is_internal_concept(name);
        self.concept_internal.push(internal);
        self.concept_succ_trigger.push(false);
        self.concept_reach.push(is_reach_concept(name));
        self.nothing.push(false);
        id
    }
    pub fn role(&mut self, name: &str) -> Iri {
        if let Some(&id) = self.role_id.get(name) {
            return id;
        }
        let id = self.role_names.len() as Iri;
        self.role_names.push(name.to_string());
        self.role_id.insert(name.to_string(), id);
        self.forward_role_succ_trigger.push(false);
        self.backward_role_succ_trigger.push(false);
        id
    }
    #[inline]
    pub fn is_internal(&self, iri: Iri) -> bool {
        self.concept_internal
            .get(iri as usize)
            .copied()
            .unwrap_or(true)
    }
    /// `true` for every concept that must receive a classification query:
    /// every non-internal user concept plus private inert-role ABox
    /// satisfiability probes (`__km_abox_probe_*`). The probes remain
    /// `is_internal` so the orchestrator filters them out of public output,
    /// yet every CB worker must classify them so an unsatisfiable probe is
    /// reported as ABox inconsistency and model export gets a real witness.
    #[inline]
    pub fn is_query_concept(&self, iri: Iri) -> bool {
        !self.is_internal(iri)
            || self
                .concept_names
                .get(iri as usize)
                .is_some_and(|name| is_abox_probe_concept(name))
    }
    #[inline]
    pub fn is_reach(&self, iri: Iri) -> bool {
        self.concept_reach
            .get(iri as usize)
            .copied()
            .unwrap_or(false)
    }
    #[inline]
    pub fn is_nothing_concept(&self, iri: Iri) -> bool {
        self.nothing.get(iri as usize).copied().unwrap_or(false) || self.bottom == Some(iri)
    }
    #[inline]
    pub fn is_nothing_pred(&self, p: &Pred) -> bool {
        matches!(*p, Pred::Concept { iri, .. } if self.is_nothing_concept(iri))
    }
}

/// Concept names introduced by the frontend/normaliser as auxiliary
/// disjuncts, definers, nominal proxies, datatype abstractions, or
/// reachability markers are internal (not query concepts). Everything else is
/// a named class to be classified.
///
/// Only leading prefixes are tested — never split on `#` or `/`, because a
/// legal user IRI such as `<http://ex.org/a#a/__Foo>` or `<urn:a/__Bar>` has
/// internal short name `a/__Foo` / `a/__Bar`, which is a user class.
pub fn is_internal_concept(name: &str) -> bool {
    name.starts_with("__")
        || name.starts_with("Q_")
        || name.starts_with("_aux")
        || name.starts_with("aux_")
        || name.starts_with("def_")
}

/// `true` for the private per-individual satisfiability probes injected by
/// `frontend::inert_role_abox_probes` (`__km_abox_probe_N`). They remain
/// internal for public output filtering, while engine arms must classify them.
#[inline]
pub fn is_abox_probe_concept(name: &str) -> bool {
    name.starts_with("__km_abox_probe_")
}

/// `true` for the transitivity / role-chain *reachability* bookkeeping concepts
/// introduced by `preprocess` (`__trans__ROLE__C…`, `__chain__ROLE__C…`).  These
/// only ever appear in clause heads on the central variable, never as
/// existential fillers, so they are never a genuine "fresh hypothesis" on a
/// successor — see `Sig::concept_reach`.
pub fn is_reach_concept(name: &str) -> bool {
    name.starts_with("__trans__") || name.starts_with("__chain__")
}

// ----------------------------- triggers ------------------------------------

impl Pred {
    /// `true` iff this head predicate (with a function term) is a Succ trigger,
    /// i.e. it must be propagated to the successor context.
    ///
    /// We push every head predicate that mentions a function term and a central
    /// variable (concepts `C(f(x))` and roles `R(x,f(x))` / `R(f(x),x)` in
    /// either orientation).  Pushing the role edge in both orientations — rather
    /// than only when the role's trigger bit is set — is required so the
    /// successor learns its incoming edge and can discharge axioms such as
    /// `∃R.C ⊑ D` about its predecessor.  Over-pushing is sound (it only adds
    /// hypotheses to the successor).
    pub fn is_succ_trigger(&self, sig: &Sig) -> bool {
        match *self {
            // Reachability bookkeeping concepts (`__trans__`/`__chain__`): in the
            // PURE-FORWARD case `reach(f)` on a successor is a redundant push-back
            // of what `f`'s own context derives natively, so excluding it avoids
            // grown-core churn.  But under r-Succ (KM_RSUCC) the transitive+inverse
            // refutation derives `reach(f)` in the predecessor ONLY after the
            // round-trip (predecessor pushes its central `reach(x)` as a neighbour
            // fact → successor fires the transitivity clause across the inverse
            // back-edge → the conditioned conclusion returns via Pred → predecessor
            // derives `reach(f)`), and `f`'s own context cannot re-derive it
            // natively (it would need to read its predecessor's reach).  So with
            // rsucc the `reach(f)` push is the final, load-bearing step — pushing
            // it gives the successor `reach` about itself and fires the clash.
            Pred::Concept { iri, t } => is_function(t) && (sig.rsucc || !sig.is_reach(iri)),
            Pred::Role { s, t, .. } => {
                (is_central(s) && is_function(t))
                    || (is_central(t) && is_function(s))
                    // Grounded existentials (nominal calculus): the parent of
                    // an `f(o)` successor is the individual o, so role atoms
                    // `S(o, f(o))` / `S(f(o), o)` trigger Succ exactly like
                    // `S(x, f(x))` / `S(f(x), x)` do.
                    || (is_individual(s) && is_comp(t) && comp_parts(t).1 == s)
                    || (is_individual(t) && is_comp(s) && comp_parts(s).1 == t)
            }
        }
    }
    /// `true` iff this predicate is a Pred trigger (member of Pr).
    pub fn is_pred_trigger(&self, sig: &Sig) -> bool {
        match *self {
            Pred::Concept { t, .. } => is_pred_var(t),
            Pred::Role { iri, s, t } => {
                (is_central(s)
                    && is_pred_var(t)
                    && sig
                        .backward_role_succ_trigger
                        .get(iri as usize)
                        .copied()
                        .unwrap_or(false))
                    || (is_central(t)
                        && is_pred_var(s)
                        && sig
                            .forward_role_succ_trigger
                            .get(iri as usize)
                            .copied()
                            .unwrap_or(false))
            }
        }
    }
}

impl Lit {
    pub fn is_pred_trigger(&self, sig: &Sig) -> bool {
        match self {
            Lit::P(p) => p.is_pred_trigger(sig),
            _ => false,
        }
    }
}

// --------------------------- context ordering ------------------------------

/// The context literal ordering `lteq` (faithful port of
/// `ContextLiteralOrdering.lteq` in `clauses/package.scala`).
///
/// Returns `true` iff `o1 <= o2` in the (partial) context literal order.
/// `root` selects the root-context refinement (query concepts mutually
/// incomparable so that every entailed `A(x)` is retained).
pub fn lteq(o1: &Lit, o2: &Lit, root: bool, sig: &Sig) -> bool {
    use Lit::*;
    // Context regime, R2 for ground (in)equalities (docs/PER-CONTEXT-ORDERING.md
    // section 8): a ground equality or inequality `o ≈ o'` / `o ≉ o'` between
    // individuals is an interface atom of every context that announced `o` or
    // `o'` (R3), so it lies below another ground (in)equality only when both
    // are over the same two individuals, and below a ground atom only when it
    // shares an individual with that atom. Only removes comparisons.
    if ground_eqn_interface_order() {
        if let (Some(e1), Some(e2)) = (ground_eqn_pair(o1), ground_eqn_pair(o2)) {
            // Ranked R2 (docs/PER-CONTEXT-ORDERING.md section 11): an
            // (in)equality lies below one over another pair only when its
            // larger individual is at most the other's smaller one (term id
            // as the rank; `KM_R2_MIN_RANK`: its smaller individual at most
            // the other's smaller one). The diagnostic `KM_CONTEXT_PAIR_R2`
            // keeps only same-pair comparisons (the rule of 7c238e52).
            if e1 != e2 && !diag_flag(&DIAG_EQEQ, "KM_DIAG_EQEQ_OPEN") && (pair_r2() || if r2_min_rank() { e1.0 > e2.0 } else { e1.1 > e2.0 }) {
                return false;
            }
        }
    }
    match (o1, o2) {
        // Equations and inequations: the multiset extension of the term order
        // reading `s ≈ t` as {s, t} and `s ≉ t` as {s, s, t, t}
        // (arXiv:1805.01396, section 2; Bate et al. 2016). With the same
        // larger side `s`, every inequation lies above every equation; the
        // completeness proof (rewrite-system model) needs this. Sequoia's
        // lexicographic order put `s ≉ u` below `s ≈ t` for `u < t`
        // (docs/CB-ALGORITHM-PROOF.md section 4.10).
        (Eq { s: l1, t: r1 }, Eq { s: l2, t: r2 })
        | (Ineq { s: l1, t: r1 }, Ineq { s: l2, t: r2 }) => l1 < l2 || (l1 == l2 && r1 <= r2),
        (Eq { s: l1, .. }, Ineq { s: l2, .. }) => l1 <= l2,
        (Ineq { s: l1, .. }, Eq { s: l2, .. }) => l1 < l2,

        // equation vs predicate
        (eqn @ (Eq { .. } | Ineq { .. }), P(p)) => {
            let es = eqn_s(eqn);
            let le = match p {
                Pred::Concept { t, .. } => es <= *t,
                Pred::Role { s, t, .. } => es <= *s || es <= *t,
            };
            // Ranked R2 (section 11): an (in)equality may lie below a ground
            // atom when its individuals are at most an individual of the
            // atom. The term-major `le` above already implies it, so
            // only the diagnostic `KM_CONTEXT_PAIR_R2` (the rule of
            // 7c238e52: the two must share an individual) filters here.
            if le && pair_r2() && !diag_flag(&DIAG_EQATOM, "KM_DIAG_EQATOM_OPEN") && ground_eqn_interface_order() && is_ground_atom(p) {
                if let Some((a, b)) = ground_eqn_pair(eqn) {
                    let shares = match *p {
                        Pred::Concept { t, .. } => t == a || t == b,
                        Pred::Role { s, t, .. } => s == a || s == b || t == a || t == b,
                    };
                    if !shares {
                        return false;
                    }
                }
            }
            le
        }
        (P(p), eqn @ (Eq { .. } | Ineq { .. })) => {
            let es = eqn_s(eqn);
            let le = match p {
                Pred::Concept { t, .. } => !(es <= *t),
                Pred::Role { s, t, .. } => !(es <= *s || es <= *t),
            };
            // Context regime, R2 for equalities (docs/PER-CONTEXT-ORDERING.md):
            // R3 delivers a ground unit `o ≈ o'` to a context that announced
            // either individual, so no ground atom may lie below a ground
            // equality, or the unit stays trapped behind it (seed297_min:
            // `→ Q_0(a) ∨ b ≈ a` with `Q_0(a)` refutable). Only removes
            // comparisons.
            if le && ground_eqn_pair(eqn).is_some() && ground_interface_order() && is_ground_atom(p) {
                return false;
            }
            le
        }

        (P(p1), P(p2)) => pred_lteq(p1, p2, root, sig),
    }
}

/// `KM_ROOT_ONLY_INCOMP=1`: same-term concept incomparability only at root
/// contexts (cached once — the env cannot change mid-run).
fn root_only_incomp() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_ROOT_ONLY_INCOMP").is_some())
}

/// Whether the literal order depends on the root flag of the context
/// (`KM_ROOT_ONLY_INCOMP`; `KM_ROOT_ORDERED` is read by `root_ordered_mode`).
/// The exchange cut (`Engine::rsucc_covered`) needs the same order in the
/// ground context and its receivers.
pub(crate) fn root_dependent_order() -> bool {
    root_only_incomp()
}

/// `KM_ORDERED_ALL=1`: ordered resolution in EVERY context, root included.
/// Same-term concept literals are totally ordered by iri (Hyper fires only on
/// the ordering-maximal disjunct). Sequoia-style ordered-resolution experiment
/// targeting the live-disjunction blow-up class (10702, 9540, 1603, ...).
///
/// EMPIRICAL VERDICT (2026-06-13 A/B, jobs 6123/6125): INCOMPLETE, do NOT use
/// as a default. The naive total order STALLS the consequence readout — an
/// entailed unit `⊤ → B(x)` is lost when B is a non-maximal disjunct whose
/// maximal partner is unresolvable. Measured: recovers 12698/2313/5107 ST, but
/// 12698 miss=1, 5107 miss=5 (recovered-but-incomplete), and it regresses the
/// previously-passing 13383 (miss=1: `…WithoutChangingOfDimension ⊑ Unit`, both
/// named). Only 2313 was gold-complete. A complete ordered variant needs the
/// Sequoia residue / negative-literal-selection machinery (deep engine work +
/// full revalidation) — deferred. Flag kept gated/off as a documented artifact.
fn ordered_all() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_ORDERED_ALL").is_some())
}

/// `KM_SEQ_ORDER=1`: Sequoia-faithful literal ordering on same-term concepts.
/// The fix for the live-disjunction blow-up that `KM_ORDERED_ALL` got wrong.
///
/// `KM_ORDERED_ALL` totally ordered ALL same-term concepts by raw iri — named
/// included — which stalls the readout: an entailed unit `⊤ → B(x)` is hidden
/// when the named super B sits non-maximally behind a maximal sibling.  Sequoia
/// keys the order on NAMED vs AUXILIARY, not on raw iri:
///   * INTERNAL definers/disjuncts (`Sig::is_internal`: `Q_*`, `def_*`,
///     `__trans__*`, ...) are TOTALLY ordered (by iri) and sit ABOVE the named
///     concepts → Hyper fires only on the ordering-maximal definer = ordered
///     resolution (the `CompletenessOrdered` regime), which tames the
///     normaliser-introduced disjunction explosion.
///   * NAMED (query-classifiable) concepts stay MUTUALLY INCOMPARABLE at the
///     bottom → Hyper fires on every named disjunct (the `CompletenessProp`
///     unrestricted regime), so a forced named unit always surfaces and the
///     forward `⊤ → B(x)` readout stays complete.  This is exactly the shape of
///     Sequoia's `ContextLiteralOrdering` (query concepts incomparable + below;
///     everything else ordered above), which is published-complete for SROIQ
///     classification.  Unlike `KM_ORDERED_ALL` it never orders named concepts
///     against each other, so it does not regress 13383.  That argument does
///     not cover KM's nominal ground context: under `KM_NOMINALS` the plain
///     ordering is incomplete, and the router selects the context regime
///     (`SEQ_ORDER_CONTEXT`, `set_seq_order_auto`) instead.
/// Effective seq-order state. `2` = undecided (router has not run yet); `0` =
/// unordered, `1` = plain Sequoia, `3` = context regime (Sequoia + R2 + R3),
/// `4` = base context regime (unordered + R2 + R3), as decided by the
/// auto-router or an env override. Stored as a
/// process-global atomic so the parallel workers (set up after the router runs
/// in `Reasoner::saturate`) all observe the same value with a single relaxed
/// load in the `pred_lteq` hot path.
static SEQ_ORDER: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(2);

/// `SEQ_ORDER` value of the nominal-safe Sequoia regime (`KM_SEQ_ORDER=context`).
pub const SEQ_ORDER_CONTEXT: u8 = 3;

/// `SEQ_ORDER` value of the base context regime: the unordered same-term
/// concept order plus R2 and R3 (nominal mode where the Sequoia order is not
/// selected, and `KM_NO_SEQ_ORDER` in nominal mode).
pub const SEQ_ORDER_BASE_CONTEXT: u8 = 4;

/// Parse an explicit `KM_SEQ_ORDER` value: `context` selects the nominal-safe
/// regime, any other value the plain Sequoia ordering (diagnostic).
fn seq_order_env() -> Option<u8> {
    std::env::var_os("KM_SEQ_ORDER").map(|value| {
        if value == "context" {
            SEQ_ORDER_CONTEXT
        } else {
            1
        }
    })
}

/// Auto-route `KM_SEQ_ORDER`: enable the Sequoia definer ordering iff the
/// ontology has a disjunctive head containing an internal definer (the
/// `DISJ_INT >= 1` rule — the only onts that benefit; pure-Horn / named-only-
/// disjunction onts pay the `is_internal` overhead with no gain, so they route
/// off). Validated across the full ORE corpus (results/seqorder-routing-*.txt):
/// keeps all +6 recoveries and the meaningful speedups, avoids 27/28 slowdowns.
///
/// Nominal mode (`KM_NOMINALS`) always carries R2 and R3 of the context
/// regime (docs/PER-CONTEXT-ORDERING.md): `SEQ_ORDER_CONTEXT` (Sequoia + R2 +
/// R3) wherever the plain Sequoia ordering would be selected without
/// nominals, `SEQ_ORDER_BASE_CONTEXT` (unordered + R2 + R3) otherwise. The
/// nominal ground context delivers a ground clause only to contexts that
/// announced every individual it mentions, so its saturation must contain, for
/// every such interface, the clauses that a refutation in the receiving
/// context needs. Ordered resolution provides that when the interface atoms
/// are downward closed in the ground context's order
/// (`lean/ContextCalculus/CompletenessExchange.lean`,
/// `downward_server_complete`; the condition is necessary,
/// `ordered_server_interface_not_lower_counterexample`). Neither the plain
/// Sequoia order (seed 297) nor the unordered one (`p1`, `p2`, which compare
/// ground atoms of different individuals term-major) meets it. The rules: (1)
/// the Sequoia order, in state 3 only, on every literal with a variable or a
/// Skolem term; (2) when the ontology can give a context a ground interface
/// (`set_ground_interfaces`), no ground atom below a ground atom whose
/// individuals do not include its own, or below a ground equality; (3) a
/// derived ground equality `o ≈ o'` is delivered to a context that announced
/// either individual (`eq_announce`). The only nominal-mode exception is
/// `KM_CB_LEAN_REQUIRED`, which keeps the plain unordered state 0 that the
/// certification surface models, and which is known to miss `p1` and `p2`.
/// Env wins: `KM_SEQ_ORDER=1` forces the plain Sequoia ordering (a diagnostic,
/// incomplete under nominals), `KM_SEQ_ORDER=context` the context regime, and
/// `KM_NO_SEQ_ORDER` drops the Sequoia order (state 0 without nominals,
/// state 4 in nominal mode).
pub fn set_seq_order_auto(on: bool) {
    let nominal = std::env::var_os("KM_NOMINALS").is_some();
    // The CB certification surface models the unordered literal order and the
    // exact r-Pred guard (`CBSourceHyperClosure.predLe`,
    // `CBRootPredSendEnumeration`), not R2/R3, so a run that must publish a
    // Lean certificate keeps the plain unordered regime (state 0). That
    // configuration is known to miss the cross-individual probes `p1`/`p2`
    // (docs/PER-CONTEXT-ORDERING.md section 4).
    let certified = std::env::var_os("KM_CB_LEAN_REQUIRED").is_some();
    let eff = if let Some(forced) = seq_order_env() {
        forced
    } else if nominal && !certified {
        // Nominal mode always carries R2 and R3; the Sequoia same-term order
        // is added where it would be selected without nominals.
        if on && std::env::var_os("KM_NO_SEQ_ORDER").is_none() {
            SEQ_ORDER_CONTEXT
        } else {
            SEQ_ORDER_BASE_CONTEXT
        }
    } else if on && std::env::var_os("KM_NO_SEQ_ORDER").is_none() && !nominal {
        1
    } else {
        0
    };
    SEQ_ORDER.store(eff, std::sync::atomic::Ordering::Relaxed);
}

#[inline]
pub(crate) fn seq_order_state() -> u8 {
    match SEQ_ORDER.load(std::sync::atomic::Ordering::Relaxed) {
        2 => seq_order_env().unwrap_or(0),
        state => state,
    }
}

/// Sequoia same-term concept ordering active (plain or context regime).
fn seq_order() -> bool {
    matches!(seq_order_state(), 1 | SEQ_ORDER_CONTEXT)
}

/// R2 and R3 are in force (context or base context regime): a ground atom lies
/// below another ground atom only when its individuals are among the other's,
/// and derived ground equalities follow the announced-individual interface.
#[inline]
pub fn seq_order_context() -> bool {
    matches!(seq_order_state(), SEQ_ORDER_CONTEXT | SEQ_ORDER_BASE_CONTEXT)
}

/// Under the context regime, a ground equality `o ≈ o'` between individuals is
/// delivered by the ground context to a context that announced either
/// individual (docs/PER-CONTEXT-ORDERING.md). This is an instance of the
/// unguarded r-Pred of arXiv:1805.01396 (Table 3, `n = 0`), so it is sound.
#[inline]
pub fn eq_announce() -> bool {
    seq_order_context() && !context_flag_off(&CONTEXT_NO_R3, "KM_CONTEXT_NO_R3")
}

/// Whether some ontology clause with a variable or a Skolem term mentions an
/// individual (set by the reasoner with `set_seq_order_auto`). Without such a
/// clause no context other than the ground context ever holds a ground atom or
/// an individual-labelled edge to it, so the r-Pred guard never delivers a
/// ground clause and R2 has nothing to protect (docs/PER-CONTEXT-ORDERING.md
/// section 5). Conservative default: `true`.
static GROUND_INTERFACES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

/// Record whether the ontology can give a non-ground context a ground
/// interface (see `GROUND_INTERFACES`).
pub fn set_ground_interfaces(possible: bool) {
    GROUND_INTERFACES.store(possible, std::sync::atomic::Ordering::Relaxed);
}

/// R2 of the context regime is in force.
#[inline]
fn ground_interface_order() -> bool {
    seq_order_context()
        && GROUND_INTERFACES.load(std::sync::atomic::Ordering::Relaxed)
        && !context_flag_off(&CONTEXT_NO_R2, "KM_CONTEXT_NO_R2")
}

/// R3 for disjunctive ground (in)equalities (docs/PER-CONTEXT-ORDERING.md
/// section 8): the guard delivers every clause inside the announced
/// interface, where a ground (in)equality needs only one announced side
/// (`engine::in_announced_interface`). `KM_CONTEXT_UNIT_R3` restores the
/// v1.5.4 rule (units `→ o ≈ o'` only), a diagnostic that is known to miss
/// `tests/fixtures/nominal_seq_order/r3_*`.
#[inline]
pub fn eq_closure_announce() -> bool {
    eq_announce() && !context_flag_off(&CONTEXT_UNIT_R3, "KM_CONTEXT_UNIT_R3")
}

/// R2 for ground (in)equalities below other ground literals (section 8).
/// `KM_CONTEXT_NO_EQ_R2` restores the v1.5.4 comparisons, a diagnostic.
#[inline]
fn ground_eqn_interface_order() -> bool {
    ground_interface_order() && !context_flag_off(&CONTEXT_NO_EQ_R2, "KM_CONTEXT_NO_EQ_R2")
}

/// Diagnostic `KM_CONTEXT_NO_GUARD`: the ground context delivers every ground
/// clause whose body its receiver discharged to every context with an
/// individual-labelled edge, whatever individuals the clause mentions (the
/// paper's r-Pred with `n = 0`, without KM's announced-individual guard).
/// Sound; used to tell guard losses from other incompleteness
/// (docs/PER-CONTEXT-ORDERING.md section 8.5). Not for production: the guard
/// exists because unguarded delivery livelocks on ABox-heavy inputs.
#[inline]
pub fn ground_guard_off() -> bool {
    context_flag_off(&CONTEXT_NO_GUARD, "KM_CONTEXT_NO_GUARD")
}

/// Diagnostic `KM_CONTEXT_PAIR_R2`: R2 for ground (in)equalities and R3 as
/// committed in 7c238e52 (an equality lies below another only over the same
/// pair, below a ground atom only when it shares an individual with it, and
/// the guard admits it when one side is announced). Default off: the ranked
/// R2 and the ranked guard of docs/PER-CONTEXT-ORDERING.md section 11 apply.
#[inline]
pub fn pair_r2() -> bool {
    context_flag_off(&CONTEXT_PAIR_R2, "KM_CONTEXT_PAIR_R2")
}

static CONTEXT_PAIR_R2: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static DIAG_EQEQ: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static DIAG_EQATOM: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
/// Cost-attribution diagnostics (incomplete, never for answers).
fn diag_flag(cell: &std::sync::OnceLock<bool>, name: &str) -> bool {
    context_flag_off(cell, name)
}

/// Diagnostic `KM_R2_MIN_RANK`: the min-rank variant of the ranked R2 (an
/// (in)equality lies below one over another pair when its smaller individual
/// is at most the other's smaller one; the guard admits an (in)equality whose
/// smaller individual is at most the receiver's bound).
#[inline]
pub fn r2_min_rank() -> bool {
    context_flag_off(&CONTEXT_R2_MIN_RANK, "KM_R2_MIN_RANK")
}

static CONTEXT_R2_MIN_RANK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static CONTEXT_NO_GUARD: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static CONTEXT_UNIT_R3: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static CONTEXT_NO_EQ_R2: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static CONTEXT_NO_R2: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
static CONTEXT_NO_R3: std::sync::OnceLock<bool> = std::sync::OnceLock::new();

/// Diagnostic switches that disable one rule of the context regime
/// (`KM_CONTEXT_NO_R2`, `KM_CONTEXT_NO_R3`); read once per process.
#[inline]
fn context_flag_off(cell: &std::sync::OnceLock<bool>, name: &str) -> bool {
    *cell.get_or_init(|| std::env::var_os(name).is_some())
}

/// The unordered pair of individuals of a ground equality or inequality
/// between individuals (named or additional nominals), smaller id first.
#[inline]
fn ground_eqn_pair(l: &Lit) -> Option<(Term, Term)> {
    match *l {
        Lit::Eq { s, t } | Lit::Ineq { s, t } if is_individual(s) && is_individual(t) => {
            Some(if s <= t { (s, t) } else { (t, s) })
        }
        _ => None,
    }
}

/// A ground atom: every argument is a named individual (or additional nominal).
#[inline]
fn is_ground_atom(p: &Pred) -> bool {
    match *p {
        Pred::Concept { t, .. } => is_individual(t),
        Pred::Role { s, t, .. } => is_individual(s) && is_individual(t),
    }
}

/// Exact same-term concept-order regime consumed by `pred_lteq`. This is
/// exposed only for the proof-carrying terminal snapshot; it does not alter
/// ordering decisions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConceptOrderMode {
    Incomparable,
    Sequoia,
    Total,
    InternalTotal,
}

impl ConceptOrderMode {
    pub(crate) fn wire_name(self) -> &'static str {
        match self {
            Self::Incomparable => "incomparable",
            Self::Sequoia => "sequoia",
            Self::Total => "total",
            Self::InternalTotal => "internalTotal",
        }
    }
}

/// Read back the effective branch of `pred_lteq` for one ordering domain.
/// The result is observational metadata for Lean certificate generation.
pub(crate) fn concept_order_mode(root: bool) -> ConceptOrderMode {
    let root_mode = root_ordered_mode();
    if root_mode == 2 || (root_mode == 1 && root) {
        ConceptOrderMode::InternalTotal
    } else if ordered_all() || branch_ordered() {
        ConceptOrderMode::Total
    } else if seq_order() {
        ConceptOrderMode::Sequoia
    } else if root || !root_only_incomp() {
        ConceptOrderMode::Incomparable
    } else {
        ConceptOrderMode::Total
    }
}

thread_local! {
    /// Direction B (docs/DISJUNCTION-SPLITTING.md): when set, same-term concepts
    /// are TOTALLY ordered (an ordered-resolution, tame, terminating closure).
    /// The splitting driver (reasoner.rs) turns this ON while saturating a branch
    /// — the residual fact-disjunctions then become split points, and the driver
    /// recovers what the total order hides by branching on them — and turns it
    /// OFF for the complete-ordering FALLBACK run (a query whose closure carries
    /// a disjunction the propositional-on-x driver cannot split). Ordered
    /// resolution alone is incomplete (the `KM_ORDERED_ALL` verdict); ordered +
    /// splitting is complete (the split is exhaustive case analysis), and the
    /// fallback must therefore use the unordered (complete) regime — hence the
    /// per-run thread-local rather than a process-global flag.
    static BRANCH_ORDERED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Set the Direction-B branch-ordered mode for the current thread (the
/// splitting driver toggles this around branch vs fallback runs).
pub fn set_branch_ordered(b: bool) {
    BRANCH_ORDERED.with(|c| c.set(b));
}

thread_local! {
    /// Direction A (docs/ROOT-ORDERED-RESOLUTION.md): `KM_ROOT_ORDERED` mode for
    /// the current thread. `0` = off (default; the complete incomparable
    /// regime). `1` = same-term concept literals TOTALLY ordered in ROOT
    /// contexts (internal definers above named concepts, iri tie-break within
    /// each block); non-root contexts unchanged. `2` = the same total order in
    /// EVERY context (the old `KM_ORDERED_ALL` regime). The total order alone
    /// is refutationally complete but loses the direct `⊤ → B(x)` subsumption
    /// readout (the KM_ORDERED_ALL verdict above); the driver in reasoner.rs
    /// restores readout completeness with the complement-guard refutation
    /// residue readout (`Engine::ordered_residue_repair`). Thread-local like
    /// `BRANCH_ORDERED`: the gated driver is single-threaded, and tests can
    /// toggle it without cross-test env races.
    static ROOT_ORDERED: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}

/// Set the `KM_ROOT_ORDERED` mode for the current thread (0 = off, 1 = root
/// contexts, 2 = all contexts). Called by the reasoner driver and tests.
pub fn set_root_ordered(mode: u8) {
    ROOT_ORDERED.with(|c| c.set(mode));
}

/// Current thread's `KM_ROOT_ORDERED` mode (see `ROOT_ORDERED`).
#[inline]
pub fn root_ordered_mode() -> u8 {
    ROOT_ORDERED.with(|c| c.get())
}

/// `true` while the Direction-B splitting driver is saturating a branch (the
/// tame ordered regime + unit-propagation resolvent suppression). Read by the
/// engine's Hyper builder as well as the ordering.
#[inline]
pub fn branch_ordered() -> bool {
    BRANCH_ORDERED.with(|c| c.get())
}

#[inline]
fn eqn_s(l: &Lit) -> Term {
    match *l {
        Lit::Eq { s, .. } | Lit::Ineq { s, .. } => s,
        _ => unreachable!(),
    }
}

fn pred_lteq(p1: &Pred, p2: &Pred, root: bool, sig: &Sig) -> bool {
    let le = pred_lteq_base(p1, p2, root, sig);
    // Context regime (docs/PER-CONTEXT-ORDERING.md, R2): a ground atom may lie
    // below another ground atom only if its individuals are among the other's.
    // A context's announced-individual interface (the ground atoms over
    // individuals it announced) is then downward closed, hence a lower set of
    // some linear extension of the ground context's order. The filter only
    // removes comparisons, so it weakens the order; ground atoms over the same
    // individuals keep the Sequoia order, and every literal with a variable or
    // a Skolem term keeps its comparisons.
    if le
        && p1 != p2
        && ground_interface_order()
        && is_ground_atom(p1)
        && is_ground_atom(p2)
        && !ground_individuals_within(p1, p2)
    {
        return false;
    }
    le
}

/// The individuals of ground atom `a` are among those of ground atom `b`.
#[inline]
fn ground_individuals_within(a: &Pred, b: &Pred) -> bool {
    let within = |o: Term| match *b {
        Pred::Concept { t, .. } => o == t,
        Pred::Role { s, t, .. } => o == s || o == t,
    };
    match *a {
        Pred::Concept { t, .. } => within(t),
        Pred::Role { s, t, .. } => within(s) && within(t),
    }
}

/// `KM_PR_ORDER_TRIGGERS_ONLY=1` (diagnostic, the order before 2026-11-28):
/// only predecessor triggers lie at the bottom of the literal order, so a
/// role atom `R(x,y)` / `R(y,x)` that no ontology body reads backwards ranks
/// with the atoms over `x`, above the concepts over `x`.
fn pr_order_triggers_only() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_PR_ORDER_TRIGGERS_ONLY").is_some())
}

/// The bottom of the context literal order: every atom over the predecessor
/// variable `y` (concepts `B(y)` and role atoms `R(x,y)`, `R(y,x)`), whether
/// or not some ontology body reads it (`Pred::is_pred_trigger`).  The
/// completeness proof with equality needs every atom over `y` below every
/// atom over `x` (docs/CB-ALGORITHM-PROOF.md section 5, item 9; Lean
/// `EqPred.OrdOK.pp`, `EqRust.engLt`): with functional roles a context
/// derives clauses such as `D(x) ∧ T(x,y) → C(x) ∨ R(x,y)` for a role `R`
/// read only forwards, and with `R(x,y)` above `C(x)` no rank meeting the
/// proof's order conditions extends the engine's order.
#[inline]
pub fn is_pred_bottom(p: &Pred, sig: &Sig) -> bool {
    if pr_order_triggers_only() {
        return p.is_pred_trigger(sig);
    }
    match *p {
        Pred::Concept { t, .. } => is_pred_var(t),
        Pred::Role { s, t, .. } => {
            (is_central(s) && is_pred_var(t)) || (is_central(t) && is_pred_var(s))
        }
    }
}

fn pred_lteq_base(p1: &Pred, p2: &Pred, root: bool, sig: &Sig) -> bool {
    // Atoms over the predecessor variable: the bottom of the order.
    let p1pt = is_pred_bottom(p1, sig);
    let p2pt = is_pred_bottom(p2, sig);
    if p2pt {
        return p1 == p2;
    }
    if p1pt && !p2pt {
        return true;
    }
    // Concept literals on the SAME term are mutually incomparable: each is a
    // maximal head literal, so Hyper fires on EVERY disjunct of a head
    // disjunction.  This is required for completeness of disjunctive case
    // analysis -- e.g. {C⊔D, C⊑E, D⊑E} ⊢ E needs both C and D resolved, and a
    // total tie-break (by iri, or internal-definer-low) would leave the
    // non-maximal disjunct stuck, losing the inference (probe: A⊑∃R.(C⊔D),
    // C⊑E, D⊑E, ∃R.E⊑G ⊬ A⊑G).  The Lean completeness proof models Hyper as
    // resolution on an arbitrary atom (`CompletenessProp.lean`), so resolving
    // on every same-term disjunct -- named or internal definer -- is exactly
    // what the proof certifies.  This generalises the old root-only query-concept
    // refinement to every context and every concept.
    //
    // KM_ROOT_ONLY_INCOMP (EXPERIMENT, default off): scope the
    // incomparability to ROOT contexts (Sequoia's shape) and totally order
    // same-term concepts elsewhere (iri tie-break) — ordered resolution in
    // successor contexts.  The unit extraction roots need stays intact;
    // successors push per-disjunct CONDITIONAL clauses back (the residues
    // expose the next-max disjunct for the following resolution step), so the
    // disjunct-by-disjunct consumption chain replaces the all-disjunct
    // case split there.  Validation: probe + corpus A/B before any default.
    if let (Pred::Concept { iri: i1, t: t1 }, Pred::Concept { iri: i2, t: t2 }) = (p1, p2) {
        if t1 == t2 {
            // KM_ROOT_ORDERED (Direction A, docs/ROOT-ORDERED-RESOLUTION.md):
            // total order on same-term concepts in root contexts (mode 1) or
            // everywhere (mode 2) — internal definers above named, iri
            // tie-break within each block. The driver pairs this with the
            // complement-guard refutation readout, which restores the
            // subsumption completeness that a bare total order loses.
            let rom = root_ordered_mode();
            if rom == 2 || (rom == 1 && root) {
                let in1 = sig.is_internal(*i1);
                let in2 = sig.is_internal(*i2);
                return match (in1, in2) {
                    (true, true) | (false, false) => i1 <= i2,
                    (false, true) => true,  // named ≤ internal
                    (true, false) => false, // internal not ≤ named
                };
            }
            // KM_ORDERED_ALL: total order among same-term concepts in EVERY
            // context (root included) — ordered resolution everywhere.
            // Direction B branches use the same total order (per-thread,
            // BRANCH_ORDERED) to keep each branch's closure tame; the splitting
            // driver restores completeness.
            if ordered_all() || branch_ordered() {
                return i1 <= i2;
            }
            // KM_SEQ_ORDER: Sequoia-faithful — internal definers totally
            // ordered ABOVE named concepts; named concepts incomparable at the
            // bottom.  Keys on is_internal (named vs auxiliary), not on root.
            if seq_order() {
                let in1 = sig.is_internal(*i1);
                let in2 = sig.is_internal(*i2);
                return match (in1, in2) {
                    (true, true) => i1 <= i2,   // ordered resolution on definers
                    (false, false) => i1 == i2, // incomparable named (complete readout)
                    (false, true) => true,      // named ≤ internal (named at bottom)
                    (true, false) => false,     // internal not ≤ named
                };
            }
            if root || !root_only_incomp() {
                return i1 == i2;
            }
            return i1 <= i2;
        }
        // Different terms: term-major (a literal on the larger term is larger,
        // so it is kept by max-head selection and drives Succ).
        return t1 < t2;
    }
    // Term-major across the remaining (role / mixed) cases.  Comparing roles by
    // their source term alone (rather than max(s,t)) broke this for
    // role-vs-concept and role-vs-role (audit M1).
    let m1 = p1.max_term();
    let m2 = p2.max_term();
    if m1 != m2 {
        return m1 < m2;
    }
    match (p1, p2) {
        (
            Pred::Role {
                iri: i1,
                s: s1,
                t: t1,
            },
            Pred::Role {
                iri: i2,
                s: s2,
                t: t2,
            },
        ) => s1 < s2 || (s1 == s2 && (t1 < t2 || (t1 == t2 && i1 <= i2))),
        // Same-term concept pairs handled above; unreachable here.
        (Pred::Concept { iri: i1, .. }, Pred::Concept { iri: i2, .. }) => i1 <= i2,
        (Pred::Role { .. }, Pred::Concept { .. }) => false,
        (Pred::Concept { .. }, Pred::Role { .. }) => true,
    }
}

#[cfg(test)]
mod equation_order_tests {
    use super::*;

    /// The literal order on (in)equations is the multiset extension of the
    /// term order with `s ≉ t` read as {s, s, t, t}: with the same larger
    /// side, an inequation lies above every equation, also one with a
    /// larger smaller side (docs/CB-ALGORITHM-PROOF.md section 4.10).
    #[test]
    fn inequation_above_equations_with_the_same_larger_side() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let (s, t, u) = (fterm(3), fterm(2), Y);
        let lt = |a: &Lit, b: &Lit| lteq(a, b, false, &sig) && !lteq(b, a, false, &sig);
        // s ≈ t < s ≉ u although u < t (the lexicographic order had the reverse).
        assert!(lt(&Lit::eq(s, t), &Lit::ineq(s, u)));
        assert!(lt(&Lit::eq(s, u), &Lit::eq(s, t)));
        assert!(lt(&Lit::ineq(s, u), &Lit::ineq(s, t)));
        assert!(lt(&Lit::eq(s, t), &Lit::ineq(s, t)));
        // A smaller larger side is below regardless of kind.
        assert!(lt(&Lit::ineq(t, u), &Lit::eq(s, u)));
        assert!(lt(&Lit::eq(t, u), &Lit::ineq(s, u)));
    }
}

#[cfg(test)]
mod pred_bottom_order_tests {
    use super::*;

    /// Every atom over the predecessor variable lies below every atom over
    /// `x`, also a role atom that no ontology body reads backwards (no
    /// predecessor trigger): the clause `D(x) ∧ T(x,y) → C(x) ∨ R(x,y)`,
    /// which a functional super-role `T` of `R` produces, has `C(x)` maximal
    /// (docs/CB-ALGORITHM-PROOF.md section 5, item 9).
    #[test]
    fn non_trigger_role_over_y_below_concepts_over_x() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let c = sig.concept("C");
        let r = sig.role("R");
        assert!(!sig.backward_role_succ_trigger[r as usize]);
        assert!(!sig.forward_role_succ_trigger[r as usize]);
        let cx = Lit::P(Pred::Concept { iri: c, t: X });
        let rxy = Lit::P(Pred::Role { iri: r, s: X, t: Y });
        let ryx = Lit::P(Pred::Role { iri: r, s: Y, t: X });
        assert!(!rxy.is_pred_trigger(&sig) && !ryx.is_pred_trigger(&sig));
        for root in [false, true] {
            for atom in [rxy, ryx] {
                assert!(lteq(&atom, &cx, root, &sig));
                assert!(!lteq(&cx, &atom, root, &sig));
            }
            // Atoms over `y` stay mutually incomparable.
            assert!(!lteq(&rxy, &ryx, root, &sig) && !lteq(&ryx, &rxy, root, &sig));
        }
    }
}

#[cfg(test)]
mod term_encoding_tests {
    use super::*;

    #[test]
    fn unsigned_layout_preserves_sequoia_order_and_ore_15846_capacity() {
        let _test_env = crate::test_env::read();
        assert_eq!(std::mem::size_of::<Term>(), 4);
        assert!(zvar(2) < zvar(1));
        assert!(zvar(1) < Y && Y < X);

        let o = ind_term(129_647);
        let f = fterm(20_932);
        let fo = comp_term(f, o);
        assert!(X < o && o < f && f < fo);
        assert_eq!(ind_id(o), 129_647);
        assert_eq!(comp_parts(fo), (f, o));

        // The default owner-major split (15-bit function field) uses the
        // final u32 value exactly; arithmetic must neither wrap nor leave an
        // accidental gap.
        assert_eq!(comp_term(fterm(32_767), ind_term(130_943)), Term::MAX);
        assert_eq!(comp_individual_capacity(COMP_FN_BITS), 130_944);
    }

    /// Skolem terms are ordered by their individual first (s42 run d310:
    /// with `o4` merged into `o3`, `f4(o3)` must lie below `f2(o4)`).
    #[test]
    fn composite_terms_are_owner_major() {
        let _test_env = crate::test_env::read();
        let f4o3 = comp_term(fterm(4), ind_term(3));
        let f2o4 = comp_term(fterm(2), ind_term(4));
        let f2o3 = comp_term(fterm(2), ind_term(3));
        assert!(f2o3 < f4o3 && f4o3 < f2o4);
        assert_eq!(comp_parts(f2o4), (fterm(2), ind_term(4)));
    }

    #[test]
    fn adaptive_composite_layout_covers_both_ore_extremes() {
        let _test_env = crate::test_env::read();
        assert_eq!(choose_comp_fn_bits(20_932, 129_647), Some(15));
        assert_eq!(choose_comp_fn_bits(130_303, 18_055), Some(17));
        assert_eq!(choose_comp_fn_bits(1 << 20, 1 << 20), None);
        assert_eq!(choose_comp_fn_bits_unknown_functions(129_647), Some(15));
        assert_eq!(choose_comp_fn_bits_unknown_functions(18_055), Some(17));
    }

    #[test]
    fn internal_and_reach_predicates_never_misclassify_user_iris_with_slashes() {
        let _test_env = crate::test_env::read();
        for internal in [
            "__dt__integer",
            "__dt__val__\"1/3\"^^owl:rational",
            "__dt__c__DatatypeRestriction(<http://www.w3.org/2002/07/owl#real> xsd:minInclusive \"0\"^^xsd:integer)",
            "__nom__a/ind",
            "__trans__a/r__b/C",
            "__chain__a/r__b/C",
            "Q_0",
            "Q_fn_r",
            "_aux1",
            "aux_1",
            "def_1",
        ] {
            assert!(is_internal_concept(internal), "{internal} should be internal");
        }
        assert!(is_reach_concept("__trans__a/r__b/C"));
        assert!(is_reach_concept("__chain__a/r__b/C"));

        for user in [
            "a/__Foo",
            "a/__dt__Bar",
            "a/__Unsat",
            "a/__UrnUnder",
            "a/def_1",
            "a/aux_1",
            "a/_aux1",
            "a/Q_1",
            "a/__trans__r__C",
            "http://ex.org/a5#__Foo",
            "http://ex.org/__path/Foo",
            "km_src___Foo",
            "Foo__Bar",
        ] {
            assert!(!is_internal_concept(user), "{user} must remain a user class");
            assert!(!is_reach_concept(user), "{user} must not be a reach concept");
        }
    }
}
