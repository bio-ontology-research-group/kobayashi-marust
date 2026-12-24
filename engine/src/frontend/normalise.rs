//! Structural transformation: SROIQ axioms -> DL-clauses.
//!
//! Direct port of `moose.sroiq.normalisation`: `nnf`, the `_Clausifier`
//! (`mark_polarity` / `fresh` / `_nominal_name` / `_resolve_role` / `q` /
//! `_define` / `subclass_clauses`), and the `normalise` driver.
//!
//! Fresh-name spellings (`Q_<n>`, `f_<q>`, ...) need not byte-match Python: the
//! validation gate is `dump_clauses.canon`, which renames every internal symbol
//! under a global bijection. What MUST match is the *structure* and the
//! *sharing*: structurally equal subconcepts share one `Q`, and a `∀R.D` gets
//! its introduction clauses iff it occurs at negative polarity. The reification
//! cache and `needs_forall_intro` set are keyed on structural concept equality,
//! exactly like Python's frozen dataclasses.

use std::borrow::Cow;
// Membership/lookup tables; iteration order is per-process random as before.
type HashMap<K, V> = crate::fxhash::FxHashMap<K, V>;

use super::clauses::{clause, constraint, fact, var_x, var_y, Atom, DLClause, Term};
use super::syntax::{mk_and, mk_or, Axiom, Concept, Ontology, Role};
use crate::fxhash::{FxHashMap, FxHashSet};
use crate::json_io::DefinerKind;

/// Side-channel hooks (nominal -> individual, role inverses). We only need the
/// fields that affect the emitted clause set / nominal preprocessing.
#[derive(Default)]
pub struct GroundHooks {
    /// `KM_ELFRONT_SRC`: the definer map `Q_i ≡ C` for the per-run EL
    /// frontend check (`super::el_front`); empty otherwise.
    pub el_front_definers: Vec<(String, Concept)>,
    /// Map `__nom__a -> a`. Order-insensitive; consumed by nominal preprocessing.
    pub nominal_to_individual: HashMap<String, String>,
    /// Exact proxy mapping for named individuals seen only in source ABox
    /// axioms.  Kept separate from `nominal_to_individual`: ordinary nominal
    /// preprocessing must remain byte-identical, while the typed native-ABox
    /// channel still needs an authoritative collision-safe proxy name.
    pub abox_nominal_to_individual: HashMap<String, String>,
    /// `(R, __inv__R)` / `(R, S)` inverse pairs. Each registered pair also gets
    /// the bridging clauses `R(x,y) -> S(y,x)` and `S(x,y) -> R(y,x)` emitted
    /// (see `link_inverse`), which carry the inverse-role semantics to the
    /// engine; this Vec additionally records the pairs for diagnostics.
    pub role_inverses: Vec<(String, String)>,
    /// Roles declared `SymmetricObjectProperty(R)`. Each also gets the
    /// self-bridge clause `R(x,y) -> R(y,x)` emitted; this Vec records the role
    /// names so the frontend can recognise an inert symmetric role (one whose
    /// reverse edges feed no concept) and route the ontology to the EL fast
    /// path instead of the CB engine.
    pub symmetric_roles: Vec<String>,
    /// KM_HT_CARD: first-class qualified number restrictions captured during
    /// clausification (`define`). Empty unless the frontend `KM_HT_CARD` flag is
    /// set, so the default clause/meta output is byte-identical. Consumed by
    /// cb_to_ht to install the Konclude `≥n`/`≤n` rules in place of the clausal
    /// `⋁ Eq` pigeonhole.
    pub cardinalities: Vec<crate::json_io::CardMeta>,
    /// Fresh-concept provenance for triggered GCI absorption. Empty unless
    /// `KM_TRIGGER_ABSORB` is enabled, preserving the default JSON contract.
    pub definers: Vec<crate::json_io::DefinerMeta>,
    /// Normalized source TBox consumed by Konclude-style pre-clausal
    /// absorption or symbolic-cardinality source binding. Empty unless trigger
    /// absorption or native-only cardinality normalization is active.
    pub source_axioms: Vec<crate::json_io::SourceAxiomMeta>,
    /// True iff `source_axioms` captured the complete normalized `ontology.tbox()`
    /// partition (even when `ontology.tbox()` is legitimately empty, e.g. pure
    /// ABox + RBox + DL-safe rules). Distinguishes an empty TBox parsed under
    /// `KM_TRIGGER_ABSORB=1` from a non-trigger-absorb parse whose TBox axioms
    /// live only in `clauses`.
    pub source_axioms_complete: bool,
}

impl GroundHooks {
    /// Check symbolic bounds against structural definer provenance. This is
    /// only the metadata correspondence check, not a publication certificate.
    pub fn native_cardinalities_match_provenance(&self) -> bool {
        let mut definitions = HashMap::default();
        for definition in &self.definers {
            if definitions.insert(definition.marker.as_str(), definition).is_some() {
                return false;
            }
        }
        // Validate constructor shape and require a finite, acyclic expression
        // graph. Unknown operands may be atomic source names; defined operands
        // must terminate rather than referring to themselves through a cycle.
        let mut pending = HashMap::default();
        let mut dependents: HashMap<&str, Vec<&str>> = HashMap::default();
        for definition in &self.definers {
            let arity = definition.operands.len();
            let role = definition.role.as_deref().is_some_and(|r| !r.is_empty());
            let shape = match definition.kind {
                DefinerKind::Top | DefinerKind::Bottom => arity == 0 && definition.role.is_none() && definition.n.is_none(),
                DefinerKind::Not => arity == 1 && definition.role.is_none() && definition.n.is_none(),
                DefinerKind::And | DefinerKind::Or => arity >= 2 && definition.role.is_none() && definition.n.is_none(),
                DefinerKind::Exists | DefinerKind::Forall => arity == 1 && role && definition.n.is_none(),
                DefinerKind::SelfRestriction | DefinerKind::NotSelf => arity == 0 && role && definition.n.is_none(),
                DefinerKind::AtLeast | DefinerKind::AtMost => arity == 1 && role && definition.n.is_some_and(|n| n >= 0),
            };
            if !shape || definition.marker.is_empty() || definition.operands.iter().any(String::is_empty) { return false; }
            let mut count = 0;
            for operand in &definition.operands {
                if definitions.contains_key(operand.as_str()) {
                    count += 1;
                    dependents.entry(operand.as_str()).or_default().push(definition.marker.as_str());
                }
            }
            pending.insert(definition.marker.as_str(), count);
        }
        let mut ready: Vec<_> = pending.iter().filter_map(|(&name, &count)| (count == 0).then_some(name)).collect();
        let mut visited = 0;
        while let Some(name) = ready.pop() {
            visited += 1;
            for dependent in dependents.get(name).into_iter().flatten() {
                let count = pending.get_mut(dependent).expect("definer indexed above");
                *count -= 1;
                if *count == 0 { ready.push(*dependent); }
            }
        }
        if visited != definitions.len() { return false; }
        let mut bounds = HashMap::default();
        for bound in &self.cardinalities {
            if bounds.insert(bound.marker.as_str(), bound).is_some() {
                return false;
            }
        }
        fn direct_matches(bound: &crate::json_io::CardMeta, definition: &crate::json_io::DefinerMeta) -> bool {
            definition.kind == if bound.min { DefinerKind::AtLeast } else { DefinerKind::AtMost }
                && definition.n == Some(i64::from(bound.n))
                && definition.role.as_deref() == Some(bound.role.as_str())
                && definition.operands == [bound.filler.clone()]
        }
        for bound in &self.cardinalities {
            let Some(definition) = definitions.get(bound.marker.as_str()) else { return false; };
            if direct_matches(bound, definition) { continue; }
            if definition.kind != DefinerKind::Not || definition.operands.len() != 1
                || definition.role.is_some() || definition.n.is_some() { return false; }
            let parent = definition.operands[0].as_str();
            let (Some(parent_bound), Some(parent_definition)) = (bounds.get(parent), definitions.get(parent))
                else { return false; };
            if !direct_matches(parent_bound, parent_definition) { return false; }
            let expected = if parent_bound.min { parent_bound.n.checked_sub(1) }
                else { parent_bound.n.checked_add(1) };
            if expected != Some(bound.n) || bound.min == parent_bound.min
                || bound.role != parent_bound.role || bound.filler != parent_bound.filler { return false; }
        }
        // Every original restriction must be represented, even if unused by
        // the polarity-specific complement-recognition clauses.
        self.definers.iter().filter(|d| matches!(d.kind, DefinerKind::AtLeast | DefinerKind::AtMost))
            .all(|d| bounds.get(d.marker.as_str()).is_some_and(|b| direct_matches(b, d)))
            && !bounds.is_empty()
    }
}

// ---------------------------------------------------------------------------
// NNF (port of `nnf`)
// ---------------------------------------------------------------------------

pub fn nnf(c: &Concept) -> Concept {
    match c {
        Concept::Name(_) | Concept::Top | Concept::Bottom | Concept::Nominal(_) => c.clone(),
        Concept::Not(b) => nnf_not(b),
        Concept::And(cs) => mk_and(cs.iter().map(nnf)),
        Concept::Or(cs) => mk_or(cs.iter().map(nnf)),
        Concept::Exists(r, f) => Concept::Exists(r.clone(), Box::new(nnf(f))),
        Concept::Forall(r, f) => Concept::Forall(r.clone(), Box::new(nnf(f))),
        Concept::AtLeast(n, r, f) => Concept::AtLeast(*n, r.clone(), Box::new(nnf(f))),
        Concept::AtMost(n, r, f) => Concept::AtMost(*n, r.clone(), Box::new(nnf(f))),
        Concept::HasSelf(_) => c.clone(),
    }
}

/// Whether `nnf(c)` returns a concept structurally equal to `c`.
///
/// This is decided syntactically, mirroring the constructors `nnf` and
/// `mk_and`/`mk_or` apply: leaves are fixed; a negation is fixed only over a
/// name, nominal, or self restriction (every other operand is pushed
/// through); a conjunction or disjunction is fixed when it has at least two
/// operands, none of which is the absorbing or neutral constant or a nested
/// operator of the same kind, and all of which are fixed themselves; a
/// restriction is fixed when its filler is. Concepts built by the parser
/// through `mk_and`/`mk_or` satisfy every set condition by construction, so
/// negation-free source axioms (every EL ontology) take the copy-free path.
fn nnf_fixed(c: &Concept) -> bool {
    match c {
        Concept::Name(_)
        | Concept::Top
        | Concept::Bottom
        | Concept::Nominal(_)
        | Concept::HasSelf(_) => true,
        Concept::Not(inner) => matches!(
            inner.as_ref(),
            Concept::Name(_) | Concept::Nominal(_) | Concept::HasSelf(_)
        ),
        Concept::And(cs) => {
            cs.len() >= 2
                && cs.iter().all(|d| {
                    !matches!(d, Concept::Top | Concept::Bottom | Concept::And(_)) && nnf_fixed(d)
                })
        }
        Concept::Or(cs) => {
            cs.len() >= 2
                && cs.iter().all(|d| {
                    !matches!(d, Concept::Top | Concept::Bottom | Concept::Or(_)) && nnf_fixed(d)
                })
        }
        Concept::Exists(_, f)
        | Concept::Forall(_, f)
        | Concept::AtLeast(_, _, f)
        | Concept::AtMost(_, _, f) => nnf_fixed(f),
    }
}

/// `nnf` without the deep copy when the input already is its own negation
/// normal form. The value is always equal to `nnf(c)`; only the ownership
/// differs, so every consumer sees the identical concept.
pub fn nnf_cow(c: &Concept) -> Cow<'_, Concept> {
    if nnf_fixed(c) {
        Cow::Borrowed(c)
    } else {
        Cow::Owned(nnf(c))
    }
}

fn nnf_not(b: &Concept) -> Concept {
    match b {
        Concept::Top => Concept::Bottom,
        Concept::Bottom => Concept::Top,
        Concept::Not(inner) => nnf(inner),
        Concept::Name(_) | Concept::Nominal(_) => Concept::Not(Box::new(b.clone())),
        Concept::And(cs) => mk_or(cs.iter().map(|x| nnf(&Concept::Not(Box::new(x.clone()))))),
        Concept::Or(cs) => mk_and(cs.iter().map(|x| nnf(&Concept::Not(Box::new(x.clone()))))),
        Concept::Exists(r, f) => Concept::Forall(
            r.clone(),
            Box::new(nnf(&Concept::Not(Box::new((**f).clone())))),
        ),
        Concept::Forall(r, f) => Concept::Exists(
            r.clone(),
            Box::new(nnf(&Concept::Not(Box::new((**f).clone())))),
        ),
        Concept::AtLeast(n, r, f) => {
            if *n <= 0 {
                Concept::Bottom
            } else {
                Concept::AtMost(n - 1, r.clone(), Box::new(nnf(f)))
            }
        }
        Concept::AtMost(n, r, f) => {
            Concept::AtLeast(n.saturating_add(1), r.clone(), Box::new(nnf(f)))
        }
        Concept::HasSelf(_) => Concept::Not(Box::new(b.clone())),
    }
}

// ---------------------------------------------------------------------------
// Clausifier (port of `_Clausifier`)
// ---------------------------------------------------------------------------

pub struct Clausifier {
    counter: u64,
    role_counter: u64,
    prefix: String,
    reified: FxHashMap<Concept, String>,
    pub clauses: Vec<DLClause>,
    pub hooks: GroundHooks,
    universal_role_emitted: bool,
    pub needs_forall_intro: FxHashSet<Concept>,
    /// Polarities at which each `AtLeast` concept occurs (from the pre-pass).
    /// The n ≥ 2 recognition clause is expensive (multi-variable body, all-
    /// pairs equality head), so it is emitted only when the concept may occur
    /// negatively: seen negative, or not seen by the pre-pass at all (the
    /// conservative default — only a pre-pass-PROVEN positive-only occurrence
    /// skips it, so unseen occurrences keep the complete behaviour).
    pub atleast_pos: FxHashSet<Concept>,
    pub atleast_neg: FxHashSet<Concept>,
    /// Same for `AtMost`: the recognition direction (`≤n r.F ⊑ Q` via
    /// excluded middle + n+1 distinct witnesses) is emitted only when the
    /// concept may occur negatively.
    pub atmost_pos: FxHashSet<Concept>,
    pub atmost_neg: FxHashSet<Concept>,
    /// Polarity-gated definitional clausification (KM_ABSORB, default off).
    /// For a reified And/Or/Not concept, emit the definition direction `Q → C`
    /// only when C occurs positively and the recognition direction `C → Q` only
    /// when C occurs negatively (Plaisted-Greenbaum). This drops the unguarded
    /// `⊤ → Q ∨ A` excluded-middle clause for a negation that never appears on a
    /// subclass LHS (e.g. a disjointness `X ⊑ ¬A`) and turns a disjunction on the
    /// LHS into Horn rules — both shrink the live-disjunction blow-up at source.
    /// Verdict-preserving (equisatisfiable), validated by classification result
    /// vs gold, not byte-identical output.
    absorb: bool,
    def_pos: FxHashSet<Concept>,
    def_neg: FxHashSet<Concept>,
    /// KM_HT_CARD: when set, `define` records each `≥n`/`≤n` restriction (and the
    /// `≥(n+1)` recognition proxy) into `hooks.cardinalities` as a first-class
    /// `CardMeta`. The clausal expansion is still emitted unchanged (the CB engine
    /// consumes it); the metadata only lets the HT path swap it for the Konclude
    /// number rules. Default ON (opt out: KM_NO_HT_CARD). The clause set is
    /// byte-identical either way — this only populates the additive `cardinalities`
    /// side-data field, consumed solely by the card-routed HT path.
    card: bool,
    /// Experimental native-number handoff.  The SHOQ consumer receives the
    /// same restrictions through `CardMeta`, so materialising the quadratic
    /// Skolem/distinctness family is redundant.  Recognition marker clauses
    /// remain present.  This is deliberately opt-in until its route gate and
    /// differential benchmark have been validated.
    native_cardinality_only: bool,
    /// Experimental conservative role-label encoding of number restrictions.
    /// Labels depend on the parent, rather than globally coloring successors.
    color_cardinality: bool,
    /// Compile structurally triggerable subclass antecedents directly into
    /// guarded DL-clause bodies and retain fresh-concept provenance.
    trigger_absorb: bool,
    /// Give equal restrictions one definer: the `≤n r.F` complement and a
    /// source `≥(n+1) r.F`, and `∃r.F` with `≥1 r.F` (docs/NOMINALS-CB.md
    /// section 8). Exact for every consumer and on for every mechanism; the
    /// field exists so unit tests can compare against the unshared clause set.
    share_equal_restrictions: bool,
    /// `(Q, A)` for every complement definer `Q ≡ ¬A` of an atomic operand
    /// (a concept name, a nominal or a value concept), in definition order.
    /// Read by [`polarity_definers`] after clausification.
    not_definers: Vec<(String, String)>,
}

impl Clausifier {
    const MAX_TRIGGER_ALTERNATIVES: usize = 64;

    pub fn new() -> Self {
        Self::new_with_native_cardinality_only(false)
    }

    fn new_with_native_cardinality_only(native_cardinality_only: bool) -> Self {
        Clausifier {
            counter: 0,
            role_counter: 0,
            prefix: "Q_".to_string(),
            reified: FxHashMap::default(),
            clauses: Vec::new(),
            hooks: GroundHooks::default(),
            universal_role_emitted: false,
            needs_forall_intro: FxHashSet::default(),
            atleast_pos: FxHashSet::default(),
            atleast_neg: FxHashSet::default(),
            atmost_pos: FxHashSet::default(),
            atmost_neg: FxHashSet::default(),
            absorb: std::env::var("KM_ABSORB")
                .map(|s| s != "0")
                .unwrap_or(false),
            def_pos: FxHashSet::default(),
            def_neg: FxHashSet::default(),
            card: std::env::var_os("KM_NO_HT_CARD").is_none(),
            native_cardinality_only,
            color_cardinality: std::env::var_os("KM_CARDINALITY_COLORS").is_some(),
            trigger_absorb: std::env::var_os("KM_TRIGGER_ABSORB").is_some()
                || test_trigger_absorb(),
            share_equal_restrictions: true,
            not_definers: Vec::new(),
        }
    }

    fn record_definer(
        &mut self,
        marker: &str,
        kind: DefinerKind,
        operands: Vec<String>,
        role: Option<String>,
        n: Option<i64>,
    ) {
        // Also under KM_CBALG_FRONT: the per-run frontend check reads each
        // definer's concept from this table (metadata only).
        if self.trigger_absorb
            || (self.native_cardinality_only && self.card)
            || super::cbalg_source::enabled()
        {
            self.hooks.definers.push(crate::json_io::DefinerMeta {
                marker: marker.to_string(),
                kind,
                operands,
                role,
                n,
            });
        }
    }

    /// Whether `c(x)` has an exact finite positive trigger expansion. Negative
    /// atoms, universals, and general cardinalities need signed/status-aware
    /// machinery and deliberately fall back to the existing reification.
    fn structurally_triggerable(c: &Concept) -> bool {
        Self::trigger_alternative_count(c).is_some()
    }

    fn trigger_alternative_count(c: &Concept) -> Option<usize> {
        match c {
            Concept::Name(_) | Concept::Top | Concept::Nominal(_) | Concept::HasSelf(_) => Some(1),
            Concept::Bottom => Some(0),
            Concept::And(cs) => {
                let mut count = 1usize;
                for d in cs {
                    count = count.checked_mul(Self::trigger_alternative_count(d)?)?;
                    if count > Self::MAX_TRIGGER_ALTERNATIVES {
                        return None;
                    }
                }
                Some(count)
            }
            Concept::Or(cs) => {
                let mut count = 0usize;
                for d in cs {
                    count = count.checked_add(Self::trigger_alternative_count(d)?)?;
                    if count > Self::MAX_TRIGGER_ALTERNATIVES {
                        return None;
                    }
                }
                Some(count)
            }
            Concept::Exists(_, f) | Concept::AtLeast(1, _, f) => Self::trigger_alternative_count(f),
            Concept::AtLeast(0, _, _) => Some(1),
            Concept::Not(_) | Concept::Forall(..) | Concept::AtLeast(..) | Concept::AtMost(..) => {
                None
            }
        }
    }

    /// Return a DNF of positive, context-local trigger bodies equivalent to
    /// `c(root)`. Each alternative becomes one implication with the same head.
    ///
    /// Existential restrictions are deliberately represented by their local
    /// restriction marker, rather than by inlining `R(root, yi) ∧ C(yi)`. This
    /// is the propagated-trigger construction used by Konclude's
    /// `CTriggeredImplicationBinaryAbsorberPreProcess`: the restriction is
    /// recognised in one successor context, propagated to a concept at the
    /// predecessor, and only those predecessor-local concepts are joined.
    /// Inlining two existentials would create a body over two independent
    /// successor variables. Such a clause is first-order equivalent, but is
    /// outside the local DL-clause shape supported by KM's context calculus and
    /// caused the deterministic seven-pair loss on ORE ontology 703 whenever
    /// the trigger-absorbed CB worker won the bridge race.
    ///
    /// Expansion is capped to avoid distributing pathological nested unions in
    /// the frontend; exceeding the cap falls back to ordinary reification.
    fn structural_trigger_bodies(
        &mut self,
        c: &Concept,
        root: &Term,
        next_var: &mut usize,
    ) -> Option<Vec<Vec<Atom>>> {
        match c {
            Concept::Name(n) => Some(vec![vec![Atom::Concept(n.clone(), root.clone())]]),
            Concept::Top => Some(vec![Vec::new()]),
            Concept::Bottom => Some(Vec::new()),
            Concept::Nominal(ind) => {
                let n = Self::nominal_name(ind);
                self.hooks
                    .nominal_to_individual
                    .insert(n.clone(), ind.clone());
                Some(vec![vec![Atom::Concept(n, root.clone())]])
            }
            Concept::And(cs) => {
                let mut out = vec![Vec::new()];
                for d in cs {
                    let alternatives = self.structural_trigger_bodies(d, root, next_var)?;
                    let mut product = Vec::new();
                    for left in &out {
                        for right in &alternatives {
                            let mut body = left.clone();
                            body.extend(right.iter().cloned());
                            product.push(body);
                            if product.len() > Self::MAX_TRIGGER_ALTERNATIVES {
                                return None;
                            }
                        }
                    }
                    out = product;
                }
                Some(out)
            }
            Concept::Or(cs) => {
                let mut out = Vec::new();
                for d in cs {
                    out.extend(self.structural_trigger_bodies(d, root, next_var)?);
                    if out.len() > Self::MAX_TRIGGER_ALTERNATIVES {
                        return None;
                    }
                }
                Some(out)
            }
            Concept::Exists(..) | Concept::AtLeast(1, ..) => {
                // `q(c)` emits the standard local recognition rule
                //     R(x,y) ∧ F(y) -> Q_c(x)
                // (and the matching generation direction required when the
                // same restriction occurs positively elsewhere). Reusing that
                // exact restriction marker gives the same propagated-trigger
                // boundary as Konclude while retaining structural sharing.
                let marker = self.q(c);
                Some(vec![vec![Atom::Concept(marker, root.clone())]])
            }
            Concept::AtLeast(0, _, _) => Some(vec![Vec::new()]),
            Concept::HasSelf(role) => {
                let role_name = self.resolve_role(role);
                Some(vec![vec![Atom::Role(
                    role_name,
                    root.clone(),
                    root.clone(),
                )]])
            }
            Concept::Not(_) | Concept::Forall(..) | Concept::AtLeast(..) | Concept::AtMost(..) => {
                None
            }
        }
    }

    /// Choose an equivalent GCI orientation with a positive, structurally
    /// triggerable antecedent. Negative top-level RHS disjuncts are absorbed
    /// into the body first: `A -> not B or C` becomes `A and B -> C`.
    fn triggered_orientation(sub: &Concept, sup: &Concept) -> Option<(Concept, Concept)> {
        let mut guards = vec![sub.clone()];
        let mut residue = Vec::new();
        let disjuncts: Vec<Concept> = match sup {
            Concept::Or(cs) => cs.iter().cloned().collect(),
            other => vec![other.clone()],
        };
        for d in disjuncts {
            if let Concept::Not(inner) = &d {
                if Self::structurally_triggerable(inner) {
                    guards.push((**inner).clone());
                    continue;
                }
            }
            residue.push(d);
        }
        let direct_sub = mk_and(guards);
        if Self::structurally_triggerable(&direct_sub) {
            return Some((direct_sub, mk_or(residue)));
        }

        // If the original orientation has no positive trigger, try its exact
        // contrapositive `not sup -> not sub`.
        let contra_sub = nnf(&Concept::Not(Box::new(sup.clone())));
        if Self::structurally_triggerable(&contra_sub) {
            let contra_sup = nnf(&Concept::Not(Box::new(sub.clone())));
            return Some((contra_sub, contra_sup));
        }
        None
    }

    fn emit_structural_subclass(&mut self, sub: &Concept, sup: &Concept) -> bool {
        let mut next_var = 0;
        let Some(bodies) = self.structural_trigger_bodies(sub, &var_x(), &mut next_var) else {
            return false;
        };
        if matches!(sup, Concept::Top) {
            return true;
        }
        if matches!(sup, Concept::Bottom) {
            for body in bodies {
                self.clauses.push(clause(body, []));
            }
            return true;
        }
        let q_sup = self.q(sup);
        for body in bodies {
            self.clauses
                .push(clause(body, [Atom::Concept(q_sup.clone(), var_x())]));
        }
        true
    }

    /// Which definitional directions to emit for a reified And/Or/Not concept:
    /// `(want_def, want_rec)` = (emit `Q → C`, emit `C → Q`). With absorption off,
    /// both (the full `Q ≡ C`). With it on: keyed on the polarity the pre-pass
    /// recorded — positive ⇒ def direction, negative ⇒ recognition direction. A
    /// concept the pre-pass never saw (e.g. introduced by an ABox assertion) is
    /// emitted both ways, so unseen occurrences keep the complete behaviour.
    fn want_dirs(&self, c: &Concept) -> (bool, bool) {
        if !self.absorb {
            return (true, true);
        }
        let p = self.def_pos.contains(c);
        let n = self.def_neg.contains(c);
        if !p && !n {
            (true, true) // unseen: conservative
        } else {
            (p, n)
        }
    }

    /// Port of `mark_polarity`. `c` is assumed NNF.
    pub fn mark_polarity(&mut self, c: &Concept, neg: bool) {
        // Record the polarity of every reified And/Or/Not concept for absorption
        // (`neg == false` ⇒ positive occurrence, `true` ⇒ negative). Mirrors the
        // existing AtLeast/AtMost recording below.
        if matches!(c, Concept::And(_) | Concept::Or(_) | Concept::Not(_)) {
            if neg {
                self.def_neg.insert(c.clone());
            } else {
                self.def_pos.insert(c.clone());
            }
        }
        match c {
            Concept::Forall(_, f) => {
                if neg {
                    self.needs_forall_intro.insert(c.clone());
                }
                self.mark_polarity(f, neg);
            }
            Concept::Exists(_, f) => self.mark_polarity(f, neg),
            Concept::And(cs) => {
                for d in cs {
                    self.mark_polarity(d, neg);
                }
            }
            Concept::Or(cs) => {
                for d in cs {
                    self.mark_polarity(d, neg);
                }
            }
            Concept::Not(b) => self.mark_polarity(b, !neg),
            Concept::AtLeast(_, _, f) | Concept::AtMost(_, _, f) => {
                let (pos, neg_set) = if matches!(c, Concept::AtLeast(..)) {
                    (&mut self.atleast_pos, &mut self.atleast_neg)
                } else {
                    (&mut self.atmost_pos, &mut self.atmost_neg)
                };
                if neg {
                    neg_set.insert(c.clone());
                } else {
                    pos.insert(c.clone());
                }
                self.mark_polarity(f, true);
                self.mark_polarity(f, false);
            }
            _ => {}
        }
    }

    fn fresh(&mut self) -> String {
        let name = format!("{}{}", self.prefix, self.counter);
        self.counter += 1;
        name
    }

    fn fresh_chain_role(&mut self) -> String {
        let name = format!("__chain__{}", self.role_counter);
        self.role_counter += 1;
        name
    }

    fn fresh_cardinality_role(&mut self) -> String {
        let name = format!("__cardinality_color__{}", self.role_counter);
        self.role_counter += 1;
        name
    }

    fn color_minimum_distinctness(&mut self, marker: &str, n: i64, guard: &Atom) {
        if n <= 1 { return; }
        // For 2..=7 witnesses, pairwise inequalities use fewer clauses than
        // the bit encoding (n*(n-1)/2 versus ceil(log2(n))*(n+1)). They also
        // avoid propagating extra colour roles through an accompanying maximum
        // bound's equality rules. Keep the linear-logarithmic encoding for
        // larger bounds, where avoiding the quadratic expansion matters.
        if n <= 7 {
            for i in 0..n {
                for j in (i + 1)..n {
                    let witness = |index| Term::Fun(
                        format!("f_{}_{}", marker, index), Box::new(var_x()),
                    );
                    self.clauses.push(clause(
                        [guard.clone(), Atom::Eq(witness(i), witness(j))], [],
                    ));
                }
            }
            return;
        }
        let bits = u64::BITS - ((n - 1) as u64).leading_zeros();
        let x = var_x();
        let y = var_y();
        for bit in 0..bits {
            let zero = self.fresh_cardinality_role();
            let one = self.fresh_cardinality_role();
            self.clauses.push(constraint([
                Atom::Role(zero.clone(), x.clone(), y.clone()),
                Atom::Role(one.clone(), x.clone(), y.clone()),
            ]));
            for index in 0..n {
                let role = if ((index as u64 >> bit) & 1) == 0 { &zero } else { &one };
                self.clauses.push(clause([guard.clone()], [Atom::Role(
                    role.clone(), x.clone(),
                    Term::Fun(format!("f_{}_{}", marker, index), Box::new(x.clone())),
                )]));
            }
        }
    }

    fn color_maximum(&mut self, marker: &str, role: &str, filler: &str, n: i64) {
        let x = var_x();
        let y = var_y();
        let z = Term::Var("z".to_string());
        // Bounds zero and one have no quadratic expansion. Keep their
        // direct constraint/equality rule instead of introducing a fresh role.
        if n <= 1 {
            let mut body = vec![
                Atom::Concept(marker.to_owned(), x.clone()),
                Atom::Role(role.to_owned(), x.clone(), y.clone()),
                Atom::Concept(filler.to_owned(), y.clone()),
            ];
            let mut head = Vec::new();
            if n == 1 {
                body.push(Atom::Role(role.to_owned(), x, z.clone()));
                body.push(Atom::Concept(filler.to_owned(), z.clone()));
                head.push(Atom::Eq(y, z));
            }
            self.clauses.push(clause(body, head));
            return;
        }
        let mut choices = Vec::new();
        for _ in 0..n {
            let bucket = self.fresh_cardinality_role();
            choices.push(Atom::Role(bucket.clone(), x.clone(), y.clone()));
            self.clauses.push(clause([
                Atom::Role(bucket.clone(), x.clone(), y.clone()),
                Atom::Role(bucket, x.clone(), z.clone()),
            ], [Atom::Eq(y.clone(), z.clone())]));
        }
        self.clauses.push(clause([
            Atom::Concept(marker.to_owned(), x.clone()),
            Atom::Role(role.to_owned(), x, y.clone()),
            Atom::Concept(filler.to_owned(), y),
        ], choices));
    }

    fn nominal_name(individual: &str) -> String {
        format!("__nom__{}", individual)
    }

    /// Record the normalizer's nominal spelling for an ABox endpoint without
    /// adding it to ordinary nominal preprocessing.  The input `individual`
    /// is an `IriRegistry`-owned collision-safe internal name; source symbols
    /// with generated-looking prefixes have already been escaped.
    fn register_abox_individual(&mut self, individual: &str) -> String {
        let proxy = Self::nominal_name(individual);
        self.hooks
            .abox_nominal_to_individual
            .insert(proxy.clone(), individual.to_string());
        proxy
    }

    /// Emit the clauses carrying `InverseObjectProperties(r, s)` semantics:
    /// `r(x,y) -> s(y,x)` and `s(x,y) -> r(y,x)`. Same swapped-orientation
    /// clause shape as symmetric roles, which the engine already propagates.
    /// Registered pairs are deduped via `hooks.role_inverses`. Without these
    /// clauses the inverse axiom was silently dropped (the hook Vec had no
    /// consumer), losing e.g. range-of-superproperty-of-inverse subsumptions
    /// (the SWEET `temporalPartOf ⊑ subsetOf, inv(subsetOf)=supersetOf ⊑
    /// setRelation, range(setRelation)=Set` chain on ore_ont_14896 et al).
    fn link_inverse(&mut self, r: &str, s: &str) {
        let pair = (r.to_string(), s.to_string());
        let rev = (s.to_string(), r.to_string());
        if self.hooks.role_inverses.contains(&pair) || self.hooks.role_inverses.contains(&rev) {
            return;
        }
        self.hooks.role_inverses.push(pair);
        let x = var_x();
        let y = var_y();
        self.clauses.push(clause(
            [Atom::Role(r.to_string(), x.clone(), y.clone())],
            [Atom::Role(s.to_string(), y.clone(), x.clone())],
        ));
        self.clauses.push(clause(
            [Atom::Role(s.to_string(), x.clone(), y.clone())],
            [Atom::Role(r.to_string(), y.clone(), x)],
        ));
    }

    /// Port of `_resolve_role`.
    fn resolve_role(&mut self, r: &Role) -> String {
        match r {
            Role::Name(n) => n.clone(),
            Role::Inverse(base) => {
                let inv_name = format!("__inv__{}", base);
                self.link_inverse(base, &inv_name);
                inv_name
            }
            Role::Universal => {
                if !self.universal_role_emitted {
                    self.clauses
                        .push(fact([Atom::Role("__U__".to_string(), var_x(), var_y())]));
                    self.universal_role_emitted = true;
                }
                "__U__".to_string()
            }
        }
    }

    /// The definer already introduced for `c`, under its own spelling or
    /// under the equal spelling of an existential: `∃r.F` and `≥1 r.F` are
    /// the same concept, and both definitions emit the witness clause pair
    /// and the recognition clause unconditionally (`≥1` through `CardMeta`
    /// under native cardinality), so one definer serves both
    /// (docs/NOMINALS-CB.md section 8).
    fn cached_definer(&self, c: &Concept) -> Option<String> {
        if let Some(existing) = self.reified.get(c) {
            return Some(existing.clone());
        }
        if !self.share_equal_restrictions {
            return None;
        }
        let alias = match c {
            Concept::Exists(role, filler) => Concept::AtLeast(1, role.clone(), filler.clone()),
            Concept::AtLeast(1, role, filler) => Concept::Exists(role.clone(), filler.clone()),
            _ => return None,
        };
        self.reified.get(&alias).cloned()
    }

    /// Port of `q`: return a concept name for `c`, introducing a fresh `Q_i`
    /// (and its defining clauses) for non-atomic `c`.
    pub fn q(&mut self, c: &Concept) -> String {
        if let Concept::Name(n) = c {
            return n.clone();
        }
        if let Some(existing) = self.cached_definer(c) {
            self.reified.entry(c.clone()).or_insert_with(|| existing.clone());
            return existing;
        }
        if let Concept::Nominal(ind) = c {
            let q = Self::nominal_name(ind);
            self.reified.insert(c.clone(), q.clone());
            self.hooks
                .nominal_to_individual
                .insert(q.clone(), ind.clone());
            return q;
        }
        let q = self.fresh();
        self.reified.insert(c.clone(), q.clone());
        self.define(&q, c);
        q
    }

    /// Port of `_define`: emit the clauses asserting `q ≡ c`.
    fn define(&mut self, q: &str, c: &Concept) {
        let x = var_x();
        let y = var_y();
        let qx = Atom::Concept(q.to_string(), x.clone());
        // Absorption gating (And/Or/Not only): `want_def` = emit `Q → C`,
        // `want_rec` = emit `C → Q`. Both true unless absorption proved one
        // direction unneeded by polarity. (No effect on the other concept kinds.)
        let (want_def, want_rec) = self.want_dirs(c);

        match c {
            Concept::Top => {
                self.record_definer(q, DefinerKind::Top, Vec::new(), None, None);
                self.clauses.push(fact([qx]));
            }
            Concept::Bottom => {
                self.record_definer(q, DefinerKind::Bottom, Vec::new(), None, None);
                self.clauses.push(clause([qx], []));
            }
            Concept::Not(inner) => {
                if let Concept::HasSelf(role) = inner.as_ref() {
                    let role_name = self.resolve_role(role);
                    self.record_definer(
                        q,
                        DefinerKind::NotSelf,
                        Vec::new(),
                        Some(role_name.clone()),
                        None,
                    );
                    let proxy = self.fresh();
                    // proxy ↔ R(x,x)
                    self.clauses.push(clause(
                        [Atom::Concept(proxy.clone(), x.clone())],
                        [Atom::Role(role_name.clone(), x.clone(), x.clone())],
                    ));
                    self.clauses.push(clause(
                        [Atom::Role(role_name, x.clone(), x.clone())],
                        [Atom::Concept(proxy.clone(), x.clone())],
                    ));
                    let ax = Atom::Concept(proxy, x.clone());
                    if want_def {
                        self.clauses.push(clause([qx.clone(), ax.clone()], []));
                    }
                    if want_rec {
                        self.clauses.push(clause([], [qx, ax]));
                    }
                    return;
                }
                let ax = match inner.as_ref() {
                    Concept::Nominal(ind) => {
                        let nom_name = Self::nominal_name(ind);
                        self.hooks
                            .nominal_to_individual
                            .insert(nom_name.clone(), ind.clone());
                        Atom::Concept(nom_name, x.clone())
                    }
                    Concept::Name(n) => Atom::Concept(n.clone(), x.clone()),
                    _ => panic!("nested negation should have been removed by nnf()"),
                };
                let operand = match &ax {
                    Atom::Concept(name, _) => name.clone(),
                    _ => unreachable!(),
                };
                self.record_definer(q, DefinerKind::Not, vec![operand.clone()], None, None);
                self.not_definers.push((q.to_string(), operand));
                // `Q ∧ A → ⊥` (def: Q ⊑ ¬A) and `⊤ → Q ∨ A` (rec: ¬A ⊑ Q). The
                // recognition clause is the unguarded excluded-middle disjunction
                // dropped when ¬A never occurs on a subclass LHS.
                if want_def {
                    self.clauses.push(clause([qx.clone(), ax.clone()], []));
                }
                if want_rec {
                    self.clauses.push(clause([], [qx, ax]));
                }
            }
            Concept::And(conjuncts) => {
                let names: Vec<String> = conjuncts.iter().map(|d| self.q(d)).collect();
                self.record_definer(q, DefinerKind::And, names.clone(), None, None);
                let atoms: Vec<Atom> = names
                    .into_iter()
                    .map(|name| Atom::Concept(name, x.clone()))
                    .collect();
                // def: Q ⊑ Cᵢ (one per conjunct); rec: ⨅Cᵢ ⊑ Q. Both Horn.
                if want_def {
                    for a in &atoms {
                        self.clauses.push(clause([qx.clone()], [a.clone()]));
                    }
                }
                if want_rec {
                    self.clauses.push(clause(atoms, [qx]));
                }
            }
            Concept::Or(disjuncts) => {
                let names: Vec<String> = disjuncts.iter().map(|d| self.q(d)).collect();
                self.record_definer(q, DefinerKind::Or, names.clone(), None, None);
                let atoms: Vec<Atom> = names
                    .into_iter()
                    .map(|name| Atom::Concept(name, x.clone()))
                    .collect();
                // def: Q ⊑ ⨆Cᵢ (the disjunctive head — dropped when the Or never
                // occurs positively); rec: each Cᵢ ⊑ Q (Horn).
                if want_def {
                    self.clauses.push(clause([qx.clone()], atoms.clone()));
                }
                if want_rec {
                    for a in atoms {
                        self.clauses.push(clause([a], [qx.clone()]));
                    }
                }
            }
            Concept::Exists(role, filler) => {
                let role_name = self.resolve_role(role);
                let filler_name = self.q(filler);
                self.record_definer(
                    q,
                    DefinerKind::Exists,
                    vec![filler_name.clone()],
                    Some(role_name.clone()),
                    None,
                );
                let f = format!("f_{}", q);
                let fx = Term::Fun(f, Box::new(x.clone()));
                self.clauses.push(clause(
                    [qx.clone()],
                    [Atom::Role(role_name.clone(), x.clone(), fx.clone())],
                ));
                self.clauses.push(clause(
                    [qx.clone()],
                    [Atom::Concept(filler_name.clone(), fx)],
                ));
                self.clauses.push(clause(
                    [
                        Atom::Role(role_name, x.clone(), y.clone()),
                        Atom::Concept(filler_name, y.clone()),
                    ],
                    [qx],
                ));
            }
            Concept::Forall(role, filler) => {
                let role_name = self.resolve_role(role);
                let filler_name = self.q(filler);
                self.record_definer(
                    q,
                    DefinerKind::Forall,
                    vec![filler_name.clone()],
                    Some(role_name.clone()),
                    None,
                );
                // Propagation: Q(x) ∧ R(x,y) → D(y)
                self.clauses.push(clause(
                    [
                        qx.clone(),
                        Atom::Role(role_name.clone(), x.clone(), y.clone()),
                    ],
                    [Atom::Concept(filler_name.clone(), y.clone())],
                ));
                // Introduction, only when this ∀R.D occurs negatively somewhere.
                if self.needs_forall_intro.contains(c) {
                    let nq = self.fresh();
                    let nd = self.fresh();
                    self.record_definer(&nq, DefinerKind::Not, vec![q.to_string()], None, None);
                    self.record_definer(
                        &nd,
                        DefinerKind::Not,
                        vec![filler_name.clone()],
                        None,
                        None,
                    );
                    let nqx = Atom::Concept(nq.clone(), x.clone());
                    let fx = Term::Fun(format!("f_{}", nq), Box::new(x.clone()));
                    self.clauses.push(clause([], [qx.clone(), nqx.clone()]));
                    self.clauses.push(clause([qx, nqx.clone()], []));
                    self.clauses.push(clause(
                        [nqx.clone()],
                        [Atom::Role(role_name, x.clone(), fx.clone())],
                    ));
                    self.clauses
                        .push(clause([nqx], [Atom::Concept(nd.clone(), fx)]));
                    self.clauses.push(clause(
                        [
                            Atom::Concept(nd, x.clone()),
                            Atom::Concept(filler_name, x.clone()),
                        ],
                        [],
                    ));
                }
            }
            Concept::HasSelf(role) => {
                let role_name = self.resolve_role(role);
                self.record_definer(
                    q,
                    DefinerKind::SelfRestriction,
                    Vec::new(),
                    Some(role_name.clone()),
                    None,
                );
                self.clauses.push(clause(
                    [qx.clone()],
                    [Atom::Role(role_name.clone(), x.clone(), x.clone())],
                ));
                self.clauses
                    .push(clause([Atom::Role(role_name, x.clone(), x.clone())], [qx]));
            }
            Concept::Nominal(ind) => {
                self.hooks
                    .nominal_to_individual
                    .insert(q.to_string(), ind.clone());
            }
            Concept::AtLeast(n, role, filler) => {
                let role_name = self.resolve_role(role);
                let filler_name = self.q(filler);
                self.record_definer(
                    q,
                    DefinerKind::AtLeast,
                    vec![filler_name.clone()],
                    Some(role_name.clone()),
                    Some(*n),
                );
                if self.card {
                    // Definitional `q ⊑ ≥n role.filler` (Konclude applyATLEASTRule).
                    self.hooks.cardinalities.push(crate::json_io::CardMeta {
                        marker: q.to_string(),
                        min: true,
                        n: *n as u32,
                        role: role_name.clone(),
                        filler: filler_name.clone(),
                    });
                }
                if !self.native_cardinality_only || !self.card {
                    for i in 0..*n {
                        let f_name = format!("f_{}_{}", q, i);
                        let fxi = Term::Fun(f_name, Box::new(x.clone()));
                        self.clauses.push(clause(
                            [qx.clone()],
                            [Atom::Role(role_name.clone(), x.clone(), fxi.clone())],
                        ));
                        self.clauses.push(clause(
                            [qx.clone()],
                            [Atom::Concept(filler_name.clone(), fxi)],
                        ));
                    }
                    if self.color_cardinality && *n > 2 {
                        self.color_minimum_distinctness(q, *n, &qx);
                    } else { for i in 0..*n {
                        for j in (i + 1)..*n {
                            let fxi = Term::Fun(format!("f_{}_{}", q, i), Box::new(x.clone()));
                            let fxj = Term::Fun(format!("f_{}_{}", q, j), Box::new(x.clone()));
                            self.clauses
                                .push(clause([qx.clone(), Atom::Eq(fxi, fxj)], []));
                        }
                    } }
                }
                if *n == 1 {
                    self.clauses.push(clause(
                        [
                            Atom::Role(role_name, x.clone(), y.clone()),
                            Atom::Concept(filler_name, y.clone()),
                        ],
                        [qx],
                    ));
                } else if *n == 0 || !self.atleast_pos.contains(c) || self.atleast_neg.contains(c) {
                    // Recognition for n != 1: the contrapositive ¬Q ⊑ ≤(n-1) r.F,
                    // i.e. n r-successors in F are either not all distinct or Q
                    // holds. Same clause shape as AtMost below. (n == 0 yields an
                    // empty body, making Q a fact: ≥0 r.F ≡ ⊤ — always emitted.)
                    // Skipped only when the polarity pre-pass PROVED the concept
                    // occurs positively only (then Q is never needed in a body
                    // and the clause is pure cost — the ore_ont_15672 blow-up).
                    if ((self.native_cardinality_only && self.card) && *n > 1)
                        || (self.color_cardinality && *n > 2) {
                        // Exactly complement ≥n with ≤n-1. Native cardinality
                        // rules enforce both sides without a quadratic equality head.
                        let nq = self.fresh();
                        self.record_definer(&nq, DefinerKind::Not, vec![q.to_string()], None, None);
                        if self.card { self.hooks.cardinalities.push(crate::json_io::CardMeta {
                            marker: nq.clone(),
                            min: false,
                            n: (*n - 1) as u32,
                            role: role_name.clone(),
                            filler: filler_name.clone(),
                        }); }
                        if self.color_cardinality && (!self.native_cardinality_only || !self.card) {
                            self.color_maximum(&nq, &role_name, &filler_name, *n - 1);
                        }
                        let nqx = Atom::Concept(nq, x.clone());
                        self.clauses.push(clause([], [qx.clone(), nqx.clone()]));
                        self.clauses.push(clause([qx, nqx], []));
                        return;
                    }
                    let ys: Vec<Term> = (0..*n).map(|i| Term::Var(format!("y{}", i))).collect();
                    let mut body_atoms: Vec<Atom> = Vec::new();
                    for yi in &ys {
                        body_atoms.push(Atom::Role(role_name.clone(), x.clone(), yi.clone()));
                        body_atoms.push(Atom::Concept(filler_name.clone(), yi.clone()));
                    }
                    let mut head_atoms: Vec<Atom> = vec![qx];
                    for i in 0..ys.len() {
                        for j in (i + 1)..ys.len() {
                            head_atoms.push(Atom::Eq(ys[i].clone(), ys[j].clone()));
                        }
                    }
                    self.clauses.push(clause(body_atoms, head_atoms));
                }
            }
            Concept::AtMost(n, role, filler) => {
                let role_name = self.resolve_role(role);
                let filler_name = self.q(filler);
                self.record_definer(
                    q,
                    DefinerKind::AtMost,
                    vec![filler_name.clone()],
                    Some(role_name.clone()),
                    Some(*n),
                );
                if self.card {
                    // Definitional `q ⊑ ≤n role.filler` (Konclude applyATMOSTRule).
                    self.hooks.cardinalities.push(crate::json_io::CardMeta {
                        marker: q.to_string(),
                        min: false,
                        n: *n as u32,
                        role: role_name.clone(),
                        filler: filler_name.clone(),
                    });
                }
                if !self.native_cardinality_only || !self.card {
                    if self.color_cardinality {
                        self.color_maximum(q, &role_name, &filler_name, *n);
                    } else {
                    let ys: Vec<Term> = (0..=*n).map(|i| Term::Var(format!("y{}", i))).collect();
                    let mut body_atoms: Vec<Atom> = vec![qx.clone()];
                    for yi in &ys {
                        body_atoms.push(Atom::Role(role_name.clone(), x.clone(), yi.clone()));
                        body_atoms.push(Atom::Concept(filler_name.clone(), yi.clone()));
                    }
                    let mut head_atoms: Vec<Atom> = Vec::new();
                    for i in 0..ys.len() {
                        for j in (i + 1)..ys.len() {
                            head_atoms.push(Atom::Eq(ys[i].clone(), ys[j].clone()));
                        }
                    }
                    self.clauses.push(clause(body_atoms, head_atoms));
                    }
                }
                // Recognition: `≤n r.F ⊑ Q` via excluded middle — NQ stands for
                // ¬Q ≡ ≥(n+1) r.F (n+1 pairwise-distinct witnesses), so a
                // context whose constraints refute the witnesses derives Q.
                // Emitted only when the AtMost may occur negatively (a LHS /
                // body position); the ⊤ → Q ∨ NQ split fires in every context,
                // so a pre-pass-proven positive-only occurrence skips it.
                if !self.atmost_pos.contains(c) || self.atmost_neg.contains(c) {
                    // NQ is exactly `≥(n+1) role.filler` in every model (see
                    // below), so it is the same concept as a source occurrence
                    // of that restriction: share one definer with it, in both
                    // definition orders (docs/NOMINALS-CB.md section 8). Two
                    // names for one restriction give two Skolem successor
                    // families that the at-most clauses must then identify
                    // pairwise.
                    let complement = Concept::AtLeast(*n + 1, role.clone(), filler.clone());
                    let shared = if self.share_equal_restrictions {
                        self.cached_definer(&complement)
                    } else {
                        None
                    };
                    if let Some(existing) = shared {
                        let px = Atom::Concept(existing, x.clone());
                        self.clauses.push(clause([], [qx.clone(), px.clone()]));
                        self.clauses.push(clause([qx, px], []));
                        return;
                    }
                    let nq = self.fresh();
                    if self.share_equal_restrictions {
                        self.reified.insert(complement, nq.clone());
                    }
                    self.record_definer(&nq, DefinerKind::Not, vec![q.to_string()], None, None);
                    if self.card {
                        // Recognition proxy `NQ ≡ ¬q ≡ ≥(n+1) role.filler`: the
                        // n+1 pairwise-distinct witnesses below are the same
                        // applyATLEASTRule expansion, so route NQ through the
                        // first-class `≥(n+1)` rule too (else it re-explodes).
                        self.hooks.cardinalities.push(crate::json_io::CardMeta {
                            marker: nq.clone(),
                            min: true,
                            n: (*n + 1) as u32,
                            role: role_name.clone(),
                            filler: filler_name.clone(),
                        });
                    }
                    let nqx = Atom::Concept(nq.clone(), x.clone());
                    self.clauses.push(clause([], [qx.clone(), nqx.clone()]));
                    self.clauses.push(clause([qx, nqx.clone()], []));
                    let g = |i: i64| Term::Fun(format!("f_{}_{}", nq, i), Box::new(x.clone()));
                    if !self.native_cardinality_only || !self.card {
                        for i in 0..=*n {
                            self.clauses.push(clause(
                                [nqx.clone()],
                                [Atom::Role(role_name.clone(), x.clone(), g(i))],
                            ));
                            self.clauses.push(clause(
                                [nqx.clone()],
                                [Atom::Concept(filler_name.clone(), g(i))],
                            ));
                        }
                        if self.color_cardinality && *n + 1 > 2 {
                            self.color_minimum_distinctness(&nq, *n + 1, &nqx);
                        } else { for i in 0..=*n {
                            for j in (i + 1)..=*n {
                                self.clauses
                                    .push(clause([nqx.clone(), Atom::Eq(g(i), g(j))], []));
                            }
                        } }
                    }
                }
            }
            Concept::Name(_) => unreachable!("q() short-circuits ConceptName"),
        }
    }

    /// Port of `subclass_clauses`: emit `sub ⊑ sup` (after NNF).
    pub fn subclass_clauses(&mut self, sub: &Concept, sup: &Concept) {
        if self.trigger_absorb {
            if let Some((trigger_sub, trigger_sup)) = Self::triggered_orientation(sub, sup) {
                if self.emit_structural_subclass(&trigger_sub, &trigger_sup) {
                    return;
                }
            }
        }
        let q_sub = self.q(sub);
        let q_sup = self.q(sup);
        let x = var_x();
        self.clauses.push(clause(
            [Atom::Concept(q_sub, x.clone())],
            [Atom::Concept(q_sup, x)],
        ));
    }

    /// Mark every existential filler reachable through the Boolean structure
    /// of a structurally triggerable antecedent as a negative occurrence.
    /// Triggerable concepts contain no negation, so this adds only Horn
    /// recognition clauses.
    fn mark_trigger_fillers(&mut self, c: &Concept) {
        match c {
            Concept::And(cs) | Concept::Or(cs) => {
                for d in cs {
                    self.mark_trigger_fillers(d);
                }
            }
            Concept::Exists(_, f) | Concept::AtLeast(1, _, f) => self.mark_polarity(f, true),
            _ => {}
        }
    }

    fn mark_subclass_polarity(&mut self, sub: &Concept, sup: &Concept) {
        // The structural compiler expands Boolean antecedents directly and
        // reifies only existential restrictions. Those restriction definitions
        // are Horn and emit both directions independently of KM_ABSORB, so the
        // antecedent still needs no global polarity mark (which would recreate
        // excluded-middle clauses for unrelated Boolean definers).
        if self.trigger_absorb {
            if let Some((trigger_sub, trigger_sup)) = Self::triggered_orientation(sub, sup) {
                debug_assert!(Self::structurally_triggerable(&trigger_sub));
                self.mark_polarity(&trigger_sup, false);
                // The trigger's existential restrictions share their definer
                // with any positive occurrence, and the definer's recognition
                // clause reads the reified filler. That filler therefore needs
                // its negative (recognition) direction too, or an And/Or filler
                // first seen positively never fires (A8 ≡ ∃s.(A1 ⊓ A5)).
                self.mark_trigger_fillers(&trigger_sub);
                return;
            }
        }
        self.mark_polarity(sub, true);
        self.mark_polarity(sup, false);
    }
}

impl Default for Clausifier {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    /// `≥n r.F` (n ≥ 2) must get a recognition clause
    /// `r(x,y0) ∧ F(y0) ∧ ... ∧ r(x,y_{n-1}) ∧ F(y_{n-1}) → Q ∨ ⋁ yi≈yj`,
    /// otherwise a min-cardinality on the LHS of a subsumption can never fire
    /// (the ore_ont_16461 incompleteness).
    #[test]
    fn atleast_two_recognition_clause() {
        let _test_env = crate::test_env::read();
        let mut cf = Clausifier::new();
        let c = Concept::AtLeast(
            2,
            Role::Name("r".to_string()),
            Box::new(Concept::Name("J".to_string())),
        );
        let q = cf.q(&c);
        let qx = Atom::Concept(q, var_x());
        let found = cf.clauses.iter().any(|cl| {
            cl.body.len() == 4
                && cl.head.len() == 2
                && cl.head.contains(&qx)
                && cl.head.iter().any(|a| matches!(a, Atom::Eq(_, _)))
                && cl
                    .body
                    .iter()
                    .filter(|a| matches!(a, Atom::Role(..)))
                    .count()
                    == 2
                && cl
                    .body
                    .iter()
                    .filter(|a| matches!(a, Atom::Concept(..)))
                    .count()
                    == 2
        });
        assert!(
            found,
            "missing ≥2 recognition clause; got {:#?}",
            cf.clauses
        );
    }

    /// Polarity gating: a pre-pass-proven positive-only `≥n` skips the
    /// recognition clause; a negative (or unseen) occurrence emits it.
    #[test]
    fn atleast_recognition_polarity_gated() {
        let _test_env = crate::test_env::read();
        let mk = || {
            Concept::AtLeast(
                2,
                Role::Name("r".to_string()),
                Box::new(Concept::Name("J".to_string())),
            )
        };
        let has_recognition = |cf: &Clausifier| {
            cf.clauses
                .iter()
                .any(|cl| cl.body.len() == 4 && cl.head.iter().any(|a| matches!(a, Atom::Eq(_, _))))
        };
        // positive-only: skipped
        let mut cf = Clausifier::new();
        cf.mark_polarity(&mk(), false);
        cf.q(&mk());
        assert!(
            !has_recognition(&cf),
            "positive-only ≥2 must not emit recognition"
        );
        // both polarities: emitted
        let mut cf = Clausifier::new();
        cf.mark_polarity(&mk(), false);
        cf.mark_polarity(&mk(), true);
        cf.q(&mk());
        assert!(has_recognition(&cf), "negative ≥2 must emit recognition");
    }

    #[test]
    fn native_cardinality_omits_only_the_positive_expansion() {
        let _test_env = crate::test_env::read();
        let restriction = Concept::AtLeast(
            128,
            Role::Name("r".to_string()),
            Box::new(Concept::Name("J".to_string())),
        );
        let mut ordinary = Clausifier::new();
        ordinary.mark_polarity(&restriction, false);
        let ordinary_marker = ordinary.q(&restriction);
        assert!(ordinary.clauses.len() > 8_000);

        let mut native = Clausifier::new_with_native_cardinality_only(true);
        native.card = true;
        native.mark_polarity(&restriction, false);
        let native_marker = native.q(&restriction);
        assert_eq!(native_marker, ordinary_marker);
        assert!(native.clauses.is_empty());
        assert_eq!(native.hooks.cardinalities.len(), 1);
        let definition = &native.hooks.cardinalities[0];
        assert_eq!(definition.marker, native_marker);
        assert!(definition.min);
        assert_eq!(definition.n, 128);
        assert_eq!(definition.role, "r");
        assert_eq!(definition.filler, "J");
    }

    #[test]
    fn native_handoff_without_metadata_preserves_ordinary_obligations() {
        let _test_env = crate::test_env::read();
        for restriction in [
            Concept::AtLeast(3, Role::Name("r".to_string()), Box::new(Concept::Name("J".to_string()))),
            Concept::AtMost(2, Role::Name("r".to_string()), Box::new(Concept::Name("J".to_string()))),
        ] {
            let mut ordinary = Clausifier::new();
            ordinary.card = false;
            ordinary.mark_polarity(&restriction, true);
            ordinary.q(&restriction);
            let mut native = Clausifier::new_with_native_cardinality_only(true);
            native.card = false;
            native.mark_polarity(&restriction, true);
            native.q(&restriction);
            assert_eq!(format!("{:?}", native.clauses), format!("{:?}", ordinary.clauses));
            assert!(!native.clauses.is_empty());
            assert!(native.hooks.cardinalities.is_empty());
        }
    }

    #[test]
    fn role_colors_avoid_quadratic_lower_and_upper_expansions() {
        let _test_env = crate::test_env::read();
        for restriction in [
            Concept::AtLeast(1024, Role::Name("r".into()), Box::new(Concept::Name("J".into()))),
            Concept::AtMost(1024, Role::Name("r".into()), Box::new(Concept::Name("J".into()))),
        ] {
            let mut colored = Clausifier::new();
            colored.color_cardinality = true;
            colored.mark_polarity(&restriction, true); // include recognition too
            colored.q(&restriction);
            assert!(colored.clauses.len() < 20_000, "{}", colored.clauses.len());
            assert!(colored.clauses.iter().all(|c| c.body.len() <= 3));
            assert!(colored.clauses.iter().all(|c|
                !c.body.iter().any(|atom| matches!(atom, Atom::Eq(..)))));
            assert!(colored.clauses.iter().any(|c| c.body.is_empty() && c.head.len() == 2));
        }
    }

    #[test]
    fn checked_symbolic_normalization_preserves_large_source_bounds() {
        let _test_env = crate::test_env::read();
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(Concept::Name("A".into()), Concept::AtLeast(
            1_000_000, Role::Name("r".into()), Box::new(Concept::Name("F".into())))));
        let (clauses, _, hooks) = normalise_symbolic_cardinality(&ontology).unwrap();
        assert!(clauses.len() < 16);
        assert_eq!(hooks.source_axioms.len(), 1);
        assert!(hooks.native_cardinalities_match_provenance());
        assert!(hooks.cardinalities.iter().any(|bound| bound.min && bound.n == 1_000_000));
        assert!(normalise_symbolic_cardinality(&Ontology::new()).is_err());
    }

    #[test]
    fn native_cardinality_provenance_rejects_corrupted_bounds() {
        let _test_env = crate::test_env::read();
        let restriction = Concept::AtLeast(3, Role::Name("r".into()), Box::new(Concept::Name("F".into())));
        let mut native = Clausifier::new_with_native_cardinality_only(true);
        native.card = true;
        native.mark_polarity(&restriction, true);
        native.q(&restriction);
        assert!(native.hooks.native_cardinalities_match_provenance());
        let saved = native.hooks.cardinalities.clone();
        for corruption in 0..6 {
            native.hooks.cardinalities = saved.clone();
            match corruption {
                0 => { native.hooks.cardinalities.remove(0); }
                1 => native.hooks.cardinalities.push(saved[0].clone()),
                2 => native.hooks.cardinalities[0].n += 1,
                3 => native.hooks.cardinalities[1].filler = "other".into(),
                4 => native.hooks.cardinalities[1].role = "other".into(),
                5 => native.hooks.cardinalities[1].min = true,
                _ => unreachable!(),
            }
            assert!(!native.hooks.native_cardinalities_match_provenance(), "corruption={corruption}");
        }
        native.hooks.cardinalities = saved;
        native.hooks.definers.push(native.hooks.definers[0].clone());
        assert!(!native.hooks.native_cardinalities_match_provenance());
        native.hooks.definers.pop();
        let original_definers = native.hooks.definers.clone();
        let index = native.hooks.definers.iter().position(|d| d.kind == DefinerKind::AtLeast).unwrap();
        let marker = native.hooks.definers[index].marker.clone();
        native.hooks.definers[index].operands = vec![marker.clone()];
        for bound in &mut native.hooks.cardinalities { bound.filler = marker.clone(); }
        assert!(!native.hooks.native_cardinalities_match_provenance(), "self-recursive filler");
        native.hooks.definers = original_definers;
        native.hooks.definers.clear();
        assert!(!native.hooks.native_cardinalities_match_provenance());
    }

    #[test]
    fn native_cardinality_keeps_source_tbox_provenance() {
        let _test_env = crate::test_env::read();
        let mut ontology = Ontology::new();
        let a = Concept::Name("A".into());
        let b = Concept::Name("B".into());
        let filler = Concept::Name("F".into());
        ontology.add(Axiom::SubClassOf(a.clone(), Concept::AtLeast(
            3, Role::Name("r".into()), Box::new(filler.clone()))));
        ontology.add(Axiom::EquivalentClasses(b.clone(), Concept::AtMost(
            3, Role::Name("r".into()), Box::new(filler))));
        ontology.add(Axiom::DisjointClasses(a, b));
        let (_, _, native) = normalise_with_native_cardinality(&ontology, true);
        assert_eq!(native.source_axioms.len(), 3);
        assert!(native.source_axioms.iter().any(|a| matches!(a.kind, crate::json_io::SourceAxiomKind::SubClass)));
        assert!(native.source_axioms.iter().any(|a| matches!(a.kind, crate::json_io::SourceAxiomKind::Equivalent)));
        assert!(native.source_axioms.iter().any(|a| matches!(a.kind, crate::json_io::SourceAxiomKind::Disjoint)));
        assert!(!native.definers.is_empty());
        assert!(native.native_cardinalities_match_provenance());
    }

    #[test]
    fn native_qualified_million_bounds_keep_fillers_and_recognition() {
        let _test_env = crate::test_env::read();
        let filler = mk_and(vec![Concept::Name("F".into()), Concept::Name("G".into())]);
        for restriction in [
            Concept::AtLeast(1_000_000, Role::Name("r".into()), Box::new(filler.clone())),
            Concept::AtMost(1_000_000, Role::Name("r".into()), Box::new(filler.clone())),
        ] {
            let mut native = Clausifier::new_with_native_cardinality_only(true);
            native.card = true;
            native.trigger_absorb = false;
            native.mark_polarity(&restriction, true);
            native.mark_polarity(&restriction, false);
            let marker = native.q(&restriction);
            assert!(native.clauses.len() < 16, "{}", native.clauses.len());
            assert_eq!(native.hooks.cardinalities.len(), 2);
            let primary = native.hooks.cardinalities.iter().find(|d| d.marker == marker).unwrap();
            let complement = native.hooks.cardinalities.iter().find(|d| d.marker != marker).unwrap();
            assert_eq!(primary.n, 1_000_000);
            assert_eq!(primary.filler, complement.filler);
            assert_eq!(primary.role, complement.role);
            assert_ne!(primary.min, complement.min);
            assert_eq!(complement.n, if primary.min { 999_999 } else { 1_000_001 });
            let provenance = native.hooks.definers.iter().find(|d| d.marker == marker).unwrap();
            assert_eq!(provenance.kind, if primary.min { DefinerKind::AtLeast } else { DefinerKind::AtMost });
            assert_eq!(provenance.n, Some(1_000_000));
            assert_eq!(provenance.role.as_deref(), Some(primary.role.as_str()));
            assert_eq!(provenance.operands, vec![primary.filler.clone()]);
            let negative = native.hooks.definers.iter().find(|d| d.marker == complement.marker).unwrap();
            assert_eq!(negative.kind, DefinerKind::Not);
            assert_eq!(negative.operands, vec![marker.clone()]);
            assert!(native.hooks.native_cardinalities_match_provenance());
            assert!(native.clauses.iter().any(|c| c.body.iter().any(|a|
                matches!(a, Atom::Concept(name, _) if name == "F"))));
            assert!(native.clauses.iter().any(|c| c.body.iter().any(|a|
                matches!(a, Atom::Concept(name, _) if name == "G"))));
        }
    }

    #[test]
    fn native_negative_minimum_uses_constant_size_complement() {
        let _test_env = crate::test_env::read();
        let restriction = Concept::AtLeast(
            1_000_000,
            Role::Name("r".to_string()),
            Box::new(Concept::Name("J".to_string())),
        );
        let mut native = Clausifier::new_with_native_cardinality_only(true);
        native.card = true;
        native.mark_polarity(&restriction, true);
        let marker = native.q(&restriction);
        assert_eq!(native.clauses.len(), 2);
        assert_eq!(native.hooks.cardinalities.len(), 2);
        let minimum = &native.hooks.cardinalities[0];
        let complement = &native.hooks.cardinalities[1];
        assert_eq!(minimum.marker, marker);
        assert!(minimum.min);
        assert_eq!(minimum.n, 1_000_000);
        assert!(!complement.min);
        assert_eq!(complement.n, 999_999);
        assert_eq!(minimum.role, complement.role);
        assert_eq!(minimum.filler, complement.filler);
        assert!(native.clauses.iter().any(|c| c.body.is_empty() && c.head.len() == 2));
        assert!(native.clauses.iter().any(|c| c.body.len() == 2 && c.head.is_empty()));
    }

    /// AtMost recognition (`≤n r.F ⊑ Q` via excluded middle + n+1 distinct
    /// witnesses) is emitted for negative/unseen occurrences and skipped for
    /// proven positive-only ones.
    #[test]
    fn atmost_recognition_polarity_gated() {
        let _test_env = crate::test_env::read();
        let mk = || {
            Concept::AtMost(
                1,
                Role::Name("r".to_string()),
                Box::new(Concept::Name("J".to_string())),
            )
        };
        // The excluded-middle clause `⊤ → Q ∨ NQ` marks the recognition.
        let has_recognition = |cf: &Clausifier| {
            cf.clauses.iter().any(|cl| {
                cl.body.is_empty()
                    && cl.head.len() == 2
                    && cl.head.iter().all(|a| matches!(a, Atom::Concept(..)))
            })
        };
        // positive-only: skipped
        let mut cf = Clausifier::new();
        cf.mark_polarity(&mk(), false);
        cf.q(&mk());
        assert!(
            !has_recognition(&cf),
            "positive-only ≤1 must not emit recognition"
        );
        // negative: emitted (excluded middle + 2 witnesses + 1 distinctness)
        let mut cf = Clausifier::new();
        cf.mark_polarity(&mk(), true);
        cf.q(&mk());
        assert!(has_recognition(&cf), "negative ≤1 must emit recognition");
        // unseen (no pre-pass): emitted — the conservative default
        let mut cf = Clausifier::new();
        cf.q(&mk());
        assert!(has_recognition(&cf), "unseen ≤1 must emit recognition");
    }

    impl Clausifier {
        fn sharing() -> Self {
            Clausifier { share_equal_restrictions: true, ..Clausifier::new() }
        }
    }

    /// With sharing off the clause set is the unshared one.
    #[test]
    fn equal_restrictions_keep_separate_definers_when_sharing_is_off() {
        let _test_env = crate::test_env::read();
        let r = || Role::Name("r".to_string());
        let f = || Box::new(Concept::Name("F".to_string()));
        let mut cf = Clausifier::new();
        cf.share_equal_restrictions = false;
        let p = cf.q(&Concept::AtLeast(1, r(), f()));
        assert_ne!(cf.q(&Concept::Exists(r(), f())), p);
        let before = cf.counter;
        cf.q(&Concept::AtMost(0, r(), f()));
        assert_eq!(cf.counter, before + 2, "fresh at-most and fresh complement");
    }

    /// The complement of `≤n r.F` and a source `≥(n+1) r.F` share one definer
    /// in either order, and `∃r.F` shares one with `≥1 r.F`
    /// (docs/NOMINALS-CB.md section 8).
    #[test]
    fn equal_restrictions_share_one_definer() {
        let _test_env = crate::test_env::read();
        let r = || Role::Name("r".to_string());
        let f = || Box::new(Concept::Name("F".to_string()));
        let at_most = |n| Concept::AtMost(n, r(), f());
        let at_least = |n| Concept::AtLeast(n, r(), f());
        let excluded_middle = |cf: &Clausifier, q: &str| -> Vec<String> {
            cf.clauses
                .iter()
                .filter(|cl| cl.body.is_empty() && cl.head.len() == 2)
                .flat_map(|cl| cl.head.iter())
                .filter_map(|a| match a {
                    Atom::Concept(name, _) if name != q => Some(name.clone()),
                    _ => None,
                })
                .collect()
        };
        for n in [0, 1, 2] {
            // at-least first
            let mut cf = Clausifier::sharing();
            let p = cf.q(&at_least(n + 1));
            let q = cf.q(&at_most(n));
            assert_eq!(excluded_middle(&cf, &q), vec![p.clone()], "n={n}");
            assert_eq!(cf.counter, 2, "no fresh complement for n={n}");
            // at-most first: a later at-least reuses the complement
            let mut cf = Clausifier::sharing();
            let q = cf.q(&at_most(n));
            let nq = excluded_middle(&cf, &q);
            assert_eq!(nq.len(), 1);
            assert_eq!(cf.q(&at_least(n + 1)), nq[0], "n={n}");
        }
        let mut cf = Clausifier::sharing();
        let p = cf.q(&at_least(1));
        assert_eq!(cf.q(&Concept::Exists(r(), f())), p);
        let mut cf = Clausifier::sharing();
        let p = cf.q(&Concept::Exists(r(), f()));
        assert_eq!(cf.q(&at_least(1)), p);
        // ≤0 r.F's complement is ∃r.F's definer through the ≥1 alias.
        let q = cf.q(&at_most(0));
        assert_eq!(excluded_middle(&cf, &q), vec![p]);
    }

    /// Absorption: a negation that occurs only positively (e.g. `X ⊑ ¬A`) keeps
    /// the constraint `Q ∧ A → ⊥` but drops the unguarded excluded-middle
    /// `⊤ → Q ∨ A`. Without absorption both are emitted; a negative occurrence
    /// re-enables the recognition clause.
    #[test]
    fn absorb_drops_positive_only_excluded_middle() {
        let _test_env = crate::test_env::read();
        let not_a = || Concept::Not(Box::new(Concept::Name("A".to_string())));
        let excluded_middle = |cf: &Clausifier| {
            cf.clauses.iter().any(|cl| {
                cl.body.is_empty()
                    && cl.head.len() == 2
                    && cl.head.iter().all(|a| matches!(a, Atom::Concept(..)))
            })
        };
        let constraint_clause = |cf: &Clausifier| {
            cf.clauses
                .iter()
                .any(|cl| cl.head.is_empty() && cl.body.len() == 2)
        };
        // absorption OFF: positive-only negation still emits both.
        let mut cf = Clausifier::new();
        // `Clausifier::new` reads the process-wide production setting. Other
        // frontend tests intentionally exercise route bundles in parallel, so
        // make this unit test's requested mode explicit instead of depending
        // on ambient `KM_ABSORB` timing.
        cf.absorb = false;
        cf.mark_polarity(&not_a(), false);
        cf.q(&not_a());
        assert!(excluded_middle(&cf) && constraint_clause(&cf));
        // absorption ON, positive-only: constraint kept, excluded middle dropped.
        let mut cf = Clausifier::new();
        cf.absorb = true;
        cf.mark_polarity(&not_a(), false);
        cf.q(&not_a());
        assert!(constraint_clause(&cf), "def direction Q∧A→⊥ must remain");
        assert!(!excluded_middle(&cf), "positive-only ¬A must drop ⊤→Q∨A");
        // absorption ON, also negative: excluded middle re-enabled.
        let mut cf = Clausifier::new();
        cf.absorb = true;
        cf.mark_polarity(&not_a(), false);
        cf.mark_polarity(&not_a(), true);
        cf.q(&not_a());
        assert!(excluded_middle(&cf), "negative ¬A must re-emit ⊤→Q∨A");
    }

    #[test]
    fn trigger_absorb_compiles_and_exists_antecedent() {
        let _test_env = crate::test_env::read();
        let mut cf = Clausifier::new();
        cf.trigger_absorb = true;
        let sub = mk_and([
            Concept::Name("A".into()),
            Concept::Exists(Role::Name("r".into()), Box::new(Concept::Name("B".into()))),
        ]);
        cf.mark_subclass_polarity(&sub, &Concept::Name("C".into()));
        cf.subclass_clauses(&sub, &Concept::Name("C".into()));

        let implication = cf
            .clauses
            .iter()
            .find(|cl| cl.head == vec![Atom::Concept("C".into(), var_x())])
            .expect("trigger implication");
        assert!(implication
            .body
            .contains(&Atom::Concept("A".into(), var_x())));
        let exists_marker = implication
            .body
            .iter()
            .find_map(|a| match a {
                Atom::Concept(name, term) if term == &var_x() && name.starts_with("Q_") => {
                    Some(name.clone())
                }
                _ => None,
            })
            .expect("predecessor-local existential trigger");
        assert!(cf.clauses.iter().any(|cl| {
            cl.head == vec![Atom::Concept(exists_marker.clone(), var_x())]
                && cl
                    .body
                    .iter()
                    .any(|a| matches!(a, Atom::Role(r, _, _) if r == "r"))
                && cl
                    .body
                    .iter()
                    .any(|a| matches!(a, Atom::Concept(n, Term::Var(v)) if n == "B" && v == "y"))
        }));
        assert!(!implication.body.iter().any(|a| matches!(a, Atom::Role(..))));
        assert!(!cf
            .clauses
            .iter()
            .any(|c| c.body.is_empty() && c.head.len() > 1));
    }

    /// ORE 703 witness: two existential conjuncts must be recognised in their
    /// respective successor contexts and joined through local markers at x.
    /// A single body containing `r(x,y0)` and `r(x,y1)` is not an admissible
    /// context-calculus trigger even though it is first-order equivalent.
    #[test]
    fn trigger_absorb_localises_multiple_existential_antecedents() {
        let _test_env = crate::test_env::read();
        let mut cf = Clausifier::new();
        cf.trigger_absorb = true;
        let sub = mk_and([
            Concept::Name("P".into()),
            Concept::Exists(Role::Name("r".into()), Box::new(Concept::Name("B".into()))),
            Concept::Exists(Role::Name("r".into()), Box::new(Concept::Name("D".into()))),
        ]);
        cf.mark_subclass_polarity(&sub, &Concept::Name("T".into()));
        cf.subclass_clauses(&sub, &Concept::Name("T".into()));

        let implication = cf
            .clauses
            .iter()
            .find(|cl| cl.head == vec![Atom::Concept("T".into(), var_x())])
            .expect("trigger implication");
        assert_eq!(implication.body.len(), 3);
        assert!(implication
            .body
            .iter()
            .all(|a| matches!(a, Atom::Concept(_, t) if t == &var_x())));
        assert_eq!(
            implication
                .body
                .iter()
                .filter(|a| matches!(a, Atom::Concept(n, _) if n.starts_with("Q_")))
                .count(),
            2
        );
        assert!(!cf.clauses.iter().any(|cl| {
            cl.body
                .iter()
                .filter_map(|a| match a {
                    Atom::Role(_, _, Term::Var(v)) if v.starts_with("__trig") => Some(v),
                    _ => None,
                })
                .collect::<HashSet<_>>()
                .len()
                > 1
        }));
    }

    #[test]
    fn trigger_absorb_distributes_union_antecedent() {
        let _test_env = crate::test_env::read();
        let mut cf = Clausifier::new();
        cf.trigger_absorb = true;
        let sub = mk_or([Concept::Name("A".into()), Concept::Name("B".into())]);
        cf.subclass_clauses(&sub, &Concept::Name("C".into()));
        assert_eq!(cf.clauses.len(), 2);
        assert!(cf.clauses.iter().any(|c| {
            c.body == vec![Atom::Concept("A".into(), var_x())]
                && c.head == vec![Atom::Concept("C".into(), var_x())]
        }));
        assert!(cf.clauses.iter().any(|c| {
            c.body == vec![Atom::Concept("B".into(), var_x())]
                && c.head == vec![Atom::Concept("C".into(), var_x())]
        }));
    }

    #[test]
    fn trigger_absorb_moves_negative_rhs_disjunct_into_body() {
        let _test_env = crate::test_env::read();
        let mut cf = Clausifier::new();
        cf.trigger_absorb = true;
        let sup = mk_or([
            Concept::Not(Box::new(Concept::Name("B".into()))),
            Concept::Name("C".into()),
        ]);
        cf.mark_subclass_polarity(&Concept::Name("A".into()), &sup);
        cf.subclass_clauses(&Concept::Name("A".into()), &sup);
        assert_eq!(cf.clauses.len(), 1);
        assert_eq!(
            cf.clauses[0].body,
            vec![
                Atom::Concept("A".into(), var_x()),
                Atom::Concept("B".into(), var_x())
            ]
        );
        assert_eq!(cf.clauses[0].head, vec![Atom::Concept("C".into(), var_x())]);
    }

    #[test]
    fn trigger_absorb_retains_definer_provenance() {
        let _test_env = crate::test_env::read();
        let mut cf = Clausifier::new();
        cf.trigger_absorb = true;
        let c = Concept::Exists(Role::Name("r".into()), Box::new(Concept::Name("B".into())));
        let marker = cf.q(&c);
        assert!(cf.hooks.definers.iter().any(|d| {
            d.marker == marker
                && d.kind == DefinerKind::Exists
                && d.operands == vec!["B".to_string()]
                && d.role.as_deref() == Some("r")
        }));
    }
}

// ---------------------------------------------------------------------------
// Driver (port of `normalise`)
// ---------------------------------------------------------------------------

/// Estimated peak process bytes per pairwise inequality clause
/// (`Q(x) ∧ f_i(x)=f_j(x) → ⊥`) during classification (`Vec<DLClause>` +
/// engine handoff).
pub const CLAUSAL_BYTES_PER_INEQ_CLAUSE_CLASSIFY: u64 = 1_450;

/// Estimated peak process bytes per head equality atom (`y_i = y_j`) inside a
/// single `AtMost` / recognition clause during classification.
pub const CLAUSAL_BYTES_PER_HEAD_EQ_ATOM_CLASSIFY: u64 = 620;

/// Estimated peak process bytes per linear witness clause during
/// classification.
pub const CLAUSAL_BYTES_PER_LINEAR_CLAUSE_CLASSIFY: u64 = 1_000;

/// Estimated peak CB-saturation state bytes per color-encoded cardinality
/// clause (`KM_CARDINALITY_COLORS=1`) during classification (keeps `n <= 12k`
/// within the 6.5 GiB budget while refusing `n >= 20k` before CB saturation
/// explodes in time and memory).
pub const CLAUSAL_BYTES_PER_COLOR_CLAUSE_CLASSIFY: u64 = 25_000;

/// Estimated peak process bytes per pairwise inequality clause in standalone
/// `km ofn` (streaming clause dump without an in-process reasoning engine).
pub const CLAUSAL_BYTES_PER_INEQ_CLAUSE_OFN: u64 = 560;

/// Estimated peak process bytes per head equality atom in standalone `km ofn`.
pub const CLAUSAL_BYTES_PER_HEAD_EQ_ATOM_OFN: u64 = 320;

/// Estimated peak process bytes per linear witness or role-color clause in
/// standalone `km ofn`.
pub const CLAUSAL_BYTES_PER_LINEAR_CLAUSE_OFN: u64 = 560;

/// Exact count of unordered pairs `m * (m - 1) / 2`, saturating at `u64::MAX`.
#[inline]
fn saturating_pairs(m: u64) -> u64 {
    if m < 2 {
        return 0;
    }
    let p = (u128::from(m) * u128::from(m - 1)) / 2;
    p.min(u128::from(u64::MAX)) as u64
}

/// Exact clause/atom counts and estimated memory cost (in bytes) of expanding
/// one distinct normalized cardinality restriction in clausal mode.
#[allow(clippy::too_many_arguments)]
pub fn estimate_clausal_cardinality_cost(
    is_atmost: bool,
    bound: i64,
    seen_pos: bool,
    seen_neg: bool,
    has_shared_complement: bool,
    color_cardinality: bool,
    for_classifier: bool,
) -> (u64, u64, u64, u64) {
    let eff: u64 = if is_atmost {
        (bound as u64).saturating_add(1)
    } else {
        bound as u64
    };
    if eff < 2 {
        return (0, 0, 0, 0);
    }
    let need_recognition = seen_neg || !seen_pos;
    let mut ineq_clauses: u64 = 0;
    let mut head_eq_atoms: u64 = 0;
    let mut linear_clauses: u64 = 0;

    if color_cardinality {
        let color_min_clauses = |n: u64| -> u64 {
            let witnesses = n.saturating_mul(2);
            let distinct = if n <= 7 {
                saturating_pairs(n)
            } else {
                let bits = u64::from(u64::BITS - (n - 1).leading_zeros());
                bits.saturating_mul(n.saturating_add(1))
            };
            witnesses.saturating_add(distinct)
        };
        if !is_atmost {
            // `AtLeast(n)` with `color_cardinality` (`n > 2` uses color_minimum_distinctness).
            if eff > 2 {
                linear_clauses = linear_clauses.saturating_add(color_min_clauses(eff));
            } else {
                ineq_clauses = ineq_clauses.saturating_add(saturating_pairs(eff));
                linear_clauses = linear_clauses.saturating_add(eff.saturating_mul(2));
            }
            if need_recognition {
                if eff > 2 {
                    // `color_maximum(n - 1)`: `n - 1` bucket clauses + 1 disjunction with `n - 1` heads.
                    linear_clauses = linear_clauses.saturating_add(eff);
                    head_eq_atoms = head_eq_atoms.saturating_add(eff - 1);
                } else {
                    head_eq_atoms = head_eq_atoms.saturating_add(saturating_pairs(eff));
                    linear_clauses = linear_clauses.saturating_add(1);
                }
            }
        } else {
            // `AtMost(n)` with `color_cardinality`: `color_maximum(n)` emits `n + 1` clauses.
            let n = bound as u64;
            linear_clauses = linear_clauses.saturating_add(n.saturating_add(1));
            if n >= 2 {
                head_eq_atoms = head_eq_atoms.saturating_add(n);
            }
            if need_recognition && !has_shared_complement {
                if eff > 2 {
                    linear_clauses = linear_clauses.saturating_add(color_min_clauses(eff));
                } else {
                    ineq_clauses = ineq_clauses.saturating_add(saturating_pairs(eff));
                    linear_clauses = linear_clauses.saturating_add(eff.saturating_mul(2));
                }
            }
        }
    } else if !is_atmost {
        // `AtLeast(n)`: definition emits `n*(n-1)/2` pairwise inequality clauses + `2*n` witnesses.
        let p = saturating_pairs(eff);
        ineq_clauses = ineq_clauses.saturating_add(p);
        linear_clauses = linear_clauses.saturating_add(eff.saturating_mul(2));
        if need_recognition {
            // Recognition emits 1 clause with `n*(n-1)/2` head equality atoms.
            head_eq_atoms = head_eq_atoms.saturating_add(p);
            linear_clauses = linear_clauses.saturating_add(1);
        }
    } else {
        // `AtMost(n)`: definition emits 1 clause with `(n+1)*n/2` head equality atoms.
        let p = saturating_pairs(eff);
        head_eq_atoms = head_eq_atoms.saturating_add(p);
        linear_clauses = linear_clauses.saturating_add(1);
        if need_recognition && !has_shared_complement {
            // Recognition proxy `NQ ≡ ≥(n+1)` emits `(n+1)*n/2` pairwise inequality clauses + `2*(n+1)` witnesses.
            ineq_clauses = ineq_clauses.saturating_add(p);
            linear_clauses = linear_clauses.saturating_add(eff.saturating_mul(2));
        }
    }

    let (b_ineq, b_eq, b_lin) = if for_classifier {
        (
            CLAUSAL_BYTES_PER_INEQ_CLAUSE_CLASSIFY,
            CLAUSAL_BYTES_PER_HEAD_EQ_ATOM_CLASSIFY,
            if color_cardinality {
                CLAUSAL_BYTES_PER_COLOR_CLAUSE_CLASSIFY
            } else {
                CLAUSAL_BYTES_PER_LINEAR_CLAUSE_CLASSIFY
            },
        )
    } else {
        (
            CLAUSAL_BYTES_PER_INEQ_CLAUSE_OFN,
            CLAUSAL_BYTES_PER_HEAD_EQ_ATOM_OFN,
            CLAUSAL_BYTES_PER_LINEAR_CLAUSE_OFN,
        )
    };
    let estimated_bytes = ineq_clauses
        .saturating_mul(b_ineq)
        .saturating_add(head_eq_atoms.saturating_mul(b_eq))
        .saturating_add(linear_clauses.saturating_mul(b_lin));
    (ineq_clauses, head_eq_atoms, linear_clauses, estimated_bytes)
}

/// Pre-allocation cost-based guard for cardinality restrictions before NNF /
/// clausification.
///
/// Computes the exact number of inequality clauses, head equality atoms, linear
/// witness/color clauses, and estimated memory bytes that clausal expansion
/// will allocate, and refuses cleanly (exit code 3) before allocating if the
/// estimate exceeds `budget_bytes` (or if a symbolic bound exceeds `u32::MAX`).
/// Covers object and data min/max/exact cardinalities, qualified and
/// unqualified, positive, negative, complemented, and nested occurrences in
/// both the TBox and ABox.
pub fn check_cardinality_budget(
    ontology: &Ontology,
    native_cardinality_only: bool,
    card: bool,
    color_cardinality: bool,
    for_classifier: bool,
    budget_bytes: u64,
) -> Result<(), String> {
    let clausal = !native_cardinality_only || !card;
    let symbolic_limit = i64::from(u32::MAX);
    let budget_mib = crate::mem::bytes_to_mib_ceil(budget_bytes);

    // Lazily populated only when an ontology contains a cardinality with
    // effective witness count >= 2 in clausal mode (zero heap allocation on
    // EL/Horn/small-cardinality ontologies).
    // Key: (is_atmost, bound, role, filler);
    // Value: (seen_pos, seen_neg, construct_label, reported_bound).
    type SeenMap<'a> = FxHashMap<(bool, i64, &'a Role, &'a Concept), (bool, bool, &'static str, i64)>;
    let mut seen: Option<SeenMap<'_>> = None;

    #[allow(clippy::too_many_arguments)]
    fn walk<'a>(
        c: &'a Concept,
        negated: bool,
        neg_pol: bool,
        pos_pol: bool,
        clausal: bool,
        card: bool,
        symbolic_limit: i64,
        budget_bytes: u64,
        budget_mib: u64,
        seen: &mut Option<SeenMap<'a>>,
    ) -> Result<(), String> {
        match c {
            Concept::Name(_)
            | Concept::Top
            | Concept::Bottom
            | Concept::Nominal(_)
            | Concept::HasSelf(_) => Ok(()),
            Concept::Not(b) => walk(
                b,
                !negated,
                neg_pol,
                pos_pol,
                clausal,
                card,
                symbolic_limit,
                budget_bytes,
                budget_mib,
                seen,
            ),
            Concept::And(cs) | Concept::Or(cs) => {
                for d in cs {
                    walk(
                        d,
                        negated,
                        neg_pol,
                        pos_pol,
                        clausal,
                        card,
                        symbolic_limit,
                        budget_bytes,
                        budget_mib,
                        seen,
                    )?;
                }
                Ok(())
            }
            Concept::Exists(_, f) | Concept::Forall(_, f) => walk(
                f,
                negated,
                neg_pol,
                pos_pol,
                clausal,
                card,
                symbolic_limit,
                budget_bytes,
                budget_mib,
                seen,
            ),
            Concept::AtLeast(n, r, f) => {
                if *n < 0 {
                    return Err(format!("invalid negative cardinality {n}"));
                }
                if negated && *n == 0 {
                    // `nnf_not(AtLeast(0, r, f))` simplifies directly to `Bottom`.
                    return Ok(());
                }
                let (is_atmost, bound, eff, label) = if negated {
                    // `Not(AtLeast(n, r, f))` => `AtMost(n - 1, r, nnf(f))`,
                    // which requires `(n - 1) + 1 = n` distinct witnesses.
                    (true, *n - 1, *n, "negated min cardinality")
                } else {
                    (false, *n, *n, "min cardinality")
                };
                if clausal {
                    if eff >= 2 {
                        let map = seen.get_or_insert_with(FxHashMap::default);
                        let entry = map
                            .entry((is_atmost, bound, r, f.as_ref()))
                            .or_insert((false, false, label, *n));
                        entry.0 |= pos_pol;
                        entry.1 |= neg_pol;
                    }
                } else if card
                    && (bound > symbolic_limit || (is_atmost && neg_pol && eff > symbolic_limit))
                {
                    return Err(format!(
                        "{label} {n} exceeds the symbolic cardinality limit of {symbolic_limit}"
                    ));
                }
                // `nnf` / `nnf_not` keep the filler unnegated; `mark_polarity`
                // marks cardinality fillers with both polarities.
                walk(
                    f,
                    false,
                    true,
                    true,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    seen,
                )
            }
            Concept::AtMost(n, r, f) => {
                if *n < 0 {
                    return Err(format!("invalid negative cardinality {n}"));
                }
                let Some(eff) = n.checked_add(1) else {
                    return if clausal {
                        Err(format!(
                            "clausal expansion of max cardinality {n} overflows witness count and exceeds memory budget of {budget_mib} MiB ({budget_bytes} bytes)"
                        ))
                    } else {
                        Err(format!(
                            "max cardinality {n} exceeds the symbolic cardinality limit of {symbolic_limit}"
                        ))
                    };
                };
                let (is_atmost, bound, label) = if negated {
                    // `Not(AtMost(n, r, f))` => `AtLeast(n + 1, r, nnf(f))`.
                    (false, eff, "negated max cardinality")
                } else {
                    (true, *n, "max cardinality")
                };
                if clausal {
                    if eff >= 2 {
                        let map = seen.get_or_insert_with(FxHashMap::default);
                        let entry = map
                            .entry((is_atmost, bound, r, f.as_ref()))
                            .or_insert((false, false, label, *n));
                        entry.0 |= pos_pol;
                        entry.1 |= neg_pol;
                    }
                } else if card {
                    // Positive-only `AtMost(u32::MAX)` fits in `CardMeta.n: u32`;
                    // negated or negative-polarity `AtMost(u32::MAX)` needs `n + 1` in `CardMeta`.
                    let need_eff = negated || neg_pol;
                    if bound > symbolic_limit || (need_eff && eff > symbolic_limit) {
                        return Err(format!(
                            "{label} {n} (requiring {eff} distinct witnesses) exceeds the symbolic cardinality limit of {symbolic_limit}"
                        ));
                    }
                }
                walk(
                    f,
                    false,
                    true,
                    true,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    seen,
                )
            }
        }
    }

    for ax in ontology.tbox() {
        match ax {
            Axiom::SubClassOf(sub, sup) => {
                walk(
                    sub,
                    false,
                    true,
                    false,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    &mut seen,
                )?;
                walk(
                    sup,
                    false,
                    false,
                    true,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    &mut seen,
                )?;
            }
            Axiom::EquivalentClasses(l, r) => {
                walk(
                    l,
                    false,
                    true,
                    true,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    &mut seen,
                )?;
                walk(
                    r,
                    false,
                    true,
                    true,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    &mut seen,
                )?;
            }
            Axiom::DisjointClasses(l, r) => {
                walk(
                    l,
                    false,
                    true,
                    false,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    &mut seen,
                )?;
                walk(
                    r,
                    false,
                    true,
                    false,
                    clausal,
                    card,
                    symbolic_limit,
                    budget_bytes,
                    budget_mib,
                    &mut seen,
                )?;
            }
            _ => {}
        }
    }
    for ax in ontology.abox() {
        if let Axiom::ConceptAssertion(c, _) = ax {
            // ABox concepts are not recorded in `atleast_pos`/`atmost_pos`, so
            // `define()` emits both definition and recognition clauses.
            walk(
                c,
                false,
                true,
                true,
                clausal,
                card,
                symbolic_limit,
                budget_bytes,
                budget_mib,
                &mut seen,
            )?;
        }
    }

    if let Some(map) = seen {
        let mut total_ineq: u64 = 0;
        let mut total_eq: u64 = 0;
        let mut total_lin: u64 = 0;
        let mut total_bytes: u64 = 0;
        let mut worst: Option<(&'static str, i64, u64, u64, u64, u64)> = None;

        for (&(is_atmost, bound, role, filler), &(seen_pos, seen_neg, label, reported_n)) in &map {
            // When `AtMost(n)` needs recognition (`NQ ≡ ≥(n+1)`), `Clausifier`
            // (`share_equal_restrictions = true`) shares one definer if
            // `AtLeast(n + 1, role, filler)` is also present.
            let has_shared_complement = is_atmost
                && bound
                    .checked_add(1)
                    .is_some_and(|eff| map.contains_key(&(false, eff, role, filler)));
            let (ineq, eq, lin, est_bytes) = estimate_clausal_cardinality_cost(
                is_atmost,
                bound,
                seen_pos,
                seen_neg,
                has_shared_complement,
                color_cardinality,
                for_classifier,
            );
            total_ineq = total_ineq.saturating_add(ineq);
            total_eq = total_eq.saturating_add(eq);
            total_lin = total_lin.saturating_add(lin);
            total_bytes = total_bytes.saturating_add(est_bytes);
            if worst.map_or(true, |(_, prev_n, _, _, _, prev_b)| {
                (est_bytes, reported_n) > (prev_b, prev_n)
            }) {
                worst = Some((label, reported_n, ineq, eq, lin, est_bytes));
            }
        }

        if let Some((label, n, ineq, eq, lin, est_bytes)) = worst {
            if est_bytes > budget_bytes {
                let est_mib = crate::mem::bytes_to_mib_ceil(est_bytes);
                return Err(format!(
                    "clausal expansion of {label} {n} ({ineq} inequality clauses, {eq} head equality atoms, {lin} linear clauses; estimated {est_mib} MiB) exceeds memory budget of {budget_mib} MiB ({budget_bytes} bytes)"
                ));
            }
            if total_bytes > budget_bytes {
                let total_mib = crate::mem::bytes_to_mib_ceil(total_bytes);
                return Err(format!(
                    "cumulative clausal expansion of cardinality restrictions (largest: {label} {n}; total {total_ineq} inequality clauses, {total_eq} head equality atoms, {total_lin} linear clauses; estimated {total_mib} MiB) exceeds memory budget of {budget_mib} MiB ({budget_bytes} bytes)"
                ));
            }
        }
    }
    Ok(())
}

/// Returns `(tbox_clauses, abox_clauses, hooks)`.
pub fn normalise(ontology: &Ontology) -> (Vec<DLClause>, Vec<DLClause>, GroundHooks) {
    normalise_with_native_cardinality(ontology, false)
}

/// Checked symbolic-bound normalization for a future certified native worker.
/// This does not authorize classification or ordinary CB/EL consumption.
/// In particular, synthetic functionality bounds without matching provenance
/// are declined rather than admitted through the source correspondence gate.
pub fn normalise_symbolic_cardinality(
    ontology: &Ontology,
) -> Result<(Vec<DLClause>, Vec<DLClause>, GroundHooks), String> {
    if std::env::var_os("KM_NO_HT_CARD").is_some() {
        return Err("symbolic cardinality requires native bound metadata".into());
    }
    let budget_bytes = crate::mem::expansion_memory_budget_bytes();
    check_cardinality_budget(ontology, true, true, false, true, budget_bytes)?;
    let output = normalise_with_native_cardinality(ontology, true);
    if !output.2.native_cardinalities_match_provenance() {
        return Err("symbolic cardinality metadata does not match definer provenance".into());
    }
    Ok(output)
}

/// Guarded entry point for frontend normalization: estimates real clausal
/// expansion memory cost and refuses cleanly before allocating when the
/// estimate exceeds [`crate::mem::expansion_memory_budget_bytes`].
pub fn try_normalise_with_native_cardinality(
    ontology: &Ontology,
    native_cardinality_only: bool,
) -> Result<(Vec<DLClause>, Vec<DLClause>, GroundHooks), String> {
    try_normalise_with_native_cardinality_for(ontology, native_cardinality_only, true)
}

/// Guarded entry point distinguishing in-process classification (`for_classifier
/// = true`) from standalone `km ofn` clause dumps (`for_classifier = false`).
pub fn try_normalise_with_native_cardinality_for(
    ontology: &Ontology,
    native_cardinality_only: bool,
    for_classifier: bool,
) -> Result<(Vec<DLClause>, Vec<DLClause>, GroundHooks), String> {
    let card = std::env::var_os("KM_NO_HT_CARD").is_none();
    let color_cardinality = std::env::var_os("KM_CARDINALITY_COLORS").is_some();
    let budget_bytes = crate::mem::expansion_memory_budget_bytes();
    check_cardinality_budget(
        ontology,
        native_cardinality_only,
        card,
        color_cardinality,
        for_classifier,
        budget_bytes,
    )?;
    Ok(normalise_with_native_cardinality(
        ontology,
        native_cardinality_only,
    ))
}

/// Normalize while handing qualified number restrictions to the selected
/// native SHOQ consumer through `CardMeta`. This representation omits only the
/// redundant witness/distinctness expansion. Recognition uses complementary
/// native number restrictions and marker clauses for exact provenance.
pub fn normalise_with_native_cardinality(
    ontology: &Ontology,
    native_cardinality_only: bool,
) -> (Vec<DLClause>, Vec<DLClause>, GroundHooks) {
    let mut clausifier = Clausifier::new_with_native_cardinality_only(native_cardinality_only);
    let x = var_x();
    let y = var_y();

    // Polarity pre-pass. `nnf_cow` borrows every axiom side that already is
    // in negation normal form (all of them on an EL ontology), so the two
    // passes below no longer deep-copy each source concept twice.
    for ax in ontology.tbox() {
        match ax {
            Axiom::SubClassOf(sub, sup) => {
                let s = nnf_cow(sub);
                let p = nnf_cow(sup);
                clausifier.mark_subclass_polarity(&s, &p);
            }
            Axiom::EquivalentClasses(l, r) => {
                let nl = nnf_cow(l);
                let nr = nnf_cow(r);
                clausifier.mark_subclass_polarity(&nl, &nr);
                clausifier.mark_subclass_polarity(&nr, &nl);
            }
            Axiom::DisjointClasses(l, r) => {
                let conj = mk_and([nnf(l), nnf(r)]);
                clausifier.mark_subclass_polarity(&conj, &Concept::Bottom);
            }
            _ => {}
        }
    }

    // TBox.
    let capture_source_axioms =
        clausifier.trigger_absorb || (clausifier.native_cardinality_only && clausifier.card);
    clausifier.hooks.source_axioms_complete = capture_source_axioms;
    let mut expected_tbox_axioms = 0usize;
    for ax in ontology.tbox() {
        match ax {
            Axiom::SubClassOf(sub, sup) => {
                expected_tbox_axioms += 1;
                let s = nnf_cow(sub);
                let p = nnf_cow(sup);
                if capture_source_axioms {
                    clausifier
                        .hooks
                        .source_axioms
                        .push(crate::json_io::SourceAxiomMeta {
                            kind: crate::json_io::SourceAxiomKind::SubClass,
                            left: s.clone().into_owned(),
                            right: p.clone().into_owned(),
                        });
                }
                clausifier.subclass_clauses(&s, &p);
            }
            Axiom::EquivalentClasses(l, r) => {
                expected_tbox_axioms += 1;
                let nl = nnf_cow(l);
                let nr = nnf_cow(r);
                if capture_source_axioms {
                    clausifier
                        .hooks
                        .source_axioms
                        .push(crate::json_io::SourceAxiomMeta {
                            kind: crate::json_io::SourceAxiomKind::Equivalent,
                            left: nl.clone().into_owned(),
                            right: nr.clone().into_owned(),
                        });
                }
                clausifier.subclass_clauses(&nl, &nr);
                clausifier.subclass_clauses(&nr, &nl);
            }
            Axiom::DisjointClasses(l, r) => {
                expected_tbox_axioms += 1;
                let nl = nnf(l);
                let nr = nnf(r);
                if capture_source_axioms {
                    clausifier
                        .hooks
                        .source_axioms
                        .push(crate::json_io::SourceAxiomMeta {
                            kind: crate::json_io::SourceAxiomKind::Disjoint,
                            left: nl.clone(),
                            right: nr.clone(),
                        });
                }
                let conj = mk_and([nl, nr]);
                clausifier.subclass_clauses(&conj, &Concept::Bottom);
            }
            other => {
                debug_assert!(
                    false,
                    "unexpected axiom variant in ontology.tbox(): {other:?}"
                );
            }
        }
    }
    if capture_source_axioms {
        assert_eq!(
            clausifier.hooks.source_axioms.len(),
            expected_tbox_axioms,
            "source_axioms must capture every normalized ontology.tbox() axiom"
        );
    }

    // RBox.
    for ax in ontology.rbox() {
        match ax {
            Axiom::RoleInclusion(sub, sup) => {
                clausifier.clauses.push(clause(
                    [Atom::Role(sub.clone(), x.clone(), y.clone())],
                    [Atom::Role(sup.clone(), x.clone(), y.clone())],
                ));
            }
            Axiom::RoleChain(chain, sup) => {
                debug_assert!(chain.len() >= 2, "parser rejects short role chains");
                // Center the binary join on its shared variable. Both body
                // roles must mention x for the CB normal-form loader. This is
                // alpha-renaming of the same universally quantified axiom.
                let x0 = Term::Var("y".to_string());
                let x1 = Term::Var("x".to_string());
                let x2 = Term::Var("z1".to_string());
                let mut suffix = chain[chain.len() - 1].clone();
                for role in chain[1..chain.len() - 1].iter().rev() {
                    let combined = clausifier.fresh_chain_role();
                    clausifier.clauses.push(clause(
                        [
                            Atom::Role(role.clone(), x0.clone(), x1.clone()),
                            Atom::Role(suffix, x1.clone(), x2.clone()),
                        ],
                        [Atom::Role(combined.clone(), x0.clone(), x2.clone())],
                    ));
                    suffix = combined;
                }
                clausifier.clauses.push(clause(
                    [
                        Atom::Role(chain[0].clone(), x0.clone(), x1.clone()),
                        Atom::Role(suffix, x1, x2.clone()),
                    ],
                    [Atom::Role(sup.clone(), x0, x2)],
                ));
            }
            Axiom::TransitiveRole(role) => {
                // Like a binary RoleChain, center the shared join on x.
                // The old R(x,y), R(y,z) body was rejected by the CB loader
                // whenever ABox consumers required retaining this axiom.
                let z = Term::Var("z1".to_string());
                clausifier.clauses.push(clause(
                    [
                        Atom::Role(role.clone(), y.clone(), x.clone()),
                        Atom::Role(role.clone(), x.clone(), z.clone()),
                    ],
                    [Atom::Role(role.clone(), y.clone(), z)],
                ));
            }
            Axiom::SymmetricRole(role) => {
                clausifier.hooks.symmetric_roles.push(role.clone());
                clausifier.clauses.push(clause(
                    [Atom::Role(role.clone(), x.clone(), y.clone())],
                    [Atom::Role(role.clone(), y.clone(), x.clone())],
                ));
            }
            Axiom::AsymmetricRole(role) => {
                clausifier.clauses.push(constraint([
                    Atom::Role(role.clone(), x.clone(), y.clone()),
                    Atom::Role(role.clone(), y.clone(), x.clone()),
                ]));
            }
            Axiom::IrreflexiveRole(role) => {
                clausifier.clauses.push(constraint([Atom::Role(
                    role.clone(),
                    x.clone(),
                    x.clone(),
                )]));
            }
            Axiom::ReflexiveRole(role) => {
                clausifier
                    .clauses
                    .push(fact([Atom::Role(role.clone(), x.clone(), x.clone())]));
            }
            Axiom::FunctionalRole(role) => {
                let y0 = Term::Var("y0".to_string());
                let y1 = Term::Var("y1".to_string());
                clausifier.clauses.push(clause(
                    [
                        Atom::Role(role.clone(), x.clone(), y0.clone()),
                        Atom::Role(role.clone(), x.clone(), y1.clone()),
                    ],
                    [Atom::Eq(y0, y1)],
                ));
                // KM_HT_CARD_FN (opt-in): functionality is `⊤ ⊑ ≤1 R.⊤`, i.e. a
                // first-class atmost anchored on every node (Konclude folds it with
                // applyATMOSTRule; the raw Eq-head clause above cannot fold the
                // model). Marker == filler == a fresh universal concept asserted as
                // a ⊤-fact: every node carries the marker (installs the ≤1) and
                // every R-successor carries the filler (counts toward the bound).
                // The Eq clause stays — the CB engine consumes it, and on the HT
                // it is redundant-but-sound alongside the card rule. Gated opt-in:
                // tagging makes EVERY functional-role ontology card-routable
                // (spawns the card HT arm + disables emelim there), which needs its
                // own corpus validation before any default flip.
                if clausifier.card && std::env::var_os("KM_HT_CARD_FN").is_some() {
                    let qf = format!("Q_fn_{}", role);
                    clausifier
                        .clauses
                        .push(fact([Atom::Concept(qf.clone(), x.clone())]));
                    clausifier
                        .hooks
                        .cardinalities
                        .push(crate::json_io::CardMeta {
                            marker: qf.clone(),
                            min: false,
                            n: 1,
                            role: role.clone(),
                            filler: qf,
                        });
                }
            }
            Axiom::InverseFunctionalRole(role) => {
                let y0 = Term::Var("y0".to_string());
                let y1 = Term::Var("y1".to_string());
                clausifier.clauses.push(clause(
                    [
                        Atom::Role(role.clone(), y0.clone(), x.clone()),
                        Atom::Role(role.clone(), y1.clone(), x.clone()),
                    ],
                    [Atom::Eq(y0, y1)],
                ));
            }
            Axiom::InverseRoles(role, inverse) => {
                clausifier.link_inverse(role, inverse);
            }
            Axiom::DisjointRoles(l, r) => {
                clausifier.clauses.push(constraint([
                    Atom::Role(l.clone(), x.clone(), y.clone()),
                    Atom::Role(r.clone(), x.clone(), y.clone()),
                ]));
            }
            _ => {}
        }
    }

    // ABox.
    let mut abox_clauses: Vec<DLClause> = Vec::new();
    for ax in ontology.abox() {
        match ax {
            Axiom::ConceptAssertion(concept, individual) => {
                clausifier.register_abox_individual(individual);
                let ind = Term::Ind(individual.clone());
                let nc = nnf_cow(concept);
                let q = clausifier.q(&nc);
                abox_clauses.push(fact([Atom::Concept(q, ind)]));
            }
            Axiom::RoleAssertion(role, source, target) => {
                clausifier.register_abox_individual(source);
                clausifier.register_abox_individual(target);
                abox_clauses.push(fact([Atom::Role(
                    role.clone(),
                    Term::Ind(source.clone()),
                    Term::Ind(target.clone()),
                )]));
            }
            Axiom::NegativeRoleAssertion(role, source, target) => {
                // Exact ground constraint ¬R(a,b).  It enters the ordinary
                // clause set only under KM_NOMINALS (augment keeps ABox clauses
                // in that mode), so the default TBox stream stays unchanged.
                // The typed HT view removes this exact shape only after matching
                // it to the independently certified source payload.
                clausifier.register_abox_individual(source);
                clausifier.register_abox_individual(target);
                abox_clauses.push(constraint([Atom::Role(
                    role.clone(),
                    Term::Ind(source.clone()),
                    Term::Ind(target.clone()),
                )]));
            }
            Axiom::SameIndividual(l, r) => {
                clausifier.register_abox_individual(l);
                clausifier.register_abox_individual(r);
                abox_clauses.push(fact([Atom::Eq(Term::Ind(l.clone()), Term::Ind(r.clone()))]));
            }
            Axiom::DifferentIndividuals(l, r) => {
                clausifier.register_abox_individual(l);
                clausifier.register_abox_individual(r);
                abox_clauses.push(constraint([Atom::Eq(
                    Term::Ind(l.clone()),
                    Term::Ind(r.clone()),
                )]));
            }
            _ => {}
        }
    }

    // Polarity encoding of complement definers (docs/NOMINALS-CB.md section 11,
    // `lean/ContextCalculus/PolarityDefiners.lean`).
    if std::env::var_os("KM_NO_POLARITY_DEFINERS").is_none() {
        let pairs = std::mem::take(&mut clausifier.not_definers);
        polarity_definers(&mut clausifier.clauses, &mut abox_clauses, &pairs);
    }

    if super::el_front::enabled() {
        clausifier.hooks.el_front_definers = clausifier
            .reified
            .iter()
            .map(|(c, q)| (q.clone(), c.clone()))
            .collect();
    }
    (clausifier.clauses, abox_clauses, clausifier.hooks)
}

/// What [`polarity_definers`] changed.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PolarityReport {
    /// Complement definers that passed the gate, in processing order.
    pub definers: Vec<String>,
    /// Excluded-middle clauses `→ Q(x) ∨ A(x)` removed.
    pub dropped: usize,
    /// Complement constraints `N(v) ∧ Q(v) → ⊥` rewritten to `N(v) → A(v)`.
    pub rewritten: usize,
}

/// `Q(v) ∧ A(v)` or `Q(v) ∨ A(v)`: exactly the two concept atoms `Q`, `A`
/// (either order) on one variable. `Lean: isPair`.
fn is_pair(atoms: &[Atom], q: &str, a: &str) -> bool {
    match atoms {
        [Atom::Concept(c1, Term::Var(v1)), Atom::Concept(c2, Term::Var(v2))] => {
            v1 == v2 && ((c1 == q && c2 == a) || (c1 == a && c2 == q))
        }
        _ => false,
    }
}

/// The definition clause `Q(v) ∧ A(v) → ⊥` of `Q ≡ ¬A` (`Lean: isDefClause`).
fn is_def_clause(c: &DLClause, q: &str, a: &str) -> bool {
    c.head.is_empty() && is_pair(&c.body, q, a)
}

/// The excluded middle `→ Q(v) ∨ A(v)` of `Q ≡ ¬A` (`Lean: isEMClause`).
fn is_em_clause(c: &DLClause, q: &str, a: &str) -> bool {
    c.body.is_empty() && is_pair(&c.head, q, a)
}

/// A complement constraint `N(v) ∧ Q(v) → ⊥` (either order, `N ∉ {Q, A}`):
/// its `N` and `v` (`Lean: targetOf`).
fn target_of<'c>(c: &'c DLClause, q: &str, a: &str) -> Option<(&'c str, &'c Term)> {
    if !c.head.is_empty() {
        return None;
    }
    match c.body.as_slice() {
        [Atom::Concept(c1, t1 @ Term::Var(v1)), Atom::Concept(c2, Term::Var(v2))] if v1 == v2 => {
            if c2 == q && c1 != q && c1 != a {
                Some((c1, t1))
            } else if c1 == q && c2 != q && c2 != a {
                Some((c2, t1))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn body_mentions(c: &DLClause, q: &str) -> bool {
    c.body.iter().any(|atom| matches!(atom, Atom::Concept(name, _) if name == q))
}

/// Plaisted-Greenbaum encoding of complement definers, applied to the whole
/// clause set (`parts`: the TBox clauses, then the ABox clauses).
///
/// For each `(Q, A)` in order, where the clausifier introduced `Q ≡ ¬A` with
/// the definition clause `Q ∧ A → ⊥` and the excluded middle `→ Q ∨ A`, the
/// gate accepts when both clauses are present, `Q ≠ A`, and every clause
/// whose body mentions `Q` is the definition clause or a complement
/// constraint `N(v) ∧ Q(v) → ⊥` (`N ∉ {Q, A}`), that is, `Q` occurs only
/// positively apart from its definition and those constraints. On
/// acceptance every complement constraint becomes `N(v) → A(v)` and every
/// excluded middle of the pair is removed. The gate is evaluated on the
/// clause set as left by the previous pairs.
///
/// Exactness (`PolarityDefiners.step_answers`): every model of the input is a
/// model of the output, and a model `J` of the output becomes a model of the
/// input by reinterpreting `Q` as the complement of `A`, which enlarges `Q`
/// (the definition clause stays in the output) and changes no other symbol.
/// `Q` is a fresh definer, outside the named signature, so consistency,
/// unsatisfiable named classes and subsumptions between named classes are
/// unchanged.
pub fn polarity_definers(
    tbox: &mut Vec<DLClause>,
    abox: &mut Vec<DLClause>,
    pairs: &[(String, String)],
) -> PolarityReport {
    let mut report = PolarityReport::default();
    if pairs.is_empty() {
        return report;
    }
    let names: FxHashSet<&str> = pairs.iter().map(|(q, _)| q.as_str()).collect();
    // Body occurrences and excluded-middle candidates of every candidate `Q`,
    // as (part, index). A rewrite only removes `Q` from one body and adds no
    // body atom, so the body index stays a superset of the current
    // occurrences; every use re-reads the clause.
    let mut body_occ: FxHashMap<String, Vec<(usize, usize)>> = FxHashMap::default();
    let mut em_occ: FxHashMap<String, Vec<(usize, usize)>> = FxHashMap::default();
    for (part, clauses) in [&*tbox, &*abox].into_iter().enumerate() {
        for (index, c) in clauses.iter().enumerate() {
            for atom in &c.body {
                if let Atom::Concept(name, _) = atom {
                    if names.contains(name.as_str()) {
                        let entry = body_occ.entry(name.clone()).or_default();
                        if entry.last() != Some(&(part, index)) {
                            entry.push((part, index));
                        }
                    }
                }
            }
            if c.body.is_empty() && c.head.len() == 2 {
                for atom in &c.head {
                    if let Atom::Concept(name, _) = atom {
                        if names.contains(name.as_str()) {
                            em_occ.entry(name.clone()).or_default().push((part, index));
                        }
                    }
                }
            }
        }
    }
    let mut removed = [vec![false; tbox.len()], vec![false; abox.len()]];
    let empty = Vec::new();
    for (q, a) in pairs {
        if q == a {
            continue;
        }
        let parts = [&*tbox, &*abox];
        let get = |(part, index): (usize, usize)| &parts[part][index];
        let occurrences = body_occ.get(q).unwrap_or(&empty);
        let ems: Vec<(usize, usize)> = em_occ
            .get(q)
            .unwrap_or(&empty)
            .iter()
            .copied()
            .filter(|&(part, index)| !removed[part][index] && is_em_clause(get((part, index)), q, a))
            .collect();
        if ems.is_empty() {
            continue;
        }
        let mut has_def = false;
        let mut targets = Vec::new();
        let mut accepted = true;
        for &at in occurrences {
            let c = get(at);
            if !body_mentions(c, q) {
                continue;
            }
            if is_def_clause(c, q, a) {
                has_def = true;
            } else if let Some((n, v)) = target_of(c, q, a) {
                targets.push((at, n.to_string(), v.clone()));
            } else {
                accepted = false;
                break;
            }
        }
        if !accepted || !has_def {
            continue;
        }
        for ((part, index), n, v) in targets {
            let c = if part == 0 { &mut tbox[index] } else { &mut abox[index] };
            *c = clause([Atom::Concept(n, v.clone())], [Atom::Concept(a.clone(), v)]);
            report.rewritten += 1;
        }
        for (part, index) in ems {
            removed[part][index] = true;
            report.dropped += 1;
        }
        report.definers.push(q.clone());
    }
    for (part, clauses) in [tbox, abox].into_iter().enumerate() {
        if removed[part].iter().any(|&r| r) {
            let mut index = 0;
            clauses.retain(|_| {
                let keep = !removed[part][index];
                index += 1;
                keep
            });
        }
    }
    report
}

#[cfg(test)]
mod chain_compilation_tests {
    use super::*;

    #[test]
    fn long_role_chain_is_compiled_right_associatively() {
        let _test_env = crate::test_env::read();
        let mut ontology = Ontology::new();
        ontology.add(Axiom::RoleChain(
            vec!["r".into(), "s".into(), "t".into(), "u".into()],
            "v".into(),
        ));
        let (clauses, abox, hooks) = normalise(&ontology);
        assert_eq!(clauses.len(), 3);
        let role_names = |clause: &DLClause| -> (Vec<String>, String) {
            let body = clause
                .body
                .iter()
                .map(|atom| match atom {
                    Atom::Role(role, _, _) => role.clone(),
                    _ => panic!("chain body contains a non-role atom"),
                })
                .collect();
            let head = match clause.head.as_slice() {
                [Atom::Role(role, _, _)] => role.clone(),
                _ => panic!("chain head is not one role atom"),
            };
            (body, head)
        };
        assert_eq!(
            role_names(&clauses[0]),
            (vec!["t".into(), "u".into()], "__chain__0".into())
        );
        assert_eq!(
            role_names(&clauses[1]),
            (vec!["__chain__0".into(), "s".into()], "__chain__1".into())
        );
        assert_eq!(
            role_names(&clauses[2]),
            (vec!["__chain__1".into(), "r".into()], "v".into())
        );
        let augmented = crate::frontend::preprocess::augment(clauses, &abox, &hooks);
        let retained = augmented
            .iter()
            .filter(|clause| {
                clause.body.iter().chain(&clause.head).any(
                    |atom| matches!(atom, Atom::Role(role, _, _) if role.starts_with("__chain__")),
                )
            })
            .count();
        assert_eq!(retained, 3, "preprocessing filtered a certified chain rule");
    }
}

#[cfg(test)]
mod nnf_cow_tests {
    use super::*;
    use crate::frontend::iri::IriRegistry;
    use crate::frontend::parse;

    fn name(n: &str) -> Concept {
        Concept::Name(n.to_string())
    }
    fn role(r: &str) -> Role {
        Role::Name(r.to_string())
    }
    fn not(c: Concept) -> Concept {
        Concept::Not(Box::new(c))
    }
    fn some(r: &str, c: Concept) -> Concept {
        Concept::Exists(role(r), Box::new(c))
    }
    fn all(r: &str, c: Concept) -> Concept {
        Concept::Forall(role(r), Box::new(c))
    }
    fn at_least(n: i64, r: &str, c: Concept) -> Concept {
        Concept::AtLeast(n, role(r), Box::new(c))
    }
    fn at_most(n: i64, r: &str, c: Concept) -> Concept {
        Concept::AtMost(n, role(r), Box::new(c))
    }
    /// Raw set constructors bypass `mk_and`/`mk_or`, so they can build the
    /// degenerate shapes (constants, singletons, same-kind nesting) whose
    /// normal form differs from the input.
    fn raw_and(cs: impl IntoIterator<Item = Concept>) -> Concept {
        Concept::And(cs.into_iter().collect())
    }
    fn raw_or(cs: impl IntoIterator<Item = Concept>) -> Concept {
        Concept::Or(cs.into_iter().collect())
    }

    /// Every constructor at both polarities plus the degenerate set shapes.
    fn family() -> Vec<Concept> {
        let a = || name("A");
        let b = || name("B");
        let leaves = vec![
            a(),
            Concept::Top,
            Concept::Bottom,
            Concept::Nominal("i".into()),
            Concept::HasSelf(role("r")),
        ];
        let mut out = leaves.clone();
        for leaf in &leaves {
            out.push(not(leaf.clone()));
            out.push(not(not(leaf.clone())));
            out.push(some("r", leaf.clone()));
            out.push(all("r", leaf.clone()));
            out.push(not(some("r", leaf.clone())));
            out.push(not(all("r", leaf.clone())));
        }
        out.extend([
            mk_and([a(), b()]),
            mk_or([a(), b()]),
            not(mk_and([a(), b()])),
            not(mk_or([a(), not(b())])),
            mk_and([a(), some("r", mk_or([b(), not(a())]))]),
            mk_and([a(), mk_or([b(), mk_and([a(), name("C")])])]),
            some("r", mk_and([a(), some("s", b())])),
            all("r", not(mk_and([a(), b()]))),
            at_least(0, "r", a()),
            at_least(2, "r", a()),
            at_most(1, "r", not(a())),
            not(at_least(0, "r", a())),
            not(at_least(3, "r", a())),
            not(at_most(2, "r", mk_and([a(), b()]))),
            Concept::Exists(Role::Inverse("r".into()), Box::new(a())),
            Concept::Forall(Role::Universal, Box::new(not(a()))),
            // Degenerate sets: `nnf` re-normalises them through `mk_and`/`mk_or`.
            raw_and([a(), Concept::Top]),
            raw_and([a(), Concept::Bottom]),
            raw_and([a()]),
            raw_and([]),
            raw_or([a(), Concept::Bottom]),
            raw_or([a(), Concept::Top]),
            raw_or([b()]),
            raw_or([]),
            raw_and([raw_and([a(), b()]), name("C")]),
            raw_or([raw_or([a(), b()]), name("C")]),
            raw_and([raw_or([a()]), b()]),
            raw_and([a(), raw_and([b(), Concept::Top])]),
            some("r", raw_and([a()])),
            not(raw_and([a(), Concept::Top])),
        ]);
        out
    }

    #[test]
    fn nnf_cow_is_nnf_on_every_family_member() {
        let _test_env = crate::test_env::read();
        for c in family() {
            let cow = nnf_cow(&c);
            assert_eq!(*cow, nnf(&c), "{c:?}");
            if let Cow::Borrowed(borrowed) = &cow {
                assert_eq!(*borrowed, &c);
            }
        }
    }

    #[test]
    fn a_negation_normal_form_is_always_its_own_fixpoint() {
        let _test_env = crate::test_env::read();
        // Structural induction witness: the output of `nnf` never needs a copy.
        for c in family() {
            let normal = nnf(&c);
            assert!(
                matches!(nnf_cow(&normal), Cow::Borrowed(_)),
                "nnf output must be borrowed: {normal:?}"
            );
            assert!(matches!(nnf_cow(&nnf(&normal)), Cow::Borrowed(_)));
        }
    }

    #[test]
    fn transformed_shapes_are_owned() {
        let _test_env = crate::test_env::read();
        let a = || name("A");
        for c in [
            not(not(a())),
            not(mk_and([a(), name("B")])),
            not(some("r", a())),
            not(at_least(2, "r", a())),
            raw_and([a(), Concept::Top]),
            raw_or([a()]),
            raw_and([raw_and([a(), name("B")]), name("C")]),
            some("r", raw_and([a()])),
        ] {
            assert!(matches!(nnf_cow(&c), Cow::Owned(_)), "{c:?}");
            assert_ne!(*nnf_cow(&c), c);
        }
    }

    #[test]
    fn parser_built_el_axioms_take_the_borrowed_path() {
        let _test_env = crate::test_env::read();
        let text = "Ontology(\
            SubClassOf(<http://e#A> ObjectSomeValuesFrom(<http://e#r> <http://e#B>)) \
            SubClassOf(ObjectIntersectionOf(<http://e#A> <http://e#B>) <http://e#C>) \
            EquivalentClasses(<http://e#D> ObjectIntersectionOf(<http://e#A> \
                ObjectSomeValuesFrom(<http://e#r> ObjectIntersectionOf(<http://e#B> <http://e#C>)))) \
            DisjointClasses(<http://e#A> <http://e#C>) \
            SubClassOf(<http://e#E> ObjectComplementOf(ObjectSomeValuesFrom(<http://e#r> <http://e#A>))))";
        let mut reg = IriRegistry::new();
        let ontology = parse::parse_axioms(&mut reg, text).expect("parse");
        let mut borrowed = 0;
        let mut owned = 0;
        for axiom in ontology.tbox() {
            let sides = match axiom {
                Axiom::SubClassOf(l, r)
                | Axiom::EquivalentClasses(l, r)
                | Axiom::DisjointClasses(l, r) => [l, r],
                _ => unreachable!(),
            };
            for side in sides {
                match nnf_cow(side) {
                    Cow::Borrowed(_) => borrowed += 1,
                    Cow::Owned(_) => owned += 1,
                }
            }
        }
        // Only the negated existential is rewritten; every EL side is shared.
        assert_eq!((borrowed, owned), (9, 1));
    }

    #[test]
    fn normalisation_output_is_unchanged_by_the_shared_path() {
        let _test_env = crate::test_env::read();
        // The driver must emit the same clause set whether or not its inputs
        // are shared: compare against a run over pre-normalised (owned) copies.
        let text = "Ontology(\
            SubClassOf(<http://e#A> ObjectSomeValuesFrom(<http://e#r> <http://e#B>)) \
            SubClassOf(ObjectSomeValuesFrom(<http://e#r> <http://e#B>) <http://e#C>) \
            EquivalentClasses(<http://e#D> ObjectIntersectionOf(<http://e#A> <http://e#C>)) \
            DisjointClasses(<http://e#A> <http://e#C>) \
            SubClassOf(<http://e#E> ObjectComplementOf(ObjectAllValuesFrom(<http://e#r> <http://e#A>))) \
            SubClassOf(<http://e#F> ObjectMaxCardinality(1 <http://e#r> <http://e#A>)) \
            ClassAssertion(ObjectComplementOf(<http://e#A>) <http://e#i>))";
        let mut reg = IriRegistry::new();
        let ontology = parse::parse_axioms(&mut reg, text).expect("parse");
        let mut normalised = Ontology::new();
        for axiom in ontology
            .tbox()
            .chain(ontology.rbox())
            .chain(ontology.abox())
        {
            normalised.add(match axiom {
                Axiom::SubClassOf(l, r) => Axiom::SubClassOf(nnf(l), nnf(r)),
                Axiom::EquivalentClasses(l, r) => Axiom::EquivalentClasses(nnf(l), nnf(r)),
                Axiom::DisjointClasses(l, r) => Axiom::DisjointClasses(nnf(l), nnf(r)),
                Axiom::ConceptAssertion(c, i) => Axiom::ConceptAssertion(nnf(c), i.clone()),
                other => other.clone(),
            });
        }
        let (tbox, abox, _) = normalise(&ontology);
        let (tbox_ref, abox_ref, _) = normalise(&normalised);
        assert_eq!(tbox, tbox_ref);
        assert_eq!(abox, abox_ref);
        assert!(tbox.len() > 10);
    }
}

#[cfg(test)]
thread_local! {
    /// Test-only, thread-local stand-in for `KM_TRIGGER_ABSORB`, so library
    /// tests can build the production source-mode bridge input without
    /// mutating the process environment seen by concurrently running tests.
    pub(crate) static TEST_TRIGGER_ABSORB: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
fn test_trigger_absorb() -> bool {
    TEST_TRIGGER_ABSORB.with(|flag| flag.get())
}

#[cfg(not(test))]
#[inline(always)]
fn test_trigger_absorb() -> bool {
    false
}

#[cfg(test)]
mod polarity_definer_tests {
    use super::*;

    fn c(name: &str, v: &str) -> Atom {
        Atom::Concept(name.to_string(), Term::Var(v.to_string()))
    }

    /// The Lean definitions of `PolarityDefiners.lean`, transcribed literally
    /// (`gate`, `rewrite`, `transform`, `run`) over one clause list.
    /// The predicates are restated here from their Lean meaning (two atoms
    /// as a set), independently of the production helpers.
    mod reference {
        use super::super::*;

        fn on(atoms: &[Atom], name: &str, v: &Term) -> bool {
            atoms.contains(&Atom::Concept(name.to_string(), v.clone()))
        }

        fn vars(atoms: &[Atom]) -> Vec<Term> {
            atoms
                .iter()
                .filter_map(|atom| match atom {
                    Atom::Concept(_, t @ Term::Var(_)) => Some(t.clone()),
                    _ => None,
                })
                .collect()
        }

        /// Exactly `{Q(v), A(v)}` for one variable `v` (`Q ≠ A`).
        fn pair(atoms: &[Atom], q: &str, a: &str) -> bool {
            q != a && atoms.len() == 2 && vars(atoms).iter().any(|v| on(atoms, q, v) && on(atoms, a, v))
        }

        pub fn is_def(c: &DLClause, q: &str, a: &str) -> bool {
            c.head.is_empty() && pair(&c.body, q, a)
        }

        pub fn is_em(c: &DLClause, q: &str, a: &str) -> bool {
            c.body.is_empty() && pair(&c.head, q, a)
        }

        /// `{N(v), Q(v)} → ⊥` with `N ∉ {Q, A}`.
        pub fn target(c: &DLClause, q: &str, a: &str) -> Option<(String, Term)> {
            if !c.head.is_empty() || c.body.len() != 2 {
                return None;
            }
            for v in vars(&c.body) {
                if !on(&c.body, q, &v) {
                    continue;
                }
                for atom in &c.body {
                    if let Atom::Concept(n, t) = atom {
                        if t == &v && n != q && n != a {
                            return Some((n.clone(), v.clone()));
                        }
                    }
                }
            }
            None
        }

        fn mentions(c: &DLClause, q: &str) -> bool {
            c.body.iter().any(|atom| matches!(atom, Atom::Concept(n, _) if n == q))
        }

        pub fn gate(q: &str, a: &str, clauses: &[DLClause]) -> bool {
            q != a
                && clauses.iter().any(|c| is_def(c, q, a))
                && clauses.iter().any(|c| is_em(c, q, a))
                && clauses
                    .iter()
                    .all(|c| !mentions(c, q) || is_def(c, q, a) || target(c, q, a).is_some())
        }

        pub fn rewrite(q: &str, a: &str, c: &DLClause) -> DLClause {
            match target(c, q, a) {
                Some((n, v)) => DLClause {
                    body: vec![Atom::Concept(n, v.clone())],
                    head: vec![Atom::Concept(a.to_string(), v)],
                },
                None => c.clone(),
            }
        }

        pub fn run(pairs: &[(String, String)], mut clauses: Vec<DLClause>) -> (Vec<DLClause>, Vec<String>) {
            let mut accepted = Vec::new();
            for (q, a) in pairs {
                if gate(q, a, &clauses) {
                    clauses = clauses
                        .iter()
                        .filter(|c| !is_em(c, q, a))
                        .map(|c| rewrite(q, a, c))
                        .collect();
                    accepted.push(q.clone());
                }
            }
            (clauses, accepted)
        }
    }

    /// Deterministic generator (no `rand` dependency).
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((self.0 >> 33) as usize) % n
        }
    }

    /// Clause sets built from the shapes the gate distinguishes (definition
    /// clauses, excluded middles, complement constraints in both orders, body
    /// and head occurrences, other variables and terms, longer clauses), over
    /// a small vocabulary so that the shapes collide.
    fn generate(rng: &mut Lcg) -> (Vec<DLClause>, Vec<DLClause>, Vec<(String, String)>) {
        let names = ["Q_0", "Q_1", "Q_2", "A", "B", "__nom__e", "N"];
        let vars = ["x", "y"];
        let pick = |rng: &mut Lcg| names[rng.next(names.len())];
        let atom = |rng: &mut Lcg| -> Atom {
            match rng.next(6) {
                0 => Atom::Role("r".into(), Term::Var("x".into()), Term::Var("y".into())),
                1 => Atom::Concept(
                    names[rng.next(names.len())].into(),
                    Term::Fun("f_Q_0".into(), Box::new(Term::Var("x".into()))),
                ),
                2 => Atom::Concept(names[rng.next(names.len())].into(), Term::Ind("e".into())),
                _ => c(names[rng.next(names.len())], vars[rng.next(2)]),
            }
        };
        let mut make = |rng: &mut Lcg| -> DLClause {
            let (q, a) = (pick(rng), pick(rng));
            let v = vars[rng.next(2)];
            match rng.next(9) {
                0 => clause([c(q, v), c(a, v)], []),
                1 => fact([c(q, v), c(a, v)]),
                2 => clause([c(q, "x"), c(a, "y")], []),
                3 => clause([c(q, v)], [c(a, v)]),
                4 => clause([c(q, v), c(a, v)], [atom(rng)]),
                5 => fact([c(q, v), c(a, v), atom(rng)]),
                6 => clause([atom(rng)], [atom(rng)]),
                7 => clause([atom(rng), atom(rng), atom(rng)], []),
                _ => fact([atom(rng)]),
            }
        };
        let fixed = [("Q_0", "A"), ("Q_1", "__nom__e"), ("Q_2", "B"), ("Q_0", "B")];
        let pairs: Vec<(String, String)> = (0..1 + rng.next(4))
            .map(|_| {
                let (q, a) = if rng.next(4) == 0 { (pick(rng), pick(rng)) } else { fixed[rng.next(4)] };
                (q.to_string(), a.to_string())
            })
            .collect();
        // Definition clauses, excluded middles and complement constraints of
        // the candidates, most of the time, so that the gate often accepts.
        let mut tbox: Vec<DLClause> = Vec::new();
        for (q, a) in &pairs {
            let v = vars[rng.next(2)];
            if rng.next(5) != 0 { tbox.push(clause([c(q, v), c(a, v)], [])); }
            if rng.next(5) != 0 { tbox.push(fact([c(q, v), c(a, v)])); }
            for _ in 0..rng.next(3) { tbox.push(clause([c(q, v), c(pick(rng), v)], [])); }
            for _ in 0..rng.next(3) { tbox.push(clause([atom(rng)], [c(q, vars[rng.next(2)])])); }
        }
        for _ in 0..rng.next(6) {
            tbox.push(make(rng));
        }
        // Shuffle.
        for i in (1..tbox.len()).rev() {
            let j = rng.next(i + 1);
            tbox.swap(i, j);
        }
        let abox = (0..rng.next(3)).map(|_| make(rng)).collect();
        (tbox, abox, pairs)
    }

    /// The indexed production pass computes the Lean `run` exactly, gate by
    /// gate, on the concatenation of its TBox and ABox parts.
    #[test]
    fn production_pass_matches_the_lean_definition() {
        let _test_env = crate::test_env::read();
        let mut rng = Lcg(0x5eed_1234);
        let mut accepted_total = 0;
        let mut rejected_total = 0;
        for _ in 0..20_000 {
            let (tbox, abox, pairs) = generate(&mut rng);
            let mut all = tbox.clone();
            all.extend(abox.iter().cloned());
            let (expected, accepted) = reference::run(&pairs, all);
            let (mut t, mut b) = (tbox.clone(), abox.clone());
            let report = polarity_definers(&mut t, &mut b, &pairs);
            let mut got = t.clone();
            got.extend(b.iter().cloned());
            assert_eq!(got, expected, "tbox {tbox:?} abox {abox:?} pairs {pairs:?}");
            assert_eq!(report.definers, accepted, "tbox {tbox:?} pairs {pairs:?}");
            accepted_total += accepted.len();
            rejected_total += pairs.len() - accepted.len();
        }
        // The generator exercises both outcomes of the gate.
        assert!(accepted_total > 1000 && rejected_total > 1000, "{accepted_total} {rejected_total}");
    }

    fn not_value_forall_case() -> Ontology {
        // ¬∃p.{e} ⊑ B, NNF ∀p.¬{e} ⊑ B: the ∀ introduction's complement
        // constraint on the filler definer `¬{e}`.
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(
            Concept::Not(Box::new(Concept::Exists(
                Role::Name("p".into()),
                Box::new(Concept::Nominal("e".into())),
            ))),
            Concept::Name("B".into()),
        ));
        ontology
    }

    fn is_em_of_nominal(c: &DLClause) -> bool {
        c.body.is_empty()
            && c.head.len() == 2
            && c.head.iter().any(|a| matches!(a, Atom::Concept(n, _) if n == "__nom__e"))
    }

    #[test]
    fn forall_of_a_negated_nominal_loses_its_excluded_middle() {
        let _test_env = crate::test_env::read();
        let (tbox, _, _) = normalise(&not_value_forall_case());
        assert!(!tbox.iter().any(is_em_of_nominal), "{tbox:?}");
        // `Q_3 ∧ Q_1 → ⊥` became `Q_3 → nom_e`.
        assert!(tbox.iter().any(|c| c.body.len() == 1
            && c.head == vec![c_x("__nom__e")]
            && matches!(&c.body[0], Atom::Concept(n, _) if n.starts_with("Q_"))));
        // The definition clause `Q_1 ∧ nom_e → ⊥` stays.
        assert!(tbox.iter().any(|c| c.head.is_empty()
            && c.body.len() == 2
            && c.body.contains(&c_x("__nom__e"))));
    }

    fn c_x(name: &str) -> Atom {
        c(name, "x")
    }

    #[test]
    fn a_negative_occurrence_keeps_the_excluded_middle() {
        let _test_env = crate::test_env::read();
        // ¬{e} ⊑ B puts the definer of ¬{e} into a body: both polarities.
        let mut ontology = not_value_forall_case();
        ontology.add(Axiom::SubClassOf(
            Concept::Not(Box::new(Concept::Nominal("e".into()))),
            Concept::Name("C".into()),
        ));
        let (tbox, _, _) = normalise(&ontology);
        assert!(tbox.iter().any(is_em_of_nominal), "{tbox:?}");
    }

    #[test]
    fn positive_only_negation_loses_its_excluded_middle() {
        let _test_env = crate::test_env::read();
        // X ⊑ ¬A: Q ≡ ¬A occurs in a head only.
        let mut ontology = Ontology::new();
        ontology.add(Axiom::SubClassOf(
            Concept::Name("X".into()),
            Concept::Not(Box::new(Concept::Name("A".into()))),
        ));
        let (tbox, _, _) = normalise(&ontology);
        assert!(!tbox.iter().any(|c| c.body.is_empty() && c.head.len() == 2), "{tbox:?}");
        assert!(tbox.iter().any(|c| c.head.is_empty() && c.body.contains(&c_x("A"))), "{tbox:?}");
    }
}
