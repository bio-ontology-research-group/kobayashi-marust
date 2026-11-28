import ContextCalculus.OWLFrontend.FiniteCoverPublication
import ContextCalculus.OWLFrontend.FiniteModelCheck

/-!
# Model certificates for the negative half of a published classification

Per-run certificate for the Konclude port (`docs/KONCLUDE-RUST-REFINEMENT.md`).
The port publishes a classification: consistency, the unsatisfiable named
classes, and for every other named class its strict named superclasses. The
port also exports finite structures read off its finished completion graphs
(`km classify --export-model`). This checker evaluates every exported
structure against the *original parsed OWL source* with the proved evaluator
of `OWLFrontend/FiniteModelCheck.lean`, and then checks:

* every named class published as satisfiable has an element in some model;
* for every named class `a` published as satisfiable and every source class
  name `b ≠ a` that is *not* published as a superclass of `a`, some model has
  an element in `a` and not in `b`;
* the published rows cover the source class signature exactly.

An accepted certificate proves (`checkNeg_sound`): the ontology is
consistent, every class published satisfiable is satisfiable, and every
non-published inclusion between named classes is not entailed. So the
published taxonomy misses no entailed subsumption. Unsatisfiability claims
and published subsumptions are positive claims and are not checked here;
they need refutation certificates.

Nothing about the producer is trusted: the models are checked against the
source axioms, not against the port's terminology.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover

/-- A finite structure with a nonempty domain. -/
abbrev FModel := Σ n, FiniteInterpretation (n + 1)

/-- Some model has an element in class `a` and not in class `b`. -/
def sepB (ms : List FModel) (a b : IRI) : Bool :=
  ms.any fun M => anyFin fun x => M.2.cls a x && !(M.2.cls b x)

/-- Some model has an element in class `a`. -/
def witB (ms : List FModel) (a : IRI) : Bool :=
  ms.any fun M => anyFin fun x => M.2.cls a x

/-- The negative content of one published row. Rows claiming
unsatisfiability carry no negative content. -/
def rowNegB (O : Ontology) (ms : List FModel) (row : PublicationRow) : Bool :=
  match row.supers with
  | none => true
  | some supers =>
      witB ms row.iri && O.classNames.all fun b =>
        b == row.iri || supers.contains b || sepB ms row.iri b

/-- The structures that are models of the source; the others are dropped
(a producer may write structures that are not models; they carry no
information and are ignored). -/
def goodModels (O : Ontology) (ms : List FModel) : List FModel :=
  ms.filter fun M => M.2.checkModel O

/-- The whole check: some structure is a model of the source, exact
signature, every row's negative content over the models. -/
def checkNeg (O : Ontology) (ms : List FModel) (p : Publication) : Bool :=
  let gs := goodModels O ms
  !gs.isEmpty && signatureB O p && p.rows.all (rowNegB O gs)

/-- What an accepted certificate proves. -/
def NegExact (O : Ontology) (p : Publication) : Prop :=
  ¬ Inconsistent O ∧ (∀ a ∈ O.classNames, a ∈ p.names) ∧
    ∀ row ∈ p.rows, ∀ supers, row.supers = some supers →
      ¬ Unsatisfiable O row.iri ∧
        ∀ b ∈ O.classNames, b ≠ row.iri → b ∉ supers → ¬ EntailsSub O row.iri b

theorem model_of_check {O : Ontology} {ms : List FModel}
    (h : ms.all (fun M => M.2.checkModel O) = true) {M : FModel} (hM : M ∈ ms) :
    Model O (M.2.meaning DatatypeMap.trivial) :=
  M.2.checkModel_sound DatatypeMap.trivial O (List.all_eq_true.1 h M hM)

theorem not_unsat_of_wit {O : Ontology} {ms : List FModel}
    (h : ms.all (fun M => M.2.checkModel O) = true) {a : IRI} (hw : witB ms a = true) :
    ¬ Unsatisfiable O a := by
  intro hu
  simp only [witB, List.any_eq_true, anyFin_eq_true] at hw
  obtain ⟨M, hM, x, hx⟩ := hw
  exact hu DatatypeMap.trivial (Fin (M.1 + 1)) (M.2.meaning _) (model_of_check h hM) x hx

theorem not_sub_of_sep {O : Ontology} {ms : List FModel}
    (h : ms.all (fun M => M.2.checkModel O) = true) {a b : IRI}
    (hs : sepB ms a b = true) : ¬ EntailsSub O a b := by
  intro he
  simp only [sepB, List.any_eq_true, anyFin_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨M, hM, x, hx, hn⟩ := hs
  have := he DatatypeMap.trivial (Fin (M.1 + 1)) (M.2.meaning _) (model_of_check h hM) x hx
  change M.2.cls b x = true at this
  rw [hn] at this
  exact Bool.false_ne_true this

theorem goodModels_all (O : Ontology) (ms : List FModel) :
    (goodModels O ms).all (fun M => M.2.checkModel O) = true := by
  simp only [goodModels, List.all_eq_true, List.mem_filter]
  exact fun _ h => h.2

theorem checkNeg_sound {O : Ontology} {ms : List FModel} {p : Publication}
    (h : checkNeg O ms p = true) : NegExact O p := by
  simp only [checkNeg, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hne, hsig⟩, hrows⟩ := h
  have hm := goodModels_all O ms
  generalize goodModels O ms = gs at hne hm hrows
  refine ⟨?_, ((signatureB_exact O p).1 hsig).2.1, ?_⟩
  · intro hi
    cases gs with
    | nil => simp at hne
    | cons M _ =>
      exact hi DatatypeMap.trivial (Fin (M.1 + 1)) (M.2.meaning _)
        (model_of_check hm (List.mem_cons_self ..))
  · intro row hrow supers hs
    have hr := List.all_eq_true.1 hrows row hrow
    simp only [rowNegB, hs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hr
    obtain ⟨hw, hb⟩ := hr
    refine ⟨not_unsat_of_wit hm hw, fun b hbO hne hnot => ?_⟩
    rcases hb b hbO with (hb | hb) | hb
    · exact absurd hb hne
    · exact absurd (List.contains_iff_mem.1 hb) hnot
    · exact not_sub_of_sep hm hb

/-! A model certificate never contradicts a correct positive claim: if the
ontology entails `a ⊑ b`, no model separates them. So when the port
publishes `b` as a superclass of `a` and a certificate separates them, the
published inclusion is wrong; `sep_refutes` states it. -/
theorem sep_refutes {O : Ontology} {ms : List FModel}
    (h : ms.all (fun M => M.2.checkModel O) = true) {a b : IRI}
    (hs : sepB ms a b = true) : ¬ EntailsSub O a b := not_sub_of_sep h hs

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.checkNeg_sound
#print axioms ContextCalculus.KoncludeHT.Cert.sep_refutes
