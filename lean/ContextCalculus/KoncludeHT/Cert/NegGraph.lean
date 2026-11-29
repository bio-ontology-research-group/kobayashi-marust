import ContextCalculus.KoncludeHT.Cert.ModelCert
import ContextCalculus.KoncludeHT.Cert.NOCheck

/-!
# The negative half from finite models and checked graphs

`checkNegG` extends `checkNeg` (`ModelCert.lean`): a satisfiable row or an
unpublished pair may be witnessed by a finite structure that is a model of
the source (as before) or by an unblocked node of a graph certificate that
passes `FG.checkG` (pairwise or optimized blocking) for the translation of the source (`NFCheck.lean`, `NOCheck.lean`).  The
signature `σ`, the graphs and all their tables are untrusted; the
translation `σ.trOnt O` is computed inside the check.  `checkNegG_sound`:
an accepted certificate proves `NegExact`, as `checkNeg_sound` does.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.KoncludeHT

/-- A graph certificate with its (untrusted) role table, closure and `Self` roles. -/
structure GC where
  F : FG
  sup : Role → List Role
  cs : Std.HashSet XC
  sl : List Role

namespace GC

/-- Unblocked nodes of the graph where class `i` holds. -/
def wits (g : GC) (i : Nat) : List QNode :=
  if g.cs.contains (.atom i) then g.F.nodes.filter fun x => !g.F.blkB x && g.F.tab (.atom i) x
  else []

end GC

/-- Witnesses of class `a` in the graphs. -/
def gWits (σ : Sig) (gs : List GC) (a : IRI) : List (GC × QNode) :=
  match idxIn σ.cls a with
  | some i => gs.flatMap fun g => (g.wits i).map fun x => (g, x)
  | none => []

/-- Some witness of `a` lacks `b`. -/
def gSep (σ : Sig) (ws : List (GC × QNode)) (b : IRI) : Bool :=
  match idxIn σ.cls b with
  | some j => ws.any fun w => !w.1.F.tab (.atom j) w.2
  | none => false

/-- The graphs that pass the check (all, or none when the source is outside the translation). -/
def goodGraphs (O : Ontology) (σ : Sig) (gs : List GC) : List GC :=
  match σ.trOnt O with
  | some (X, A) => if σ.ok then gs.filter fun g => g.F.checkG g.sup g.cs g.sl X A else []
  | none => []

def rowNegG (O : Ontology) (ms : List FModel) (σ : Sig) (gs : List GC) (row : PublicationRow) : Bool :=
  match row.supers with
  | none => true
  | some supers =>
      let ws := gWits σ gs row.iri
      (witB ms row.iri || !ws.isEmpty) && O.classNames.all fun b =>
        b == row.iri || supers.contains b || sepB ms row.iri b || gSep σ ws b

def checkNegG (O : Ontology) (ms : List FModel) (σ : Sig) (gs : List GC) (p : Publication) : Bool :=
  let fs := goodModels O ms
  let hs := goodGraphs O σ gs
  (!fs.isEmpty || !hs.isEmpty) && signatureB O p && p.rows.all (rowNegG O fs σ hs)

theorem goodGraphs_spec {O : Ontology} {σ : Sig} {gs : List GC} {g : GC} (hg : g ∈ goodGraphs O σ gs) :
    ∃ X A, σ.trOnt O = some (X, A) ∧ σ.ok = true ∧ g.F.checkG g.sup g.cs g.sl X A = true := by
  simp only [goodGraphs] at hg
  split at hg
  · rename_i X A h
    split at hg
    · rename_i ho
      exact ⟨X, A, h, ho, (List.mem_filter.1 hg).2⟩
    · simp at hg
  · simp at hg

theorem gWits_spec {O : Ontology} {σ : Sig} {gs : List GC} {a : IRI} {w : GC × QNode}
    (hgs : ∀ g ∈ gs, g ∈ goodGraphs O σ gs) (hw : w ∈ gWits σ gs a) :
    ∃ i, σ.cn i = a ∧ w.1 ∈ gs ∧ w.1.cs.contains (.atom i) = true ∧ w.1.F.mem w.2 = true ∧
      w.1.F.blkB w.2 = false ∧ w.1.F.tab (.atom i) w.2 = true := by
  simp only [gWits] at hw
  split at hw
  · rename_i i hi
    simp only [List.mem_flatMap, List.mem_map] at hw
    obtain ⟨g, hg, x, hx, rfl⟩ := hw
    simp only [GC.wits] at hx
    split at hx
    · rename_i hc
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
      exact ⟨i, nameAt_idxIn hi, hg, hc, FG.mem_nodes.1 hx.1, hx.2.1, hx.2.2⟩
    · simp at hx
  · simp at hw

theorem gwit_sat {O : Ontology} {σ : Sig} {gs : List GC} {a : IRI}
    (hgs : ∀ g ∈ gs, g ∈ goodGraphs O σ gs) (hne : gWits σ gs a ≠ []) : ¬ OWL.Unsatisfiable O a := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨i, rfl, hg, hc, hm, hb, ht⟩ := gWits_spec hgs hw
  obtain ⟨X, A, htr, hσ, hch⟩ := goodGraphs_spec (hgs _ hg)
  exact FG.fgG_sat hσ htr hch hm hb hc ht

theorem gsep_nonsub {O : Ontology} {σ : Sig} {gs : List GC} {a b : IRI}
    (hgs : ∀ g ∈ gs, g ∈ goodGraphs O σ gs) (hs : gSep σ (gWits σ gs a) b = true) :
    ¬ OWL.EntailsSub O a b := by
  simp only [gSep] at hs
  split at hs
  · rename_i j hj
    obtain ⟨w, hw, hwb⟩ := List.any_eq_true.1 hs
    obtain ⟨i, rfl, hg, hc, hm, hb, ht⟩ := gWits_spec hgs hw
    obtain ⟨X, A, htr, hσ, hch⟩ := goodGraphs_spec (hgs _ hg)
    rw [← nameAt_idxIn hj]
    exact FG.fgG_nonsub hσ htr hch hm hb hc ht (by simpa using hwb)
  · cases hs

theorem goodGraphs_idem (O : Ontology) (σ : Sig) (gs : List GC) :
    ∀ g ∈ goodGraphs O σ gs, g ∈ goodGraphs O σ (goodGraphs O σ gs) := by
  intro g hg
  obtain ⟨X, A, htr, hσ, hch⟩ := goodGraphs_spec hg
  have e : ∀ l, goodGraphs O σ l = l.filter (fun g => g.F.checkG g.sup g.cs g.sl X A) := fun l => by
    simp [goodGraphs, htr, hσ]
  rw [e] at hg ⊢
  rw [e]
  exact List.mem_filter.2 ⟨hg, hch⟩

theorem checkNegG_sound {O : Ontology} {ms : List FModel} {σ : Sig} {gs : List GC} {p : Publication}
    (h : checkNegG O ms σ gs p = true) : NegExact O p := by
  simp only [checkNegG, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hne, hsig⟩, hrows⟩ := h
  have hm := goodModels_all O ms
  have hgs := goodGraphs_idem O σ gs
  generalize goodModels O ms = fs at hne hm hrows
  generalize hH : goodGraphs O σ gs = hs at hne hrows hgs
  have hgs' : ∀ g ∈ hs, g ∈ goodGraphs O σ hs := by
    intro g hg
    have := hgs g hg
    rw [← hH] at this ⊢
    exact this
  refine ⟨?_, ((signatureB_exact O p).1 hsig).2.1, ?_⟩
  · intro hi
    rcases hne with hne | hne
    · cases fs with
      | nil => simp at hne
      | cons M _ =>
        exact hi DatatypeMap.trivial (Fin (M.1 + 1)) (M.2.meaning _)
          (model_of_check hm (List.mem_cons_self ..))
    · cases hs with
      | nil => simp at hne
      | cons g _ =>
        obtain ⟨X, A, htr, hσ, hch⟩ := goodGraphs_spec (hgs' g (List.mem_cons_self ..))
        exact FG.fgG_consistent hσ htr hch hi
  · intro row hrow supers hsup
    have hr := List.all_eq_true.1 hrows row hrow
    simp only [rowNegG, hsup, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
      beq_iff_eq, List.isEmpty_eq_false_iff] at hr
    obtain ⟨hw, hb⟩ := hr
    refine ⟨?_, fun b hbO hne' hnot => ?_⟩
    · rcases hw with hw | hw
      · exact not_unsat_of_wit hm hw
      · exact gwit_sat hgs' hw
    · rcases hb b hbO with ((hb | hb) | hb) | hb
      · exact absurd hb hne'
      · exact absurd (List.contains_iff_mem.1 hb) hnot
      · exact not_sub_of_sep hm hb
      · exact gsep_nonsub hgs' hb

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.checkNegG_sound
