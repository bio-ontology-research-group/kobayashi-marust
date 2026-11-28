import ContextCalculus.KoncludeHT.RChain

/-!
# The port's search as a restriction of the restricted search

The port blocks with Konclude's optimized test and searches blockers
anywhere (`conf_anywhere_blocking_linked_candidate_hash_search`, the only
blocker search the bridge enables).  The Lean search `RStep` blocks by
pairwise ancestor blocking.  This file states what the termination and
exactness proofs need from the port's blocking, for any search `P` (a
relation from a state to the alternatives of one rule application):

* `PortSound T cl P`: every step of `P` is an `RStep` (in particular, rules
  are applied only at nodes `RStep` does not block: the port blocks at least
  what pairwise ancestor blocking blocks, on every state where it applies a
  rule);
* then `P` terminates (`bport_acc`), closes only on inconsistent inputs
  (`bcloses_rcloses`, `bport_inconsistent`), and ends closed or in a
  `P`-final clash-free state (`bport_decide`);
* exactness needs, in addition, a model at the `P`-final clash-free reachable
  states (`owl_bport_exact_of_model`); it holds when those states are
  `RComplete` (`owl_bport_exact_of_complete`).

These are the refinement obligations of the port's blocking; whether the
port meets them is not decided here (docs, section 6).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {T : XTerm} {cl : List XS}

/-- Every step of the port search is a step of the restricted search. -/
def PortSound (T : XTerm) (cl : List XS) (P : NS → List NS → Prop) : Prop :=
  ∀ S Gs, P S Gs → RStep T cl S Gs

def BNextC (T : XTerm) (P : NS → List NS → Prop) (S S' : NS) : Prop :=
  ¬ S.Clash T.rias ∧ ∃ Gs, P S Gs ∧ S' ∈ Gs

inductive BCloses (T : XTerm) (P : NS → List NS → Prop) : NS → Prop
  | clash {S : NS} : S.Clash T.rias → BCloses T P S
  | step {S : NS} {Gs : List NS} : P S Gs → (∀ S' ∈ Gs, BCloses T P S') → BCloses T P S

variable {P : NS → List NS → Prop}

/-- **Termination of the port search** from termination of the restricted
search. -/
theorem bport_acc (hP : PortSound T cl P) {S : NS} (h : Acc (fun S' S => RNextC T cl S S') S) :
    Acc (fun S' S => BNextC T P S S') S :=
  Subrelation.accessible (fun ⟨hc, Gs, hs, hm⟩ => ⟨hc, Gs, hP _ _ hs, hm⟩) h

theorem bcloses_rcloses (hP : PortSound T cl P) {S : NS} (h : BCloses T P S) : RCloses T cl S := by
  induction h with
  | clash hc => exact .clash hc
  | step hs _ ih => exact .step (hP _ _ hs) ih

theorem bnext_reach (hP : PortSound T cl P) {S S' : NS}
    (h : Relation.ReflTransGen (BNextC T P) S S') : Relation.ReflTransGen (RNextC T cl) S S' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hc, Gs, hs, hm⟩ => ⟨hc, Gs, hP _ _ hs, hm⟩) h

/-- **Soundness of the port search.** -/
theorem bport_inconsistent (hP : PortSound T cl P) {O : XTBox} {A : XABox} {inds : List Nat}
    (hT : XSound T O) (h : BCloses T P (NS.init A inds)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A :=
  r_inconsistent_of_closes hT (bcloses_rcloses hP h)

theorem bport_decide {S : NS} (h : Acc (fun S' S => BNextC T P S S') S) :
    BCloses T P S ∨ ∃ S', Relation.ReflTransGen (BNextC T P) S S' ∧ (¬ ∃ Gs, P S' Gs) ∧
      ¬ S'.Clash T.rias := by
  induction h with
  | intro S _ ih =>
      by_cases hc : S.Clash T.rias
      · exact Or.inl (BCloses.clash hc)
      by_cases hfin : ∃ Gs, P S Gs
      · obtain ⟨Gs, hs⟩ := hfin
        by_cases hall : ∀ S' ∈ Gs, BCloses T P S'
        · exact Or.inl (BCloses.step hs hall)
        push Not at hall
        obtain ⟨S', hS', hno⟩ := hall
        rcases ih S' ⟨hc, Gs, hs, hS'⟩ with h' | ⟨S'', hr, hf, hc'⟩
        · exact absurd h' hno
        · exact Or.inr ⟨S'', Relation.ReflTransGen.head ⟨hc, Gs, hs, hS'⟩ hr, hf, hc'⟩
      · exact Or.inr ⟨S, Relation.ReflTransGen.refl, hfin, hc⟩

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Exactness of the port search, given models at its final states.** -/
theorem owl_bport_exact_of_model {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    {P : NS → List NS → Prop} (hP : PortSound (xtop O) (nclFrag O A inds E) P)
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)
    (hmod : ∀ S, Relation.ReflTransGen (BNextC (xtop O) P) (NS.init A inds) S →
      (¬ ∃ Gs, P S Gs) → ¬ S.Clash (xtop O).rias →
        ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A) :
    Acc (fun S' S => BNextC (xtop O) P S S') (NS.init A inds) ∧
    (BCloses (xtop O) P (NS.init A inds) ↔ OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  have hacc := bport_acc hP (r_acc_side (nside_frag (E := E) hO hE htypes hroles hdiff))
  refine ⟨hacc, ?_⟩
  rw [← xinc_iff_owl hcn hrn hinm]
  constructor
  · intro h D I hI hA
    exact bport_inconsistent hP (xtop_sound O) h ⟨D, I, hI, hA⟩
  · intro hno
    rcases bport_decide hacc with h | ⟨S, hr, hf, hc⟩
    · exact h
    · obtain ⟨D, I, h1, h2⟩ := hmod S hr hf hc
      exact absurd h2 (hno D I h1)

include hcn hrn hinm in
/-- **Exactness of the port search when its final states are complete for
the restricted search** (the port blocks exactly what pairwise ancestor
blocking blocks at the states where it stops). -/
theorem owl_bport_exact_of_complete {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    {P : NS → List NS → Prop} (hP : PortSound (xtop O) (nclFrag O A inds E) P)
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hfin : ∀ S, Relation.ReflTransGen (BNextC (xtop O) P) (NS.init A inds) S →
      (¬ ∃ Gs, P S Gs) → ¬ S.Clash (xtop O).rias → RComplete (xtop O) (nclFrag O A inds E) S) :
    Acc (fun S' S => BNextC (xtop O) P S S') (NS.init A inds) ∧
    (BCloses (xtop O) P (NS.init A inds) ↔ OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  refine owl_bport_exact_of_model hcn hrn hinm hP hO hE htypes hroles hdiff ?_
  intro S hr hf hc
  have hside := nside_frag (E := E) hO hE htypes hroles hdiff
  have hI := RReach.ninv (inds := inds) (A := A) hside.closed (bnext_reach hP hr)
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
  obtain ⟨D, I, h1, h2, -⟩ := nmodel_of_complete hI (rcomplete_ncomplete hI (hfin S hr hf hc)) hc hi₀
    hside.noW hside.selfS hside.simple hside.nom hO.1 (xtop_complete O)
    (fun p hp => (hside.types p hp).1) (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩)
    hside.diff
  exact ⟨D, I, h1, h2⟩

end ToOWL

/-- **Non-vacuity**: the restricted search itself is a port search meeting
every hypothesis (`P = RStep`). -/
theorem portSound_rstep : PortSound T cl (RStep T cl) := fun _ _ h => h

theorem rstep_final_complete {S : NS} (h : ¬ ∃ Gs, RStep T cl S Gs) : RComplete T cl S := h

end

end ContextCalculus.KoncludeHT
