import ContextCalculus.SRIQN.CheckFast

/-! Exact avoidance of anonymous-record enumeration when active existential and
counting requirements target nominals. Both successful and failed core checks
are decided without `aliveN`; outside this domain the original check is used. -/
namespace ContextCalculus.SRIQN.Proc
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (StarOK lowerL cnt flipL)
open ContextCalculus.SRIQ.Proc (nbrsL mkLab mem_listsUpTo)

variable {n m k : Nat}

/-- Every active lower-bound target is nominal, so anonymous children cannot
contribute. This is checked on the actual core types, not assumed of the input. -/
def NoAnonymousLower (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (ty : Fin k → Finset (Fin n)) : Prop :=
  ∀ b, ∀ q ∈ lowerL B, q.1 ∈ ty b → q.2.2.2 ∈ N

instance (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (ty : Fin k → Finset (Fin n)) : Decidable (NoAnonymousLower B N ty) := by
  unfold NoAnonymousLower
  infer_instance

theorem alive_anchor_no_nominal {B : SRIQ.Ontology (Fin n) (Fin m)} {N : List (Fin n)}
    {ty : Fin k → Finset (Fin n)} {b : Fin k} {e : SRIQ.Proc.QNbr n m}
    (he : anchorRec b e ∈ aliveN B N ty) {a : Fin n} (ha : a ∈ N) : a ∉ e.2 := by
  have hloc := (Finset.mem_filter.1 (aliveN_init he)).2
  exact hloc.2.1 a ha

theorem supBlkN_core_iff {B : SRIQ.Ontology (Fin n) (Fin m)} {N : List (Fin n)}
    {ty : Fin k → Finset (Fin n)} (h : NoAnonymousLower B N ty)
    (lab : Fin k → Fin k → Finset (RoleT (Fin m))) (b : Fin k) :
    supBlkN B (aliveN B N ty) ty lab b ↔ StarOK B (ty b) (nbrsL ty lab b) := by
  constructor
  · rintro ⟨C, hC, hok⟩
    have hkids := (mem_listsUpTo _ _).1 hC
    have hzero (R : RoleT (Fin m)) (a : Fin n) (ha : a ∈ N) : cnt C R a = 0 := by
      apply List.countP_eq_zero.2
      intro e he
      have hn := alive_anchor_no_nominal (mem_candsA.1 (hkids.2 e he)).1 ha
      simp only [decide_eq_true_eq, not_and]
      exact fun _ => hn
    have hdrop := SRIQ.starOK_sublist (O := B) (C' := []) (List.nil_sublist C) hok
      (fun q hq hact => by
        have hl := SRIQ.starOK_lower hok q hq hact
        simp only [cnt, List.countP_append, List.append_nil] at hl ⊢
        have hz := hzero q.2.2.1 q.2.2.2 (h b q hq hact)
        unfold cnt at hz
        simpa only [hz, Nat.add_zero] using hl)
    simpa using hdrop
  · intro hok
    refine ⟨[], (mem_listsUpTo _ _).2 ⟨by simp, by simp⟩, ?_⟩
    simpa using hok

def CoreLabProp (B : SRIQ.Ontology (Fin n) (Fin m))
    (ty : Fin (k + 1) → Finset (Fin n)) : Prop :=
  ∃ half : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} → Finset (RoleT (Fin m)),
    (∀ b, mkLab half b b = flipL (mkLab half b b)) ∧
    ∀ b, StarOK B (ty b) (nbrsL ty (mkLab half) b)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
instance (B : SRIQ.Ontology (Fin n) (Fin m))
    (ty : Fin (k + 1) → Finset (Fin n)) : Decidable (CoreLabProp B ty) := by
  unfold CoreLabProp
  infer_instance

theorem labProp_core_iff {B : SRIQ.Ontology (Fin n) (Fin m)} {N : List (Fin n)}
    {ty : Fin (k + 1) → Finset (Fin n)} (h : NoAnonymousLower B N ty) :
    LabProp B (aliveN B N ty) ty ↔ CoreLabProp B ty := by
  unfold LabProp CoreLabProp
  simp only [supBlkN_core_iff h]

/-- The fallback is in the false branch; the finite record universe is never
constructed for a core passing `NoAnonymousLower`, even if its answer is false. -/
def tyCheckLazy (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (ty : Fin (k + 1) → Finset (Fin n)) : Bool :=
  decide (NomOK N ty) &&
    if NoAnonymousLower B N ty then decide (CoreLabProp B ty)
    else decide (LabProp B (aliveN B N ty) ty)

theorem tyCheckLazy_eq (B : SRIQ.Ontology (Fin n) (Fin m)) (N : List (Fin n))
    (ty : Fin (k + 1) → Finset (Fin n)) : tyCheckLazy B N ty = tyCheck B N ty := by
  unfold tyCheckLazy tyCheck
  dsimp only
  by_cases h : NoAnonymousLower B N ty
  · simp only [if_pos h, labProp_core_iff h]
  · rw [if_neg h]

end ContextCalculus.SRIQN.Proc

#print axioms ContextCalculus.SRIQN.Proc.supBlkN_core_iff
#print axioms ContextCalculus.SRIQN.Proc.tyCheckLazy_eq
