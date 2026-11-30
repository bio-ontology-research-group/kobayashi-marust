import ContextCalculus.CBAlg.GroundEqRun

/-!
# H5: class-assertion entailment through the consistency readout

`O, A ⊨ B(a)` iff `O` with the clause `B(x) ∧ N(x) → ⊥` and `A` with `N(a)`
is inconsistent, for a concept `N` that occurs neither in `O` nor in `A` and
differs from `B` (`entailsK_iff`).  With `km_eq_run_conc_consistent_iff`:
**`km_eq_run_entails_iff`**, `O, A ⊨ B(a)` iff KM's saturated ground state
for the extended input has the empty clause.
-/

namespace ContextCalculus.CBAlg.GroundEqEntail

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEqKM GroundEqC GroundEqSound
  GroundEqRun

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The concept of an ontology atom, if any. -/
def conOf : OA F Con Rol → Option Con
  | .cx B => some B
  | .cn B _ => some B
  | _ => none

/-- `I` with the concept `N` reinterpreted as `P`. -/
def updC {D : Type} (I : Interp F Con Rol D) (N : Con) (P : D → Prop) : Interp F Con Rol D :=
  ⟨fun B d => if B = N then P d else I.conc B d, I.role, I.fn⟩

theorem holdsO_upd {D : Type} (I : Interp F Con Rol D) {N : Con} (P : D → Prop) (d : D)
    (e : ℕ → D) {a : OA F Con Rol} (h : conOf a ≠ some N) :
    holdsO (updC I N P) d e a ↔ holdsO I d e a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · have : B ≠ N := fun hb => h (by rw [hb]; rfl)
    simp [holdsO, updC, this]
  · have : B ≠ N := fun hb => h (by rw [hb]; rfl)
    cases t <;> simp [holdsO, updC, evalO, this]
  · cases t <;> exact Iff.rfl
  · cases t <;> exact Iff.rfl

/-- The clause `B(x) ∧ N(x) → ⊥`. -/
def qCl (B N : Con) : OClauseE F Con Rol := ⟨[.cx B, .cx N], [], [], []⟩

def EntailsK (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) (B : Con) (a : Ind) :
    Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelK I ind O A →
    Ground.holdsG I ind (.c B (.i a))

/-- **Class-assertion entailment as inconsistency** with a fresh concept. -/
theorem entailsK_iff {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {B N : Con}
    {a : Ind} (hO : ∀ oc ∈ O, ∀ x ∈ oc.body ++ oc.head, conOf x ≠ some N)
    (hA : ∀ x ∈ A, ∀ t, x ≠ .c N t) (hBN : B ≠ N) :
    EntailsK O A B a ↔ ¬ ConsistentK (O ++ [qCl B N]) (A ++ [.c N (.i a)]) := by
  constructor
  · rintro hE ⟨D, I, ind, hM, hAb⟩
    have hB := hE D I ind ⟨fun oc hoc => hM oc (List.mem_append_left _ hoc),
      fun x hx => hAb x (List.mem_append_left _ hx)⟩
    have hN := hAb _ (List.mem_append_right _ (List.mem_singleton_self _))
    rcases hM (qCl B N) (List.mem_append_right _ (List.mem_singleton_self _)) (ind a) (fun _ => ind a)
      (by intro x hx; simp [qCl] at hx; rcases hx with rfl | rfl
          · exact hB
          · exact hN) with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [qCl] at h
  · intro hnc D I ind hM
    by_contra hB
    apply hnc
    refine ⟨D, updC I N (fun d => d = ind a), ind, fun oc hoc d e hbody => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 hoc with hoc | hoc
      · have hb : ∀ x ∈ oc.body, holdsO I d e x := fun x hx =>
          (holdsO_upd I _ d e (hO oc hoc x (List.mem_append_left _ hx))).1 (hbody x hx)
        rcases hM.1 oc hoc d e hb with ⟨x, hx, hxt⟩ | h | h
        · exact Or.inl ⟨x, hx, (holdsO_upd I _ d e (hO oc hoc x (List.mem_append_right _ hx))).2 hxt⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [List.mem_singleton] at hoc
        subst hoc
        have h1 := hbody (.cx B) (by simp [qCl])
        have h2 := hbody (.cx N) (by simp [qCl])
        simp only [holdsO, updC, if_pos rfl, if_neg hBN] at h1 h2
        subst h2
        exact absurd h1 hB
    · rcases List.mem_append.1 hx with hx | hx
      · have := hM.2 x hx
        rcases x with ⟨C, t⟩ | ⟨R, s, t⟩
        · have hC : C ≠ N := fun h => hA _ hx t (by rw [h])
          simpa [Ground.holdsG, updC, hC] using this
        · exact this
      · simp only [List.mem_singleton] at hx
        subst hx
        simp [Ground.holdsG, updC, evG]

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]

/-- **H5 end to end, class-assertion entailment**: for a run whose input is
`O` with `B(x) ∧ N(x) → ⊥` and the concept assertions `A` with `N(a)`, `N`
fresh, `O, A ⊨ B(a)` iff KM's saturated ground state has the empty clause. -/
theorem km_eq_run_entails_iff {K : KSetup F Con Rol Ind Ctx} (hwf : K.WF)
    (hAc : ∀ x ∈ K.A, ∃ C o, x = .c C (.i o)) (hord : EqPred.OrdOK K.tr K.lr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, EqPred.OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {B N : Con} {a : Ind}
    (hKO : K.P.O = O ++ [qCl B N]) (hKA : K.A = A ++ [.c N (.i a)])
    (hO : ∀ oc ∈ O, ∀ x ∈ oc.body ++ oc.head, conOf x ≠ some N)
    (hA : ∀ x ∈ A, ∀ t, x ≠ .c N t) (hBN : B ≠ N) :
    EntailsK O A B a ↔ PClause.bot ∈ (ksat K).1 := by
  rw [entailsK_iff hO hA hBN, ← hKO, ← hKA,
    km_eq_run_conc_consistent_iff hwf hAc hord hc hordC hineq, not_not]

end ContextCalculus.CBAlg.GroundEqEntail
