import ContextCalculus.CBAlg.NomSRI

/-!
# Non-vacuity of the theorems for negative role assertions with an RBox

Probe `nn10`: individuals `a b c` = `0 1 2` (nominal names `nom = id`, the
nominals `a`, `c`), one role `r` = `0`, `Trans(r)` (and its mirror
`Trans(r⁻)`), `r(a, b)`, `r(b, c)`, `¬r(a, c)`.  The guard
`__nom__a(x) ∧ r(x, y) ∧ __nom__c(y) → ⊥` gets a `__trans__` family (KM's
`chain_consumer_automaton_clauses` on the guards).  Every hypothesis of
`km_nsri_run_consistent` holds; the ontology is inconsistent, so the
engine's run derives the empty clause in the ground context
(`nv_nsri_bot`); without `r(b, c)` it is consistent and the ground context
stays free of it (`nv_nsri_free`); `nv_nsri_entails` is the subsumption
theorem on the consistent instance.  (`ht_full` reports `nn10` consistent;
HermiT and the CB route report it inconsistent.)
-/

namespace ContextCalculus.CBAlg.NVNomSRI

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontSRIQ
  FrontABox AboxSep Ground GroundSRI NomNeg NomSRI

attribute [local irreducible] Ground.gsaturate Ground.grun

abbrev N3 := Fin 3
abbrev N1 := Fin 1

abbrev nom : N3 → N3 := id
abbrev S : List N3 := [0, 2]
abbrev O : List (Axiom N3 N1) := []
abbrev rs : List N1 := [0]
abbrev intro : Concept N3 N1 → Bool := fun _ => true
abbrev Rb : RBox (RSym N1) := ⟨[], [(.inl 0, .inl 0, .inl 0), (.inr 0, .inr 0, .inr 0)]⟩
abbrev negs : List (N1 × N3 × N3) := [(0, 0, 2)]
abbrev Ab1 : ABox N3 N1 N3 := ⟨[], [(.name 0, 0, 1), (.name 0, 1, 2)]⟩
abbrev Ab2 : ABox N3 N1 N3 := ⟨[], [(.name 0, 0, 1)]⟩
abbrev encs : List (Enc N3 N1) := [.trans [.inl 0] [.inl 2] [] (.inl 0)]

theorem words : ∀ R w, Gen Rb R w →
    (R = .inl 0 → ∀ U ∈ w, U = .inl 0) ∧ (R = .inr 0 → ∀ U ∈ w, U = .inr 0) := by
  intro R w h
  induction h with
  | base R => exact ⟨fun h U hU => by simp_all, fun h U hU => by simp_all⟩
  | @sub S R w hp _ _ => simp at hp
  | @chain r s R w₁ w₂ hp _ _ ih₁ ih₂ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨fun _ U hU => ?_, fun h => absurd h (by decide)⟩
      rcases List.mem_append.1 hU with hU | hU
      · exact ih₁.1 rfl U hU
      · exact ih₂.1 rfl U hU
    · refine ⟨fun h => absurd h (by decide), fun _ U hU => ?_⟩
      rcases List.mem_append.1 hU with hU | hU
      · exact ih₁.2 rfl U hU
      · exact ih₂.2 rfl U hU

theorem letW_r : LetW Rb (.inl 0) [.inl 0] := fun w hw U hU =>
  ⟨.inl 0, List.mem_singleton_self _, by rw [(words _ w hw).1 rfl U hU]; exact .refl⟩

theorem all_rs (V : RSym N1) : ∃ r ∈ rs, V = .inl r ∨ V = .inr r := by
  rcases V with r | r <;> exact ⟨r, by fin_cases r; decide, by simp⟩

theorem trAdm : ∀ oc ∈ tcN nom intro O rs negs, TrAdm encs Rb rs oc := by
  intro oc hoc
  simp only [tcN, Front.tr, bridges, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hoc
  rcases hoc with (rfl | rfl) | rfl
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, fun _ _ V _ => all_rs V⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, fun _ _ V _ => all_rs V⟩))
  · exact Or.inr (Or.inl ⟨_, List.mem_singleton_self _, guard_consumer _⟩)

theorem enc : ∀ e ∈ encs, EncOK (tcN nom intro O rs negs) Rb e ∧ EncAdm Rb e := by
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨⟨?_, by simp⟩, letW_r⟩
  have h : NomNeg.guard nom ((0, 0, 2) : N1 × N3 × N3) ∈ tcN nom intro O rs negs :=
    List.mem_append_right _ (List.mem_singleton_self _)
  rw [guard_consumer] at h
  exact h

theorem mirror : Mirror ivS Rb := by
  refine ⟨fun p hp => by simp at hp, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [ivS]

theorem inv : InvBridged Rb rs := fun r _ => by fin_cases r; simp

theorem cov : Covers O rs := fun _ h => by simp at h
theorem ncov : NegCover intro O := fun _ h => by simp at h

theorem src (Ab : ABox N3 N1 N3) (h : Ab.cas = []) : SrcNegS nom S O Ab negs :=
  ⟨fun _ h => by simp at h, by simp [h], by simp⟩

theorem atom (Ab : ABox N3 N1 N3) (h : Ab.cas = []) (hr : ∀ p ∈ Ab.ras, p.1 = .name 0) :
    AtomicAB rs Ab :=
  ⟨by simp [h], fun p hp => by rw [hr p hp]; trivial⟩

theorem incons1 : ¬ SConsistentN nom S O Rb Ab1 negs := by
  rintro ⟨D, I, ind, ⟨⟨⟨-, hR⟩, -, hr, -⟩, -, hn⟩⟩
  have h1 : I.role 0 (ind 0) (ind 1) := hr (.name 0, 0, 1) (by simp)
  have h2 : I.role 0 (ind 1) (ind 2) := hr (.name 0, 1, 2) (by simp)
  exact hn _ (List.mem_singleton_self _) (hR.2 (.inl 0, .inl 0, .inl 0) (by simp) _ _ _ h1 h2)

theorem cons2 : SConsistentN nom S O Rb Ab2 negs := by
  refine ⟨N3, ⟨fun A d => d = A, fun _ d e => d = 0 ∧ e = 1⟩, id,
    ⟨⟨⟨⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, ⟨fun _ h => by simp at h, ?_⟩⟩,
      fun _ h => by simp at h, ?_, fun _ h => by simp at h⟩, fun o _ d => Iff.rfl, ?_⟩⟩
  · intro c hc d m e h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd (h1.2.symm.trans h2.1) (by decide)
    · exact absurd (h2.2.symm.trans h1.1) (by decide)
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp
    rintro ⟨-, h⟩; exact absurd h (by decide)

theorem not_nom1 : ¬ NomName nom S 1 := by
  rintro ⟨o, ho, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> exact absurd h (by decide)

variable {L : List (OClause (FQ N3 N1) (MCon N3 N1) (RSym N1))}
  {Af : List (GA (FQ N3 N1) (MCon N3 N1) (RSym N1) N3)}
  (fr : FinOf (symsF L) → ℕ) (rr : FinOf (symsRG L Af) → ℕ)
  (bwd fwd : FinOf (symsRG L Af) → Bool)

/-- **`nn10` through the engine's run: the ground context holds the empty
clause.** -/
theorem nv_nsri_bot (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab1) :
    PClause.bot ∈ (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).1 := by
  by_contra h
  exact incons1 ((km_nsri_run_consistent hL hAf Function.injective_id cov ncov trAdm enc mirror
    (fun _ h => by simp at h) inv (atom Ab1 rfl (by simp)) (src Ab1 rfl)
    (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-- **Without `r(b, c)` the ground context does not hold the empty clause.** -/
theorem nv_nsri_free (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab2) :
    PClause.bot ∉ (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).1 :=
  (km_nsri_run_consistent hL hAf Function.injective_id cov ncov trAdm enc mirror
    (fun _ h => by simp at h) inv (atom Ab2 rfl (by simp)) (src Ab2 rfl)
    (fun _ h => h) (fun _ _ _ h _ => h)).1 cons2

/-- **The subsumption theorem applies to the consistent instance** (class
`1` is not a nominal; `1 ⊑ 1` holds, so the run reports it). -/
theorem nv_nsri_entails (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab2) :
    (PClause.bot ∈ (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).2
          (.inl (some (pull _ (.inl (.inl 1))))) ∨
        unitC (.cx (pull _ (.inl (.inl 1)))) ∈
          (kmGRun L Af (namesEX N3 N1) fr rr bwd fwd (fun _ _ => False)).2
            (.inl (some (pull _ (.inl (.inl 1)))))) :=
  (km_nsri_run_entails hL hAf Function.injective_id cov ncov trAdm enc mirror
    (fun _ h => by simp at h) inv (atom Ab2 rfl (by simp)) (src Ab2 rfl)
    (fun _ h => h) (fun _ _ _ h _ => h) (A := 1) (B := 1) not_nom1 not_nom1).1
    (fun _ _ _ _ _ h => h)

end ContextCalculus.CBAlg.NVNomSRI
