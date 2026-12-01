import ContextCalculus.CBAlg.GroundEqEntail

/-!
# H5 with role assertions: locality follows from "no two individuals merged"

`km_eq_run_consistent_iff` keeps two hypotheses on KM's saturated ground
state: `KLocal` (every role atom with a Skolem term `f_k(o)` has `o` as its
individual end) and no head equation with an individual as larger side (no
two individuals merged).  `km_eq_run_conc_consistent_iff` drops both when
the ABox has only concept assertions (`GroundEqRun.LInv`).

Here the invariant is widened to role assertions: `LInv2` allows role atoms
between two individuals and every equation except one between Skolem terms
of two different individuals.  A guarded neighbour of `o` is then some
`f_k(o)` or an individual (`guard_nbr`); as long as no positive equation has
an individual as larger side, Eq rewrites only Skolem terms `f_k(o)`, into
some `f_k'(o)` or an individual, and keeps the invariant (`locA2_rwG`).

* **`linv2_runK`**: every state of the run without such an equation meets
  `LInv2`; `klocal_of_linv2`: `LInv2` gives `KLocal`.
* **`km_eq_run_noind_consistent_iff`**: for any ABox of facts between
  individuals, if KM's saturated ground state merges no two individuals,
  consistency is read off it.  `KLocal` is no longer a hypothesis.
-/

namespace ContextCalculus.CBAlg.GroundEqRole

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqSound GroundEqRun

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- A ground atom of KM's run with role assertions: a concept atom, a role
atom between `o` and some `f_k(o)`, or a role atom between two individuals. -/
def LocA2 : GA F Con Rol Ind → Prop
  | .c _ _ => True
  | .r _ (.i o) (.f _ o') => o = o'
  | .r _ (.f _ o) (.i o') => o = o'
  | .r _ (.i _) (.i _) => True
  | .r _ (.f _ _) (.f _ _) => False

/-- Every equation except one between Skolem terms of two different
individuals. -/
def LocE2 : GT F Ind → GT F Ind → Prop
  | .f _ o, .f _ o' => o = o'
  | _, _ => True

def LocK2 : KA F Con Rol Ind → Prop
  | .a x => LocA2 x
  | .e s t => LocE2 s t

def LInv2 (KS : Finset (KC F Con Rol Ind)) : Prop := ∀ c ∈ KS, ∀ y ∈ c.neg ∪ c.pos, LocK2 y

/-- No two individuals merged: no positive equation with an individual as
larger side. -/
def NoIndK (KS : Finset (KC F Con Rol Ind)) : Prop := ∀ c ∈ KS, ∀ o t, KA.e (.i o) t ∉ c.pos

/-- A neighbour of `o`: some `f_k(o)` or an individual. -/
def Nbr (o : Ind) (t : GT F Ind) : Prop := (∃ k, t = .f k o) ∨ ∃ o', t = .i o'

theorem locE2_symm {s t : GT F Ind} (h : LocE2 s t) : LocE2 t s := by
  rcases s with _ | ⟨_, o⟩ <;> rcases t with _ | ⟨_, o'⟩ <;> simp_all [LocE2]

theorem nbr_of_locE2 {k : F} {o : Ind} {t : GT F Ind} (h : LocE2 (.f k o) t) : Nbr o t := by
  rcases t with o' | ⟨k', o'⟩
  · exact Or.inr ⟨o', rfl⟩
  · have : o = o' := h
    subst this; exact Or.inl ⟨k', rfl⟩

theorem locE2_of_nbr {o : Ind} {t u : GT F Ind} (ht : Nbr o t) (hu : Nbr o u) : LocE2 t u := by
  rcases ht with ⟨k, rfl⟩ | ⟨a, rfl⟩ <;> rcases hu with ⟨k', rfl⟩ | ⟨b, rfl⟩ <;> trivial

theorem locK2_oriK (tr : GT F Ind → ℕ) {t u : GT F Ind} (h : LocE2 t u) :
    LocK2 (Con := Con) (Rol := Rol) (oriK tr t u) := by
  simp only [oriK, LocK2, EqFlat.ori]
  split_ifs
  · exact h
  · exact locE2_symm h

theorem locK2_of_locK {y : KA F Con Rol Ind} (h : LocK y) : LocK2 y := by
  rcases y with x | ⟨s, t⟩
  · rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
    · trivial
    · rcases u with a | ⟨k, o⟩ <;> rcases v with b | ⟨k', o'⟩
      · trivial
      · exact h
      · exact h
      · exact h
  · rcases s with a | ⟨k, o⟩ <;> rcases t with b | ⟨k', o'⟩
    · trivial
    · trivial
    · trivial
    · exact h

/-- Eq of `f_k(o) ≈ t` into a local atom keeps it local. -/
theorem locA2_rwG {k : F} {o : Ind} {t : GT F Ind} (hst : LocE2 (.f k o) t)
    {x : GA F Con Rol Ind} (hx : LocA2 x) : LocA2 (rwG (.f k o) t x) := by
  have hn := nbr_of_locE2 hst
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · trivial
  · rcases u with a | ⟨k₁, o₁⟩ <;> rcases v with b | ⟨k₂, o₂⟩
    · show LocA2 (.r R (if GT.i a = GT.f k o then t else GT.i a)
        (if GT.i b = GT.f k o then t else GT.i b))
      rw [if_neg (by simp), if_neg (by simp)]; trivial
    · have ho : a = o₂ := hx
      subst ho
      show LocA2 (.r R (if GT.i a = GT.f k o then t else GT.i a)
        (if GT.f k₂ a = GT.f k o then t else GT.f k₂ a))
      rw [if_neg (by simp)]
      split_ifs with h2
      · simp only [GT.f.injEq] at h2; obtain ⟨-, rfl⟩ := h2
        rcases hn with ⟨k', rfl⟩ | ⟨b, rfl⟩
        · rfl
        · trivial
      · rfl
    · have ho : o₁ = b := hx
      subst ho
      show LocA2 (.r R (if GT.f k₁ o₁ = GT.f k o then t else GT.f k₁ o₁)
        (if GT.i o₁ = GT.f k o then t else GT.i o₁))
      rw [if_neg (show (GT.i o₁ : GT F Ind) ≠ GT.f k o by simp)]
      split_ifs with h2
      · simp only [GT.f.injEq] at h2; obtain ⟨-, rfl⟩ := h2
        rcases hn with ⟨k', rfl⟩ | ⟨b, rfl⟩
        · rfl
        · trivial
      · rfl
    · exact hx.elim

/-- A guarded neighbour variable at `o` denotes a neighbour of `o`. -/
theorem guard_nbr {o : Ind} {σ : ℕ → GT F Ind} {g : OA F Con Rol} {j : ℕ} (hg : g.guards j)
    (hl : LocA2 (instG o σ g)) : Nbr o (σ j) := by
  rcases g with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact hg.elim
  · exact hg.elim
  · rcases t with j' | k
    · have hj : j' = j := hg
      subst hj
      revert hl; show LocA2 (.r R (.i o) (σ j')) → _
      rcases σ j' with a | ⟨k, o'⟩
      · intro _; exact Or.inr ⟨a, rfl⟩
      · intro h; have : o = o' := h; subst this; exact Or.inl ⟨k, rfl⟩
    · exact hg.elim
  · rcases t with j' | k
    · have hj : j' = j := hg
      subst hj
      revert hl; show LocA2 (.r R (σ j') (.i o)) → _
      rcases σ j' with a | ⟨k, o'⟩
      · intro _; exact Or.inr ⟨a, rfl⟩
      · intro h; have : o' = o := h; subst this; exact Or.inl ⟨k, rfl⟩
    · exact hg.elim

theorem locA2_instG {o : Ind} {σ : ℕ → GT F Ind} (a : OA F Con Rol)
    (h : ∀ j, a.term? = some (.z j) → Nbr o (σ j)) : LocA2 (instG o σ a) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · trivial
  · rcases t with j | k <;> trivial
  · rcases t with j | k
    · show LocA2 (.r R (.i o) (σ j))
      rcases h j rfl with ⟨k, hk⟩ | ⟨b, hb⟩
      · rw [hk]; rfl
      · rw [hb]; trivial
    · show LocA2 (.r R (.i o) (.f k o)); rfl
  · rcases t with j | k
    · show LocA2 (.r R (σ j) (.i o))
      rcases h j rfl with ⟨k, hk⟩ | ⟨b, hb⟩
      · rw [hk]; rfl
      · rw [hb]; trivial
    · show LocA2 (.r R (.f k o) (.i o)); rfl

theorem instTG_nbr {o : Ind} {σ : ℕ → GT F Ind} (t : OT F)
    (h : ∀ j, t = .z j → Nbr o (σ j)) : Nbr o (instTG o σ t) := by
  rcases t with j | k
  · exact h j rfl
  · exact Or.inl ⟨k, rfl⟩

/-- A positive equation of a state without merged individuals has a Skolem
term as larger side. -/
theorem skolem_of_noind {KS : Finset (KC F Con Rol Ind)} (h : NoIndK KS) {c : KC F Con Rol Ind}
    (hc : c ∈ KS) {s t : GT F Ind} (hs : KA.e s t ∈ c.pos) : ∃ k o, s = .f k o := by
  rcases s with o | ⟨k, o⟩
  · exact absurd hs (h c hc o t)
  · exact ⟨k, o, rfl⟩

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] {K : KSetup F Con Rol Ind Ctx}

theorem linv2_step (hwf : K.WF) {X : XK F Con Rol Ind Ctx} (hX : LInv2 X.1) (hN : NoIndK X.1)
    (hS : EqProc.ShInv K.P X.2) {c : KC F Con Rol Ind} (h : StepK K X c) :
    ∀ y ∈ c.neg ∪ c.pos, LocK2 y := by
  classical
  have hl : ∀ c ∈ X.1, ∀ y ∈ c.neg, LocK2 y := fun c hc y hy => hX c hc y (Finset.mem_union_left _ hy)
  have hr : ∀ c ∈ X.1, ∀ y ∈ c.pos, LocK2 y := fun c hc y hy => hX c hc y (Finset.mem_union_right _ hy)
  intro y hy
  rcases h with ⟨a, ha, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, x, hM₀, hM₁, hon, rfl⟩ |
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hprem, rfl⟩ |
    ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨oH, kH, vH, hvH, cH, hcH, BH, hBH, rfl⟩
  · simp only [Finset.empty_union, Finset.mem_singleton] at hy
    subst hy
    have := hwf.abox a ha
    rcases a with ⟨B, u⟩ | ⟨R, u, v⟩
    · trivial
    · rcases u with a | ⟨k, o⟩ <;> rcases v with b | ⟨k', o'⟩
      · trivial
      all_goals exact this.elim
  · obtain ⟨k, o, rfl⟩ := skolem_of_noind hN h₀ (mem_pos_of_max hM₀)
    have hst : LocE2 (.f k o) t := hr c₀ h₀ _ (mem_pos_of_max hM₀)
    have hsu : LocE2 (.f k o) u := hr c₁ h₁ _ (mem_pos_of_max hM₁)
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl c₀ h₀ y h
      · exact hl c₁ h₁ y h
    · rcases Finset.mem_union.1 h with h | h
      · exact hr c₀ h₀ y (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact locK2_oriK _ (locE2_of_nbr (nbr_of_locE2 hst) (nbr_of_locE2 hsu))
        · exact hr c₁ h₁ y (Finset.mem_of_mem_erase h)
  · obtain ⟨k, o, rfl⟩ := skolem_of_noind hN h₀ (mem_pos_of_max hM₀)
    have hst : LocE2 (.f k o) t := hr c₀ h₀ _ (mem_pos_of_max hM₀)
    have hsu : LocE2 (.f k o) u := hl c₁ h₁ _ (mem_neg_of_max hM₁)
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl c₀ h₀ y h
      · split_ifs at h with hut
        · exact hl c₁ h₁ y (Finset.mem_of_mem_erase h)
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact locK2_oriK _ (locE2_of_nbr (nbr_of_locE2 hst) (nbr_of_locE2 hsu))
          · exact hl c₁ h₁ y (Finset.mem_of_mem_erase h)
    · rcases Finset.mem_union.1 h with h | h
      · exact hr c₀ h₀ y (Finset.mem_of_mem_erase h)
      · exact hr c₁ h₁ y h
  · obtain ⟨k, o, rfl⟩ := skolem_of_noind hN h₁ (mem_pos_of_max hM₁)
    have hst : LocE2 (.f k o) t := hr c₁ h₁ _ (mem_pos_of_max hM₁)
    have hst' : LocE2 (.f k o) t' := hr c₁ h₁ _ ht'
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact locK2_oriK _ (locE2_of_nbr (nbr_of_locE2 hst) (nbr_of_locE2 hst'))
      · exact hl c₁ h₁ y h
    · exact hr c₁ h₁ y (Finset.mem_of_mem_erase h)
  · obtain ⟨k, o, rfl⟩ := skolem_of_noind hN h₀ (mem_pos_of_max hM₀)
    have hst : LocE2 (.f k o) t := hr c₀ h₀ _ (mem_pos_of_max hM₀)
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl c₀ h₀ y h
      · exact hl c₁ h₁ y h
    · rcases Finset.mem_union.1 h with h | h
      · exact hr c₀ h₀ y (Finset.mem_of_mem_erase h)
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact locA2_rwG hst (hr c₁ h₁ _ (mem_pos_of_max hM₁))
        · exact hr c₁ h₁ y (Finset.mem_of_mem_erase h)
  · obtain ⟨-, hgh, hgq⟩ := hwf.P.guarded oc hoc
    have hσ : ∀ j, (∃ g ∈ oc.body, g.guards j) → Nbr o (σ j) := by
      rintro j ⟨g, hg, hgj⟩
      exact guard_nbr hgj (hr _ (hprem g hg).1 _ (hprem g hg).2.1)
    have hq : ∀ p ∈ oc.heq ++ oc.hne, LocE2 (instTG o σ p.1) (instTG o σ p.2) := by
      intro p hp
      exact locE2_of_nbr
        (instTG_nbr (o := o) (σ := σ) p.1 (fun j hj => hσ j (hgq p hp j (Or.inl hj))))
        (instTG_nbr (o := o) (σ := σ) p.2 (fun j hj => hσ j (hgq p hp j (Or.inr hj))))
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact hl _ (hprem a (List.mem_toFinset.1 ha)).1 y hya
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact locK2_oriK _ (hq q (List.mem_append_right _ (List.mem_filter.1 hq').1))
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
          exact hr _ (hprem a (List.mem_toFinset.1 ha)).1 y (Finset.mem_of_mem_erase hya)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
          exact locA2_instG a (fun j hj => hσ j (hgh a (List.mem_append_right _ ha) j hj))
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact locK2_oriK _ (hq q (List.mem_append_left _ hq'))
  · have hIf := iface_of_csh (hS v c' hc') hI
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
      exact hl _ (hprem a ha).1 y hya
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact hr _ (hprem a ha).1 y (Finset.mem_of_mem_erase hya)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact locK2_of_locK (locK_upE o k (hIf a (Finset.mem_union_right _ ha)))
  · simp only [Finset.empty_union, Finset.mem_singleton] at hy
    subst hy
    exact locK2_of_locK (locK_upE o k (hwf.P.coreI v a ha))
  · simp only [Finset.union_self, Finset.mem_singleton] at hy
    subst hy; trivial

/-- **The widened invariant holds along the run as long as no two
individuals are merged.** -/
theorem linv2_runK (hwf : K.WF) (n : ℕ) (hN : NoIndK (runK K n).1) : LInv2 (runK K n).1 := by
  classical
  induction n with
  | zero => intro c hc; simp [runK] at hc
  | succ n ih =>
    have hsub := (roundK_sub K (runK K n)).1
    rw [runK_succ] at hN ⊢
    have hN' : NoIndK (runK K n).1 := fun c hc => hN c (hsub hc)
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact ih hN' c h
    · exact linv2_step hwf (ih hN') hN' (shInv_runK hwf n) (Finset.mem_filter.1 h).2

theorem klocal_of_linv2 {KS : Finset (KC F Con Rol Ind)} (h : LInv2 KS) : KLocal KS := by
  intro c hc x hx
  have := h c hc _ hx
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · trivial
  · rcases u with a | ⟨k, o⟩ <;> rcases v with b | ⟨k', o'⟩
    · trivial
    · exact this
    · exact (this : o = b).symm
    · trivial

variable [Fintype Ctx]

/-- **H5 with role assertions**: for a guarded ontology with equality meeting
`IneqOK` and an ABox of facts between individuals (concept and role
assertions), if KM's saturated ground state merges no two individuals (no
positive equation with an individual as larger side), the ontology and the
ABox are consistent iff that state has no empty clause.  `KLocal` is no
longer a hypothesis. -/
theorem km_eq_run_noind_consistent_iff (hwf : K.WF) (hord : OrdOK K.tr K.lr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    (hnoind : NoIndK (ksat K).1) :
    ConsistentK K.P.O K.A ↔ PClause.bot ∉ (ksat K).1 :=
  km_eq_run_consistent_iff hwf hord hc hordC hineq (klocal_of_linv2 (linv2_runK hwf _ hnoind))
    hnoind

omit [Fintype Ctx] in
theorem linv2_ksat_noind (hwf : K.WF) [Fintype Ctx] (hnoind : NoIndK (ksat K).1) : KLocal (ksat K).1 :=
  klocal_of_linv2 (linv2_runK hwf _ hnoind)

open GroundEqEntail in
/-- **H5 with role assertions, class-assertion entailment**: for a run on
`O` with `B(x) ∧ N(x) → ⊥` and any ABox of facts between individuals with
`N(a)`, `N` fresh, if KM's saturated ground state merges no two
individuals, `O, A ⊨ B(a)` iff that state has the empty clause. -/
theorem km_eq_run_noind_entails_iff (hwf : K.WF) (hord : EqPred.OrdOK K.tr K.lr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, EqPred.OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    (hnoind : NoIndK (ksat K).1)
    {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {B N : Con} {a : Ind}
    (hKO : K.P.O = O ++ [qCl B N]) (hKA : K.A = A ++ [.c N (.i a)])
    (hO : ∀ oc ∈ O, ∀ x ∈ oc.body ++ oc.head, conOf x ≠ some N)
    (hA : ∀ x ∈ A, ∀ t, x ≠ .c N t) (hBN : B ≠ N) :
    EntailsK O A B a ↔ PClause.bot ∈ (ksat K).1 := by
  rw [entailsK_iff hO hA hBN, ← hKO, ← hKA,
    km_eq_run_noind_consistent_iff hwf hord hc hordC hineq hnoind, not_not]

/-! ## Ontologies whose head equations are between Skolem terms -/

/-- Every head equation of the ontology is between two Skolem terms (no
neighbour variable): Hyper never equates an individual. -/
def HeqSk (O : List (OClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ p ∈ oc.heq, (∃ k, p.1 = .f k) ∧ ∃ k, p.2 = .f k

/-- Every positive equation is between two Skolem terms. -/
def SkEqK (KS : Finset (KC F Con Rol Ind)) : Prop :=
  ∀ c ∈ KS, ∀ s t, KA.e s t ∈ c.pos → (∃ k o, s = .f k o) ∧ ∃ k o, t = .f k o

theorem noind_of_skEq {KS : Finset (KC F Con Rol Ind)} (h : SkEqK KS) : NoIndK KS := by
  intro c hc o t ht
  obtain ⟨⟨k, o', h1⟩, -⟩ := h c hc _ _ ht
  cases h1

omit [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx] in
theorem upE_ne_e {o : Ind} {k : F} {a : GroundEqForest.LA F Con Rol} (ha : IfaceA a) (s t : GT F Ind) :
    upE (Con := Con) (Rol := Rol) o k a ≠ .e s t := by
  obtain ⟨hI, hs⟩ := ha
  rcases a with ⟨s', t'⟩ | ⟨q, t'⟩
  · exact hI.elim
  · rcases t' with _ | _ | j
    · cases q with
      | c B => simp [upE]
      | o R => exact absurd (by simp [EqGlobal.SelfP]) (hs _ _ rfl)
      | i R => exact absurd (by simp [EqGlobal.SelfP]) (hs _ _ rfl)
    · cases q <;> simp [upE]
    · exact hI.elim

omit [Fintype Ctx] in
theorem skEq_step (hwf : K.WF) (hO : HeqSk K.P.O) {X : XK F Con Rol Ind Ctx} (hX : SkEqK X.1)
    (hS : EqProc.ShInv K.P X.2) {c : KC F Con Rol Ind} (h : StepK K X c) :
    ∀ s t, KA.e s t ∈ c.pos → (∃ k o, s = .f k o) ∧ ∃ k o, t = .f k o := by
  classical
  intro s₀ t₀ hy
  have hr : ∀ c ∈ X.1, ∀ s t, KA.e s t ∈ c.pos → (∃ k o, s = .f k o) ∧ ∃ k o, t = .f k o := hX
  have hor : ∀ (tr : GT F Ind → ℕ) t u, (∃ k o, t = GT.f k o) → (∃ k o, u = GT.f k o) →
      oriK (Con := Con) (Rol := Rol) tr t u = .e s₀ t₀ → (∃ k o, s₀ = .f k o) ∧ ∃ k o, t₀ = .f k o := by
    intro tr t u ht hu he
    simp only [oriK, EqFlat.ori] at he
    split_ifs at he
    · simp only [KA.e.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨ht, hu⟩
    · simp only [KA.e.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨hu, ht⟩
  rcases h with ⟨a, ha, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, hut, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, u, hM₀, hM₁, rfl⟩ | ⟨c₁, h₁, s, t, t', hM₁, ht', hne, rfl⟩ |
    ⟨c₀, h₀, c₁, h₁, s, t, x, hM₀, hM₁, hon, rfl⟩ |
    ⟨o, oc, hoc, σ, prem, hprem, htr, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hprem, rfl⟩ |
    ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨oH, kH, vH, hvH, cH, hcH, BH, hBH, rfl⟩
  · simp at hy
  · rcases Finset.mem_union.1 hy with h | h
    · exact hr c₀ h₀ _ _ (Finset.mem_of_mem_erase h)
    · rcases Finset.mem_insert.1 h with h | h
      · exact hor _ t u (hr c₀ h₀ _ _ (mem_pos_of_max hM₀)).2 (hr c₁ h₁ _ _ (mem_pos_of_max hM₁)).2
          h.symm
      · exact hr c₁ h₁ _ _ (Finset.mem_of_mem_erase h)
  · rcases Finset.mem_union.1 hy with h | h
    · exact hr c₀ h₀ _ _ (Finset.mem_of_mem_erase h)
    · exact hr c₁ h₁ _ _ h
  · exact hr c₁ h₁ _ _ (Finset.mem_of_mem_erase hy)
  · rcases Finset.mem_union.1 hy with h | h
    · exact hr c₀ h₀ _ _ (Finset.mem_of_mem_erase h)
    · rcases Finset.mem_insert.1 h with h | h
      · cases h
      · exact hr c₁ h₁ _ _ (Finset.mem_of_mem_erase h)
  · rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
        exact hr _ (hprem a (List.mem_toFinset.1 ha)).1 _ _ (Finset.mem_of_mem_erase hya)
      · obtain ⟨a, -, ha⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        cases ha
    · obtain ⟨q, hq, he⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := hO oc hoc q hq
      exact hor _ _ _ ⟨k₁, o, by rw [h₁]; rfl⟩ ⟨k₂, o, by rw [h₂]; rfl⟩ he
  · rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
      exact hr _ (hprem a ha).1 _ _ (Finset.mem_of_mem_erase hya)
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
      exact absurd he (upE_ne_e (iface_of_csh (hS v c' hc') hI a (Finset.mem_union_right _ ha)) _ _)
  · simp only [Finset.mem_singleton] at hy
    exact absurd hy.symm (upE_ne_e (hwf.P.coreI v a ha) _ _)
  · simp at hy

omit [Fintype Ctx] in
theorem skEq_runK (hwf : K.WF) (hO : HeqSk K.P.O) (n : ℕ) : SkEqK (runK K n).1 := by
  classical
  induction n with
  | zero => intro c hc; simp [runK] at hc
  | succ n ih =>
    intro c hc
    rw [runK_succ] at hc
    rcases Finset.mem_union.1 hc with h | h
    · exact ih c h
    · exact skEq_step hwf hO ih (shInv_runK hwf n) (Finset.mem_filter.1 h).2

/-- **With role assertions and head equations between Skolem terms only, no
hypothesis on the run.** -/
theorem km_eq_run_skeq_consistent_iff (hwf : K.WF) (hord : OrdOK K.tr K.lr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    (hO : HeqSk K.P.O) :
    ConsistentK K.P.O K.A ↔ PClause.bot ∉ (ksat K).1 :=
  km_eq_run_noind_consistent_iff hwf hord hc hordC hineq (noind_of_skEq (skEq_runK hwf hO _))

end ContextCalculus.CBAlg.GroundEqRole
