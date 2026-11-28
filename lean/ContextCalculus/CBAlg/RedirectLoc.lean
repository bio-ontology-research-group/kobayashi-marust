import ContextCalculus.CBAlg.Redirect

/-!
# The local obligation `RealOK.loc` from the closure of a context

`RealOK.loc` asks every ontology clause instance at an element to hold in its
extended valuation, with the neighbour at `y`, at a successor that is not
redirected, or at an individual.  This module discharges it, for clauses of
shape `RShape`, from three statements:

* `hJ`: the element's local model `J = V ∘ l` satisfies every instance of the
  context language (`Completeness.inst_sat`: Hyper closure and the supports of
  a `Good` model);
* `hR`: instances without a neighbour hold in the **redirected** valuation
  `W = V ∘ rwA ρ` (heads such as `A(x) → B(f(x)) ∨ C(f(x))` read at `o` when
  `f(x)` is redirected); **`inst_sat_redir`** proves this from Hyper closure,
  the supports of `J`, and `W` satisfying the context's clauses (which is
  `SyncEq.redir_sat`), given that every interface atom lies below every
  successor atom in the context order (`ordF`; the term-major order of
  calc.rs `lteq`, `f(x) ≻ x ≻ y`);
* `hO`: instances with the neighbour at an individual `o` hold in `V`
  (Hyper in an ordinary context with `z ↦ o`, engine.rs `unify` binds a
  neighbour variable to any term of a maximal head atom, individuals
  included); this one stays an obligation of the realisation.

**`loc_of`** assembles them.
-/

namespace ContextCalculus.CBAlg.Redirect

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The Eq rewrite leaves interface atoms alone. -/
theorem rwA_isV (ρ : F → Option Ind) {a : LA F Con Rol} (h : a.isV = true) :
    (SyncEq.rwA ρ a : XA F Con Rol Ind) = .l a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · rfl
  all_goals rcases t with _ | i
  all_goals first | rfl | simp [LA.isV] at h

/-- **Instances in the redirected valuation.**  Hyper closure with the
supports of a model `J` gives every instance whose body is over interface
atoms in any valuation `W` that satisfies the context's clauses and agrees
with `J` on interface atoms, provided interface atoms lie below the other
atoms in the order. -/
theorem inst_sat_redir {O : List (OClause F Con Rol)} {lt : LA F Con Rol → LA F Con Rol → Prop}
    {S : Finset (PClause (LA F Con Rol))} {J W : LA F Con Rol → Prop}
    (hhyper : ∀ oc ∈ O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
      (∀ a ∈ instBody σ oc, prem a ∈ S ∧ MaxIn lt (prem a) a) →
      Set.InjOn prem ↑(instBody σ oc) → Subsumed (hyperRes σ oc prem) S)
    (hsupp : ∀ a, J a → Supp lt S J a) (hW : ∀ c ∈ S, c.sat W)
    (hagr : ∀ a, a.isV = true → (W a ↔ J a)) (hbodyV : ∀ c ∈ S, ∀ a ∈ c.neg, a.isV = true)
    (hordF : ∀ a b : LA F Con Rol, a.isV = true → b.isV = false → lt a b) :
    ∀ oc ∈ O, ∀ σ : ℕ → NT F, (∀ a ∈ instBody σ oc, a.isV = true ∧ J a) →
      ∃ a ∈ instHead σ oc, W a := by
  classical
  intro oc hoc σ hbody
  let prem : LA F Con Rol → PClause (LA F Con Rol) := fun a =>
    if h : J a then Classical.choose (hsupp a h) else PClause.bot
  have hprem : ∀ a, (h : J a) → prem a ∈ S ∧ MaxIn lt (prem a) a ∧
      (∀ b ∈ (prem a).neg, J b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ J b := by
    intro a h
    have := Classical.choose_spec (hsupp a h)
    simp only [prem, dif_pos h]
    exact this
  have hposV : ∀ a ∈ instBody σ oc, ∀ b ∈ (prem a).pos, b.isV = true := by
    intro a ha b hb
    have hm := (hprem a (hbody a ha).2).2.1
    by_contra hv
    exact hm.2 b hb (hordF a b (hbody a ha).1 (by simpa using hv))
  have hinj : Set.InjOn prem ↑(instBody σ oc) := by
    intro a ha b hb hab
    exact supp_inj (hprem a (hbody a ha).2).2 (hprem b (hbody b hb).2).2.1 (hbody b hb).2 hab
  obtain ⟨d, hd, hdneg, hdpos⟩ := hhyper oc hoc σ prem
    (fun a ha => ⟨(hprem a (hbody a ha).2).1, (hprem a (hbody a ha).2).2.1⟩) hinj
  obtain ⟨x, hx, hWx⟩ := hW d hd (by
    intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (hdneg hb)
    have hc := (hprem a (hbody a ha).2)
    exact (hagr b (hbodyV _ hc.1 b hba)).2 (hc.2.2.1 b hba))
  rcases Finset.mem_union.1 (hdpos hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_erase] at hxa
    have hv := hposV a ha x hxa.2
    exact absurd ((hagr x hv).1 hWx) ((hprem a (hbody a ha).2).2.2.2 x hxa.2 hxa.1)
  · exact ⟨x, h, hWx⟩

/-- The neighbour term of the context language for an admissible target
other than an individual. -/
def toNT : NX F Ind → NT F
  | .f i => .f i
  | _ => .y

theorem mem_instBody {σ : ℕ → NT F} {oc : OClause F Con Rol} {a : LA F Con Rol} :
    a ∈ instBody σ oc ↔ ∃ b ∈ oc.body, inst σ b = a := by
  simp [instBody]

theorem mem_instHead {σ : ℕ → NT F} {oc : OClause F Con Rol} {a : LA F Con Rol} :
    a ∈ instHead σ oc ↔ ∃ b ∈ oc.head, inst σ b = a := by
  simp [instHead]

/-- Without Skolem terms, an instance with the neighbour at `y` or at a
successor that is not redirected is the context-language instance. -/
theorem instX_noF {ρ : F → Option Ind} {t : NX F Ind} (ht : AdmT ρ t) (hto : ∀ o, t ≠ .o o)
    {a : OA F Con Rol} (ha : a.hasF = false) :
    instX ρ (fun _ => t) a = .l (inst (fun _ => toNT t) a) := by
  rcases a with B | ⟨B, s⟩ | ⟨R, s⟩ | ⟨R, s⟩
  · rfl
  all_goals rcases s with j | i
  all_goals try (simp [OA.hasF, OA.term?] at ha)
  all_goals rcases t with _ | i | o
  all_goals first
    | rfl
    | exact absurd rfl (hto o)
    | (simp only [instX, toNT, inst, instT]; exact rwA_of_none ht _ (by simp [LA.isF]))

/-- Without neighbour variables, an instance is the Eq rewrite of the
context-language instance (for any neighbour map). -/
theorem instX_noZ {ρ : F → Option Ind} (σ : ℕ → NX F Ind) (σ' : ℕ → NT F) {a : OA F Con Rol}
    (ha : ∀ j, a.term? ≠ some (.z j)) :
    instX ρ σ a = SyncEq.rwA ρ (inst σ' a) := by
  rcases a with B | ⟨B, s⟩ | ⟨R, s⟩ | ⟨R, s⟩
  · rfl
  all_goals rcases s with j | i
  all_goals first | exact absurd rfl (ha j) | rfl

/-- **The local obligation.**  For clauses of shape `RShape`, `RealOK.loc` at
an element with valuation `V` and redirection `ρ` follows from the
context-language instances in `V ∘ l` (`hJ`), the neighbour-free instances in
the redirected valuation (`hR`, from `inst_sat_redir`) and the instances with
the neighbour at an individual (`hO`). -/
theorem loc_of {O : List (OClause F Con Rol)} (hs : ∀ oc ∈ O, RShape oc)
    {V : XA F Con Rol Ind → Prop} {ρ : F → Option Ind}
    (hJ : ∀ oc ∈ O, ∀ σ' : ℕ → NT F, (∀ a ∈ instBody σ' oc, V (.l a)) →
      ∃ a ∈ instHead σ' oc, V (.l a))
    (hR : ∀ oc ∈ O, ∀ σ' : ℕ → NT F, (∀ a ∈ instBody σ' oc, a.isV = true ∧ V (.l a)) →
      ∃ a ∈ instHead σ' oc, V (SyncEq.rwA ρ a))
    (hO : ∀ oc ∈ O, ∀ o : Ind, (∃ g ∈ oc.body, g.guards 0) →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => .o o) a)) →
        ∃ a ∈ oc.head, V (instX ρ (fun _ => .o o) a)) :
    ∀ oc ∈ O, ∀ t : NX F Ind, AdmT ρ t →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => t) a)) → ∃ a ∈ oc.head, V (instX ρ (fun _ => t) a) := by
  classical
  intro oc hoc t ht hb
  have hsh := hs oc hoc
  by_cases hg : ∃ g ∈ oc.body, g.guards 0
  · by_cases hto : ∃ o, t = .o o
    · obtain ⟨o, rfl⟩ := hto
      exact hO oc hoc o hg hb
    · push Not at hto
      have hbF := hsh.guarded.1
      have hhF := hsh.noF hg
      obtain ⟨a, ha, hVa⟩ := hJ oc hoc (fun _ => toNT t) (by
        intro a ha
        obtain ⟨b, hb', rfl⟩ := mem_instBody.1 ha
        have := hb b hb'
        rwa [instX_noF ht hto (hbF b hb')] at this)
      obtain ⟨b, hb', rfl⟩ := mem_instHead.1 ha
      exact ⟨b, hb', by rw [instX_noF ht hto (hhF b hb')]; exact hVa⟩
  · have hnz : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? ≠ some (.z j) := by
      intro a ha j hj
      obtain ⟨g, hg', hgj⟩ := hsh.guarded.2 a ha j hj
      have := hsh.zero a ha j hj; subst this
      exact hg ⟨g, hg', hgj⟩
    obtain ⟨a, ha, hVa⟩ := hR oc hoc (fun _ => .y) (by
      intro a ha
      obtain ⟨b, hb', rfl⟩ := mem_instBody.1 ha
      have hz := hnz b (List.mem_append_left _ hb')
      have hf := hsh.guarded.1 b hb'
      have hVb := hb b hb'
      rw [instX_noZ _ (fun _ => .y) hz] at hVb
      rcases b with B | ⟨B, s⟩ | ⟨R, s⟩ | ⟨R, s⟩
      · exact ⟨rfl, hVb⟩
      all_goals rcases s with j | i
      all_goals first | exact absurd rfl (hz j) | simp [OA.hasF, OA.term?] at hf)
    obtain ⟨b, hb', rfl⟩ := mem_instHead.1 ha
    exact ⟨b, hb', by rw [instX_noZ _ (fun _ => .y) (hnz b (List.mem_append_right _ hb'))]; exact hVa⟩

/-- **`RealOK.loc` from a closed context.**  At an element realised by context
`v` with a `Good` local model `J`, an extended valuation `V` that agrees with
`J`, satisfies the extended clauses `SE` closed under DL8-Pred and Eq
(`SyncEq`), and a redirection of successors that `J` puts into nominals, the
local obligation holds once the instances with the neighbour at an individual
do (`hO`). -/
theorem loc_of_closed {Ctx : Type} {O : List (OClause F Con Rol)} (hs : ∀ oc ∈ O, RShape oc)
    {st : CState F Con Rol Ctx} {ord : Ctx → LA F Con Rol → LA F Con Rol → Prop}
    (hcl : ClosedG O st ord) {v : Ctx} {J : LA F Con Rol → Prop}
    (hgood : Good (st := st) (ord := ord) v J)
    (hbodyV : ∀ c ∈ st.S v, ∀ a ∈ c.neg, a.isV = true)
    (hordF : ∀ a b : LA F Con Rol, a.isV = true → b.isV = false → ord v a b)
    {nom : Ind → Con} {SE : Finset (PClause (XA F Con Rol Ind))} (hEq : EqDL8Cl nom (st.S v) SE)
    {J0 : Ind → LA F Con Rol → Prop} {V : XA F Con Rol Ind → Prop} (hag : AgreeX J J0 V)
    (hV : ∀ d ∈ SE, d.sat V) {ρ : F → Option Ind} (hρ : RedirOK nom J ρ)
    (hO : ∀ oc ∈ O, ∀ o : Ind, (∃ g ∈ oc.body, g.guards 0) →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => .o o) a)) →
        ∃ a ∈ oc.head, V (instX ρ (fun _ => .o o) a)) :
    ∀ oc ∈ O, ∀ t : NX F Ind, AdmT ρ t →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => t) a)) → ∃ a ∈ oc.head, V (instX ρ (fun _ => t) a) := by
  refine loc_of hs ?_ ?_ hO
  · intro oc hoc σ' hb
    obtain ⟨a, ha, hJa⟩ := inst_sat (hcl.hyper v) hgood.1 hgood.2 oc hoc σ'
      (fun a ha => (hag.loc a).1 (hb a ha))
    exact ⟨a, ha, (hag.loc a).2 hJa⟩
  · intro oc hoc σ' hb
    exact inst_sat_redir (W := fun a => V (SyncEq.rwA ρ a)) (hcl.hyper v) hgood.2
      (redir_sat hEq hag hV hρ)
      (fun a ha => by simp only [rwA_isV ρ ha]; exact hag.loc a) hbodyV hordF oc hoc σ'
      (fun a ha => ⟨(hb a ha).1, (hag.loc a).1 (hb a ha).2⟩)

end ContextCalculus.CBAlg.Redirect
