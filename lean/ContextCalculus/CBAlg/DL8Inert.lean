import ContextCalculus.CBAlg.Basic

/-!
# DL8 is inert when every nominal is negative

`NomNeg` and `NomSRI` drop KM's DL8 clauses `__nom__o(x) → x ≈ o` and the
`DifferentIndividuals` constraints `a ≈ b → ⊥` from the modelled clause set.
This module proves, over a clause language **with equality atoms and
individual terms**, that this is what the engine does anyway: when no
ontology clause other than DL8 has an equation in its head and the only
head occurrences of a nominal name `__nom__o` are at `o` itself (DL7 and
other ground facts), then

* every clause the calculus keeps satisfies the invariant `Inv`: no head
  equation, and `__nom__o(t)` in a head only for `t = o` (`der_inv`);
* every firing of DL8 has the head `o ≈ o`, which the engine drops as a
  tautology (engine.rs: a clause with `s ≈ s` in its head is a tautology),
  so DL8 never contributes a kept clause; no clause with an equation in its
  body ever fires (its body equation needs a premise with a head
  equation); the rules that need a head equation in a premise (Eq, Factor,
  Join case 3, the merge rules) and Nom (it needs a head equation whose
  instance has a non-individual right-hand side) never fire.  Hence every
  kept clause has a derivation from the ontology clauses **without** DL8
  and without the equation-body constraints (`der_drop`).

The rules are given by what their conclusions are made of (`Inf`), which is
how every rule of the engine is built: Core, Succ, the offer, r-Succ,
Pred, r-Pred, Join cases 1 and 2, Factor-free resolution and Elim take
head atoms of premises under a term map that fixes individuals (`prem`);
Hyper (in any context, with `σ(x)` a variable or an individual) and the
ground facts instantiate an ontology clause with every body atom matched
by a head atom of a premise and the whole instantiated head kept (`onto`);
Eq, Factor, Ineq on a derived equation, Join case 3 and the merge rules
need a head equation in a premise (`eqn`); Nom needs an ontology head
equation whose instance does not end in an individual (`nomr`: the engine
fires it on `y ≈ y` or `y ≈ f(o)`).
-/

namespace ContextCalculus.CBAlg.DL8Inert

variable {Con Rol Tm Ind : Type}

/-- Atoms with equality. -/
inductive At (Con Rol Tm : Type) where
  | con : Con → Tm → At Con Rol Tm
  | rol : Rol → Tm → Tm → At Con Rol Tm
  | eq : Tm → Tm → At Con Rol Tm

structure Cl (Con Rol Tm : Type) where
  body : List (At Con Rol Tm)
  head : List (At Con Rol Tm)

/-- A term map. -/
def At.sub (θ : Tm → Tm) : At Con Rol Tm → At Con Rol Tm
  | .con C t => .con C (θ t)
  | .rol R s t => .rol R (θ s) (θ t)
  | .eq s t => .eq (θ s) (θ t)

variable (nom : Ind → Con) (ind : Ind → Tm)

/-- Term maps of the calculus fix the individuals. -/
def Fixes (θ : Tm → Tm) : Prop := ∀ o, θ (ind o) = ind o

/-- An atom allowed in a kept head: no equation; a nominal name only at its
individual. -/
def InvAt (a : At Con Rol Tm) : Prop :=
  (∀ o t, a = .con (nom o) t → t = ind o) ∧ ∀ s t, a ≠ .eq s t

def Inv (c : Cl Con Rol Tm) : Prop := ∀ a ∈ c.head, InvAt nom ind a

/-- DL8 for some individual: `__nom__o(t) → t ≈ o` (`t` the variable `x`). -/
def IsDL8 (oc : Cl Con Rol Tm) : Prop := ∃ o t, oc = ⟨[.con (nom o) t], [.eq t (ind o)]⟩

/-- The engine keeps no clause with `s ≈ s` in its head. -/
def Kept (c : Cl Con Rol Tm) : Prop := ∀ t, (.eq t t : At Con Rol Tm) ∉ c.head

/-- A head atom of some premise under a term map fixing individuals. -/
def FromPrem (prem : List (Cl Con Rol Tm)) (a : At Con Rol Tm) : Prop :=
  ∃ p ∈ prem, ∃ θ, Fixes ind θ ∧ ∃ b ∈ p.head, a = b.sub θ

/-- The shapes of the conclusions of the engine's rules. -/
inductive Inf (O : List (Cl Con Rol Tm)) (prem : List (Cl Con Rol Tm)) (c : Cl Con Rol Tm) :
    Prop where
  | prem (h : ∀ a ∈ c.head, FromPrem ind prem a)
  | onto (oc : Cl Con Rol Tm) (hoc : oc ∈ O) (σ : Tm → Tm) (hσ : Fixes ind σ)
      (hbody : ∀ b ∈ oc.body, FromPrem ind prem (b.sub σ))
      (hfull : ∀ b ∈ oc.head, b.sub σ ∈ c.head)
      (h : ∀ a ∈ c.head, (∃ b ∈ oc.head, a = b.sub σ) ∨ FromPrem ind prem a)
  | eqn (h : ∃ p ∈ prem, ∃ s t, (.eq s t : At Con Rol Tm) ∈ p.head)
  | nomr (oc : Cl Con Rol Tm) (hoc : oc ∈ O) (s t : Tm) (hst : (.eq s t : At Con Rol Tm) ∈ oc.head)
      (σ : Tm → Tm) (hσf : Fixes ind σ) (hσ : ∀ o, σ t ≠ ind o)

/-- The clauses the calculus keeps. -/
inductive Der (O : List (Cl Con Rol Tm)) : Cl Con Rol Tm → Prop where
  | mk (prem : List (Cl Con Rol Tm)) (c : Cl Con Rol Tm) (hp : ∀ p ∈ prem, Der O p)
      (hi : Inf ind O prem c) (hk : Kept c) : Der O c

/-- The admitted ontology clauses: DL8, or every head atom allowed. -/
def OntOK (O : List (Cl Con Rol Tm)) : Prop :=
  ∀ oc ∈ O, IsDL8 nom ind oc ∨ ∀ b ∈ oc.head, InvAt nom ind b

variable {nom ind}

theorem invAt_sub {θ : Tm → Tm} (hθ : Fixes ind θ) {b : At Con Rol Tm} (hb : InvAt nom ind b) :
    InvAt nom ind (b.sub θ) := by
  refine ⟨fun o t h => ?_, fun s t h => ?_⟩
  · cases b with
    | con C t' =>
      simp only [At.sub, At.con.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hb.1 o t' rfl, hθ]
    | rol _ _ _ => cases h
    | eq _ _ => cases h
  · cases b with
    | con _ _ => cases h
    | rol _ _ _ => cases h
    | eq s' t' => exact hb.2 s' t' rfl

theorem fromPrem_inv {prem : List (Cl Con Rol Tm)} (hp : ∀ p ∈ prem, Inv nom ind p)
    {a : At Con Rol Tm} (h : FromPrem ind prem a) : InvAt nom ind a := by
  obtain ⟨p, hp', θ, hθ, b, hb, rfl⟩ := h
  exact invAt_sub hθ (hp p hp' b hb)

/-- A body atom `__nom__o(σ t)` matched by a premise head forces `σ t = o`. -/
theorem nom_match {prem : List (Cl Con Rol Tm)} (hp : ∀ p ∈ prem, Inv nom ind p) {o : Ind}
    {u : Tm} (h : FromPrem ind prem (.con (nom o) u)) : u = ind o :=
  (fromPrem_inv hp h).1 o u rfl

/-- DL8 never yields a kept conclusion. -/
theorem dl8_dead {prem : List (Cl Con Rol Tm)}
    (hp : ∀ p ∈ prem, Inv nom ind p) {c : Cl Con Rol Tm} (hk : Kept c) {oc : Cl Con Rol Tm}
    (hd : IsDL8 nom ind oc) {σ : Tm → Tm} (hσ : Fixes ind σ)
    (hbody : ∀ b ∈ oc.body, FromPrem ind prem (b.sub σ))
    (hfull : ∀ b ∈ oc.head, b.sub σ ∈ c.head) : False := by
  obtain ⟨o, t, rfl⟩ := hd
  have h1 := nom_match hp (hbody _ (List.mem_singleton_self _))
  have h2 := hfull _ (List.mem_singleton_self _)
  simp only [At.sub, h1] at h2
  rw [hσ o] at h2
  exact hk _ h2

/-- **Every kept clause satisfies the invariant**: no head equation, nominal
names in heads only at their individuals. -/
theorem der_inv {O : List (Cl Con Rol Tm)} (hO : OntOK nom ind O) {c : Cl Con Rol Tm}
    (h : Der ind O c) : Inv nom ind c := by
  induction h with
  | mk prem c _ hi hk ih =>
    cases hi with
    | prem h => exact fun a ha => fromPrem_inv ih (h a ha)
    | onto oc hoc σ hσ hbody hfull h =>
      rcases hO oc hoc with hd | hh
      · exact (dl8_dead ih hk hd hσ hbody hfull).elim
      · intro a ha
        rcases h a ha with ⟨b, hb, rfl⟩ | hf
        · exact invAt_sub hσ (hh b hb)
        · exact fromPrem_inv ih hf
    | eqn h =>
      obtain ⟨p, hp, s, t, hst⟩ := h
      exact ((ih p hp _ hst).2 s t rfl).elim
    | nomr oc hoc s t hst σ hσf hσ' =>
      rcases hO oc hoc with ⟨o, t', rfl⟩ | hh
      · simp only [List.mem_singleton, At.eq.injEq] at hst
        exact (hσ' o (by rw [hst.2, hσf])).elim
      · exact ((hh _ hst).2 s t rfl).elim

/-- **DL8 and the equation-body constraints can be dropped**: every kept
clause has a derivation from any `O'` that contains the ontology clauses
other than DL8 and those with an equation in the body. -/
theorem der_drop {O O' : List (Cl Con Rol Tm)} (hO : OntOK nom ind O)
    (hO' : ∀ oc ∈ O, ¬ IsDL8 nom ind oc → (∀ b ∈ oc.body, ∀ s t, b ≠ .eq s t) → oc ∈ O')
    {c : Cl Con Rol Tm} (h : Der ind O c) : Der ind O' c := by
  induction h with
  | mk prem c hp hi hk ih =>
    have hinv : ∀ p ∈ prem, Inv nom ind p := fun p hp' => der_inv hO (hp p hp')
    refine .mk prem c ih ?_ hk
    cases hi with
    | prem h => exact .prem h
    | onto oc hoc σ hσ hbody hfull h =>
      refine .onto oc (hO' oc hoc (fun hd => dl8_dead hinv hk hd hσ hbody hfull) ?_) σ hσ hbody hfull h
      intro b hb s t hbe
      subst hbe
      exact (fromPrem_inv hinv (hbody _ hb)).2 _ _ rfl
    | eqn h => exact .eqn h
    | nomr oc hoc s t hst σ hσf hσ' =>
      exfalso
      rcases hO oc hoc with ⟨o, t', rfl⟩ | hh
      · simp only [List.mem_singleton, At.eq.injEq] at hst
        exact hσ' o (by rw [hst.2, hσf])
      · exact (hh _ hst).2 s t rfl

/-- No kept clause has an equation in its head. -/
theorem der_no_eq {O : List (Cl Con Rol Tm)} (hO : OntOK nom ind O) {c : Cl Con Rol Tm}
    (h : Der ind O c) : ∀ s t, (.eq s t : At Con Rol Tm) ∉ c.head :=
  fun s t hst => (der_inv hO h _ hst).2 s t rfl

/-! ## Non-vacuity -/

/-- Probe `nn1` shape: individuals `a o`; DL7 `→ __nom__o(o)`, DL8,
`r(a, o)`, the clausified `∃r.{o} ⊑ B`: `r(x, z) ∧ __nom__o(z) → B(x)`.
The fact `→ __nom__o(o)` and the Hyper conclusion `→ B(a)` are kept and
satisfy the invariant; the DL8 firing at `o` is not kept. -/
inductive NC | noma | nomo | B
inductive NT | x | z | a | o

def nvInd : Bool → NT := fun b => if b then .o else .a
def nvNom : Bool → NC := fun b => if b then .nomo else .noma

def dl7 : Cl NC Unit NT := ⟨[], [.con .nomo .o]⟩
def dl8 : Cl NC Unit NT := ⟨[.con .nomo .x], [.eq .x .o]⟩
def ra : Cl NC Unit NT := ⟨[], [.rol () .a .o]⟩
def ex : Cl NC Unit NT := ⟨[.rol () .x .z, .con .nomo .z], [.con .B .x]⟩
def nvO : List (Cl NC Unit NT) := [dl7, dl8, ra, ex]

/-- The substitution `x ↦ a, z ↦ o`. -/
def σ0 : NT → NT | .x => .a | .z => .o | t => t

theorem fixes_id : Fixes nvInd (id : NT → NT) := fun _ => rfl
theorem fixes_σ0 : Fixes nvInd σ0 := fun b => by cases b <;> rfl

theorem nv_ontOK : OntOK nvNom nvInd nvO := by
  intro oc hoc
  simp only [nvO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  · refine Or.inr (fun b hb => ?_)
    simp only [dl7, List.mem_singleton] at hb; subst hb
    exact ⟨fun o t h => (by cases o <;> simp_all [nvInd, nvNom]), fun s t h => (by cases h)⟩
  · exact Or.inl ⟨true, .x, rfl⟩
  · refine Or.inr (fun b hb => ?_)
    simp only [ra, List.mem_singleton] at hb; subst hb
    exact ⟨fun o t h => (by cases h), fun s t h => (by cases h)⟩
  · refine Or.inr (fun b hb => ?_)
    simp only [ex, List.mem_singleton] at hb; subst hb
    exact ⟨fun o t h => (by cases o <;> simp [nvNom] at h), fun s t h => (by cases h)⟩

theorem der_fact {c : Cl NC Unit NT} (hc : c ∈ nvO) (hb : c.body = []) (hk : Kept c) :
    Der nvInd nvO c :=
  .mk [] c (fun _ h => by cases h) (.onto c hc id fixes_id (by simp [hb])
    (fun b hb => by cases b <;> simpa [At.sub] using hb)
    (fun a ha => Or.inl ⟨a, ha, by cases a <;> rfl⟩)) hk

/-- The Hyper conclusion `→ B(a)` is kept: the theorem is not vacuous. -/
theorem nv_der_B : Der nvInd nvO ⟨[], [.con .B .a]⟩ := by
  have h7 : Der nvInd nvO dl7 := der_fact (by simp [nvO]) rfl (fun t h => by simp [dl7] at h)
  have hr : Der nvInd nvO ra := der_fact (by simp [nvO]) rfl (fun t h => by simp [ra] at h)
  refine .mk [ra, dl7] _ (fun p hp => ?_) (.onto ex (by simp [nvO]) σ0 fixes_σ0 ?_ ?_ ?_)
    (fun t h => by simp at h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hr
    · exact h7
  · intro b hb
    simp only [ex, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨ra, by simp, id, fixes_id, .rol () .a .o, by simp [ra], rfl⟩
    · exact ⟨dl7, by simp, id, fixes_id, .con .nomo .o, by simp [dl7], rfl⟩
  · intro b hb; simp only [ex, List.mem_singleton] at hb; subst hb; simp [At.sub, σ0]
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha
    exact Or.inl ⟨.con .B .x, by simp [ex], rfl⟩

/-- Its kept clauses keep the invariant and have DL8-free derivations. -/
theorem nv_inert : Inv nvNom nvInd (⟨[], [.con .B .a]⟩ : Cl NC Unit NT) ∧
    Der nvInd [dl7, ra, ex] ⟨[], [.con .B .a]⟩ := by
  refine ⟨der_inv nv_ontOK nv_der_B, der_drop nv_ontOK (fun oc hoc hd hb => ?_) nv_der_B⟩
  simp only [nvO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  · simp
  · exact (hd ⟨true, .x, rfl⟩).elim
  · simp
  · simp

end ContextCalculus.CBAlg.DL8Inert
