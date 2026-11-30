import ContextCalculus.CBAlg.FrontCheckT

/-!
# Nominals in the frontend half

KM writes a nominal `{o}` of the source as the class name `__nom__o` (the
proxy) and saturates the clause set without the nominal axioms.  The clause
set alone is then sound for the source (every source model is a clause model
with the proxy read as `{o}`), but not always complete: the source may merge
two elements of `{o}` that the clauses keep apart (`posnom_probes/pn1`).

This file gives a per-run condition under which the clause answers are
exact for the source **with the nominal semantics** (each proxy denotes
exactly one element), whatever the polarity of the nominals:

* the run is closed not only for the clause set `O` but also for
  `Op = O ++ U`, where `U` holds `n(x) ∧ P(x) → ⊥` for every nominal proxy
  `n` and every name `P` outside a set `τ n` of names entailed by `n`
  (`Entails O n P`, read off the run's contexts whose core is `{n(x)}` or
  empty).  Every model of `Op` is then **uniform** on `n`: each element of
  `n` has exactly the names `τ n` (`unif_of_model`);
* every clause of `Op` is **merge-safe** (`msB`): no Skolem term in the body,
  at most one role atom in the body, no Skolem term in the head of a clause
  with a body role atom, every neighbour variable guarded;
* `Op` does not make any proxy unsatisfiable (a root of `n` without the
  empty clause).

Then a model of `Op` with an element `d` gives a model of `Op` in which
every proxy has exactly one element and some element has the names of `d`
(`nom_witness`: disjoint unions with witnesses of the proxies, `sumI`,
`comp_model`, then merging each proxy's elements into one, `merge_model`,
`merge_all`).  With the frontend check (`frontOK`, proxies read as names)
this gives the readouts `front_entailsNom`, `front_unsatNom`,
`front_consistentNom`: whatever `O` entails the source entails, and whatever
the source entails `Op` entails; the checker's closure of the run for `Op`
and its history for `O` close the circle.
-/

namespace ContextCalculus.CBAlg.FrontNom

open ContextCalculus.CBAlg ContextCalculus.CBAlg.FrontCheck

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-! ## Merge-safe clauses -/

def isRoleA : OA F Con Rol → Bool
  | .out _ _ => true
  | .inn _ _ => true
  | _ => false

/-- `g` is a role atom between `x` and `z_j`. -/
def gj (j : ℕ) : OA F Con Rol → Bool
  | .out _ (.z k) => k == j
  | .inn _ (.z k) => k == j
  | _ => false

def zGuard (oc : OClause F Con Rol) (a : OA F Con Rol) : Bool :=
  match a.term? with
  | some (.z j) => oc.body.any (gj j)
  | _ => true

/-- Merge-safe clause. -/
def msB (oc : OClause F Con Rol) : Bool :=
  oc.body.all (fun a => !a.hasF) &&
  decide ((oc.body.filter isRoleA).length ≤ 1) &&
  (!oc.body.any isRoleA || oc.head.all (fun a => !a.hasF)) &&
  (oc.body ++ oc.head).all (zGuard oc)

theorem gj_spec {j : ℕ} {g : OA F Con Rol} (h : gj j g = true) :
    isRoleA g = true ∧ g.term? = some (.z j) := by
  cases g with
  | cx _ => simp [gj] at h
  | cn _ _ => simp [gj] at h
  | out R t => cases t with
    | z k => simp [gj] at h; subst h; exact ⟨rfl, rfl⟩
    | f _ => simp [gj] at h
  | inn R t => cases t with
    | z k => simp [gj] at h; subst h; exact ⟨rfl, rfl⟩
    | f _ => simp [gj] at h

theorem mem_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => simp at ha
  | [x], _ =>
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
  | _ :: _ :: _, h => simp at h

section MS

variable {oc : OClause F Con Rol} (hm : msB oc = true)
include hm

theorem ms_noF {a : OA F Con Rol} (ha : a ∈ oc.body) : a.hasF = false := by
  simp only [msB, Bool.and_eq_true, List.all_eq_true] at hm
  simpa using hm.1.1.1 a ha

theorem ms_uniq {a b : OA F Con Rol} (ha : a ∈ oc.body) (har : isRoleA a = true)
    (hb : b ∈ oc.body) (hbr : isRoleA b = true) : a = b := by
  simp only [msB, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact mem_le_one hm.1.1.2 (List.mem_filter.2 ⟨ha, har⟩) (List.mem_filter.2 ⟨hb, hbr⟩)

theorem ms_headF {g a : OA F Con Rol} (hg : g ∈ oc.body) (hgr : isRoleA g = true)
    (ha : a ∈ oc.head) : a.hasF = false := by
  simp only [msB, Bool.and_eq_true, List.all_eq_true] at hm
  have h3 := hm.1.2
  have : oc.body.any isRoleA = true := List.any_eq_true.2 ⟨g, hg, hgr⟩
  rw [this] at h3
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h3
  simpa using h3 a ha

theorem ms_guard {a : OA F Con Rol} (ha : a ∈ oc.body ++ oc.head) {j : ℕ}
    (hj : a.term? = some (.z j)) : ∃ g ∈ oc.body, gj j g = true := by
  simp only [msB, Bool.and_eq_true, List.all_eq_true] at hm
  have := hm.2 a ha
  simp only [zGuard, hj, List.any_eq_true] at this
  exact this

/-- With a body role atom `g` to `z_j`, every neighbour variable is `z_j`. -/
theorem ms_onej {g : OA F Con Rol} (hg : g ∈ oc.body) (hgr : isRoleA g = true) {j : ℕ}
    (hgj : g.term? = some (.z j)) {a : OA F Con Rol} (ha : a ∈ oc.body ++ oc.head) {k : ℕ}
    (hk : a.term? = some (.z k)) : k = j := by
  obtain ⟨g', hg', hgk⟩ := ms_guard hm ha hk
  obtain ⟨hr', ht'⟩ := gj_spec hgk
  have := ms_uniq hm hg' hr' hg hgr
  subst this
  rw [hgj] at ht'
  simp at ht'
  exact ht'.symm

/-- Without a body role atom there is no neighbour variable. -/
theorem ms_noz (hr : ∀ g ∈ oc.body, isRoleA g = false) {a : OA F Con Rol}
    (ha : a ∈ oc.body ++ oc.head) {k : ℕ} (hk : a.term? = some (.z k)) : False := by
  obtain ⟨g', hg', hgk⟩ := ms_guard hm ha hk
  have := hr g' hg'
  rw [(gj_spec hgk).1] at this
  exact Bool.noConfusion this

end MS

/-! ## Merging the elements of one proxy -/

section Merge

variable {D : Type} (I : Interp F Con Rol D) (n : Con) (e0 : D)

open Classical in
/-- Every element of `n` goes to `e0`. -/
noncomputable def rr (d : D) : D := if I.conc n d then e0 else d

theorem rr_idem (hn : I.conc n e0) (d : D) : rr I n e0 (rr I n e0 d) = rr I n e0 d := by
  unfold rr
  by_cases h : I.conc n d
  · rw [if_pos h, if_pos hn]
  · rw [if_neg h, if_neg h]

theorem lab_rr (hu : ∀ d, I.conc n d → ∀ B, I.conc B d ↔ I.conc B e0) (d : D) (B : Con) :
    I.conc B (rr I n e0 d) ↔ I.conc B d := by
  unfold rr
  by_cases h : I.conc n d
  · rw [if_pos h]; exact (hu d h B).symm
  · rw [if_neg h]

/-- The merged interpretation on the fixed points of `rr`. -/
noncomputable def mI (hn : I.conc n e0) : Interp F Con Rol {d : D // rr I n e0 d = d} where
  conc B a := I.conc B a.1
  role R a b := ∃ a0 b0, rr I n e0 a0 = a.1 ∧ rr I n e0 b0 = b.1 ∧ I.role R a0 b0
  fn i a := ⟨rr I n e0 (I.fn i a.1), rr_idem I n e0 hn _⟩

variable {I n e0}
variable (hn : I.conc n e0) (hu : ∀ d, I.conc n d → ∀ B, I.conc B d ↔ I.conc B e0)
include hu

/-- An atom true at `(d0, b0)` in `I` is true at the merged images. -/
theorem tr (x : {d : D // rr I n e0 d = d}) (e : ℕ → {d : D // rr I n e0 d = d}) (d0 b0 : D)
    (j : ℕ) (hx : rr I n e0 d0 = x.1) (a : OA F Con Rol)
    (ha : ∀ k, a.term? = some (.z k) → k = j ∧ rr I n e0 b0 = (e j).1)
    (hf : a.hasF = false ∨ d0 = x.1) :
    holdsO I d0 (fun _ => b0) a → holdsO (mI I n e0 hn) x e a := by
  intro h
  cases a with
  | cx B =>
    show I.conc B x.1
    rw [← hx]; exact (lab_rr I n e0 hu d0 B).2 h
  | cn B t => cases t with
    | z k =>
      obtain ⟨rfl, hy⟩ := ha k rfl
      show I.conc B (e k).1
      rw [← hy]; exact (lab_rr I n e0 hu b0 B).2 h
    | f i =>
      rcases hf with hf | hf
      · simp [OA.hasF, OA.term?] at hf
      subst hf
      exact (lab_rr I n e0 hu _ B).2 h
  | out R t => cases t with
    | z k =>
      obtain ⟨rfl, hy⟩ := ha k rfl
      exact ⟨d0, b0, hx, hy, h⟩
    | f i =>
      rcases hf with hf | hf
      · simp [OA.hasF, OA.term?] at hf
      subst hf
      exact ⟨x.1, I.fn i x.1, x.2, rfl, h⟩
  | inn R t => cases t with
    | z k =>
      obtain ⟨rfl, hy⟩ := ha k rfl
      exact ⟨b0, d0, hy, hx, h⟩
    | f i =>
      rcases hf with hf | hf
      · simp [OA.hasF, OA.term?] at hf
      subst hf
      exact ⟨I.fn i x.1, x.1, rfl, x.2, h⟩

/-- A body atom that is not a role atom, read back. -/
theorem trB (x : {d : D // rr I n e0 d = d}) (e : ℕ → {d : D // rr I n e0 d = d}) (d0 b0 : D)
    (j : ℕ) (hx : rr I n e0 d0 = x.1) (a : OA F Con Rol)
    (ha : ∀ k, a.term? = some (.z k) → k = j ∧ rr I n e0 b0 = (e j).1)
    (hf : a.hasF = false) (hr : isRoleA a = false) :
    holdsO (mI I n e0 hn) x e a → holdsO I d0 (fun _ => b0) a := by
  intro h
  cases a with
  | cx B =>
    have h' : I.conc B x.1 := h
    rw [← hx] at h'; exact (lab_rr I n e0 hu d0 B).1 h'
  | cn B t => cases t with
    | z k =>
      obtain ⟨rfl, hy⟩ := ha k rfl
      have h' : I.conc B (e k).1 := h
      rw [← hy] at h'; exact (lab_rr I n e0 hu b0 B).1 h'
    | f i => simp [OA.hasF, OA.term?] at hf
  | out R t => simp [isRoleA] at hr
  | inn R t => simp [isRoleA] at hr

omit hu in
/-- A body role atom true in the merged interpretation comes from an edge of `I`. -/
theorem role_pt {g : OA F Con Rol} (hgr : isRoleA g = true) (hgf : g.hasF = false)
    (x : {d : D // rr I n e0 d = d}) (e : ℕ → {d : D // rr I n e0 d = d})
    (h : holdsO (mI I n e0 hn) x e g) :
    ∃ j d0 b0, g.term? = some (.z j) ∧ rr I n e0 d0 = x.1 ∧ rr I n e0 b0 = (e j).1 ∧
      holdsO I d0 (fun _ => b0) g := by
  cases g with
  | cx _ => simp [isRoleA] at hgr
  | cn _ _ => simp [isRoleA] at hgr
  | out R t => cases t with
    | z j =>
      obtain ⟨a0, b0, ha, hb, hr⟩ := h
      exact ⟨j, a0, b0, rfl, ha, hb, hr⟩
    | f _ => simp [OA.hasF, OA.term?] at hgf
  | inn R t => cases t with
    | z j =>
      obtain ⟨b0, a0, hb, ha, hr⟩ := h
      exact ⟨j, a0, b0, rfl, ha, hb, hr⟩
    | f _ => simp [OA.hasF, OA.term?] at hgf

/-- **Merging the elements of a uniform proxy keeps every merge-safe clause.** -/
theorem merge_model {O : List (OClause F Con Rol)} (hms : ∀ oc ∈ O, msB oc = true)
    (hI : Model I O) : Model (mI I n e0 hn) O := by
  intro oc hoc x e hb
  have hm := hms oc hoc
  by_cases hr : ∃ g ∈ oc.body, isRoleA g = true
  · obtain ⟨g, hg, hgr⟩ := hr
    obtain ⟨j, d0, b0, hgj, hx, hy, hg0⟩ :=
      role_pt hn hgr (ms_noF hm hg) x e (hb g hg)
    have hz : ∀ a ∈ oc.body ++ oc.head, ∀ k, a.term? = some (.z k) →
        k = j ∧ rr I n e0 b0 = (e j).1 := fun a ha k hk =>
      ⟨ms_onej hm hg hgr hgj ha hk, hy⟩
    have hbody : ∀ a ∈ oc.body, holdsO I d0 (fun _ => b0) a := by
      intro a ha
      by_cases har : isRoleA a = true
      · rw [ms_uniq hm ha har hg hgr]; exact hg0
      · exact trB hn hu x e d0 b0 j hx a (hz a (List.mem_append_left _ ha)) (ms_noF hm ha)
          (by simpa using har) (hb a ha)
    obtain ⟨a, ha, hah⟩ := hI oc hoc d0 _ hbody
    exact ⟨a, ha, tr hn hu x e d0 b0 j hx a (hz a (List.mem_append_right _ ha))
      (Or.inl (ms_headF hm hg hgr ha)) hah⟩
  · have hr' : ∀ g ∈ oc.body, isRoleA g = false := fun g hg => by
      cases hg' : isRoleA g
      · rfl
      · exact (hr ⟨g, hg, hg'⟩).elim
    have hz : ∀ a ∈ oc.body ++ oc.head, ∀ k, a.term? = some (.z k) →
        k = 0 ∧ rr I n e0 x.1 = (e 0).1 := fun a ha k hk =>
      (ms_noz hm hr' ha hk).elim
    have hbody : ∀ a ∈ oc.body, holdsO I x.1 (fun _ => x.1) a := fun a ha =>
      trB hn hu x e x.1 x.1 0 x.2 a (hz a (List.mem_append_left _ ha)) (ms_noF hm ha)
        (hr' a ha) (hb a ha)
    obtain ⟨a, ha, hah⟩ := hI oc hoc x.1 _ hbody
    exact ⟨a, ha, tr hn hu x e x.1 x.1 0 x.2 a (hz a (List.mem_append_right _ ha))
      (Or.inr rfl) hah⟩

end Merge

/-! ## Uniform proxies, and merging all of them -/

/-- Every element of `n` has exactly the names of `τ`. -/
def Unif {D : Type} (I : Interp F Con Rol D) (n : Con) (τ : Con → Bool) : Prop :=
  ∀ d, I.conc n d → ∀ B, I.conc B d ↔ τ B = true

theorem merge_step {O : List (OClause F Con Rol)} (hms : ∀ oc ∈ O, msB oc = true)
    {D : Type} (I : Interp F Con Rol D) (hI : Model I O) (n : Con) (τ : Con → Bool)
    (hU : Unif I n τ) (hne : ∃ d, I.conc n d) :
    ∃ (D' : Type) (I' : Interp F Con Rol D') (emb : D' → D), Model I' O ∧
      Function.Injective emb ∧ (∀ a B, I'.conc B a ↔ I.conc B (emb a)) ∧
      (∀ d : D, ∃ a, ∀ B, I'.conc B a ↔ I.conc B d) ∧
      (∀ a a', I'.conc n a → I'.conc n a' → a = a') := by
  obtain ⟨e0, he0⟩ := hne
  have hu : ∀ d, I.conc n d → ∀ B, I.conc B d ↔ I.conc B e0 := fun d hd B => by
    rw [hU d hd B, hU e0 he0 B]
  refine ⟨_, mI I n e0 he0, Subtype.val, merge_model he0 hu hms hI, Subtype.val_injective,
    fun _ _ => Iff.rfl, fun d => ⟨⟨rr I n e0 d, rr_idem I n e0 he0 d⟩,
      fun B => lab_rr I n e0 hu d B⟩, ?_⟩
  have key : ∀ a : {d : D // rr I n e0 d = d}, I.conc n a.1 → a.1 = e0 := by
    intro a ha
    have := a.2
    unfold rr at this
    rw [if_pos ha] at this
    exact this.symm
  intro a a' ha ha'
  exact Subtype.ext ((key a ha).trans (key a' ha').symm)

theorem merge_all {O : List (OClause F Con Rol)} (hms : ∀ oc ∈ O, msB oc = true)
    (τ : Con → Con → Bool) : ∀ (L : List Con) {D : Type} (I : Interp F Con Rol D),
    Model I O → (∀ n ∈ L, Unif I n (τ n) ∧ ∃ d, I.conc n d) →
    ∃ (D' : Type) (I' : Interp F Con Rol D') (emb : D' → D), Model I' O ∧
      Function.Injective emb ∧ (∀ a B, I'.conc B a ↔ I.conc B (emb a)) ∧
      (∀ d : D, ∃ a, ∀ B, I'.conc B a ↔ I.conc B d) ∧
      (∀ n ∈ L, ∀ a a', I'.conc n a → I'.conc n a' → a = a')
  | [], D, I, hI, _ =>
    ⟨D, I, id, hI, Function.injective_id, fun _ _ => Iff.rfl, fun d => ⟨d, fun _ => Iff.rfl⟩,
      by simp⟩
  | n :: L, D, I, hI, hL => by
    obtain ⟨hUn, hnen⟩ := hL n (List.mem_cons_self ..)
    obtain ⟨D1, I1, emb1, hI1, hinj1, hlab1, hcov1, hs1⟩ := merge_step hms I hI n (τ n) hUn hnen
    have hL1 : ∀ m ∈ L, Unif I1 m (τ m) ∧ ∃ d, I1.conc m d := by
      intro m hm
      obtain ⟨hUm, d, hd⟩ := hL m (List.mem_cons_of_mem _ hm)
      refine ⟨fun a ha B => ?_, ?_⟩
      · rw [hlab1 a B]; exact hUm _ ((hlab1 a m).1 ha) B
      · obtain ⟨a, ha⟩ := hcov1 d
        exact ⟨a, (ha m).2 hd⟩
    obtain ⟨D2, I2, emb2, hI2, hinj2, hlab2, hcov2, hs2⟩ := merge_all hms τ L I1 hI1 hL1
    refine ⟨D2, I2, emb1 ∘ emb2, hI2, hinj1.comp hinj2, fun a B => ?_, fun d => ?_, ?_⟩
    · rw [hlab2 a B, hlab1 (emb2 a) B]; rfl
    · obtain ⟨a1, h1⟩ := hcov1 d
      obtain ⟨a2, h2⟩ := hcov2 a1
      exact ⟨a2, fun B => (h2 B).trans (h1 B)⟩
    · intro m hm a a' ha ha'
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hinj2 (hs1 _ _ ((hlab2 a m).1 ha) ((hlab2 a' m).1 ha'))
      · exact hs2 m hm a a' ha ha'

/-! ## Disjoint unions of clause models -/

section Sum

/-- Disjoint union of two clause interpretations. -/
def sumI {D1 D2 : Type} (I1 : Interp F Con Rol D1) (I2 : Interp F Con Rol D2) :
    Interp F Con Rol (D1 ⊕ D2) where
  conc B x := match x with
    | .inl d => I1.conc B d
    | .inr d => I2.conc B d
  role R x y := match x, y with
    | .inl a, .inl b => I1.role R a b
    | .inr a, .inr b => I2.role R a b
    | _, _ => False
  fn i x := match x with
    | .inl d => .inl (I1.fn i d)
    | .inr d => .inr (I2.fn i d)

/-- A component `ι : D1 → D` of an interpretation `I`: names, roles and Skolem
functions agree, and every role edge at an element of the component stays
inside it.  Every merge-safe clause of a model of the component holds at its
elements. -/
theorem comp_model {O : List (OClause F Con Rol)} (hms : ∀ oc ∈ O, msB oc = true)
    {D1 D : Type} (I1 : Interp F Con Rol D1) (I : Interp F Con Rol D) (ι : D1 → D)
    (hc : ∀ B d, I.conc B (ι d) ↔ I1.conc B d) (hr : ∀ R a b, I.role R (ι a) (ι b) ↔ I1.role R a b)
    (hf : ∀ i d, I.fn i (ι d) = ι (I1.fn i d))
    (hcl : ∀ R a y, I.role R (ι a) y ∨ I.role R y (ι a) → ∃ b, y = ι b)
    (hI1 : Model I1 O) : ∀ oc ∈ O, ∀ (d : D1) (e : ℕ → D),
      (∀ a ∈ oc.body, holdsO I (ι d) e a) → ∃ a ∈ oc.head, holdsO I (ι d) e a := by
  classical
  intro oc hoc d e hb
  have hm := hms oc hoc
  let e1 : ℕ → D1 := fun j => if h : ∃ b, e j = ι b then h.choose else d
  have hz : ∀ a ∈ oc.body ++ oc.head, ∀ k, a.term? = some (.z k) → e k = ι (e1 k) := by
    intro a ha k hk
    obtain ⟨g, hg, hgk⟩ := ms_guard hm ha hk
    have hgh := hb g hg
    have hex : ∃ b, e k = ι b := by
      cases g with
      | cx _ => simp [gj] at hgk
      | cn _ _ => simp [gj] at hgk
      | out R t => cases t with
        | z k' =>
          simp [gj] at hgk; subst hgk
          exact hcl R d (e k') (Or.inl hgh)
        | f _ => simp [gj] at hgk
      | inn R t => cases t with
        | z k' =>
          simp [gj] at hgk; subst hgk
          exact hcl R d (e k') (Or.inr hgh)
        | f _ => simp [gj] at hgk
    simp only [e1, dif_pos hex]
    exact hex.choose_spec
  have htr : ∀ a ∈ oc.body ++ oc.head, (holdsO I (ι d) e a ↔ holdsO I1 d e1 a) := by
    intro a ha
    cases a with
    | cx B => exact hc B d
    | cn B t => cases t with
      | z k =>
        show I.conc B (e k) ↔ I1.conc B (e1 k)
        rw [hz _ ha k rfl]; exact hc B _
      | f i =>
        show I.conc B (I.fn i (ι d)) ↔ I1.conc B (I1.fn i d)
        rw [hf]; exact hc B _
    | out R t => cases t with
      | z k =>
        show I.role R (ι d) (e k) ↔ I1.role R d (e1 k)
        rw [hz _ ha k rfl]; exact hr R _ _
      | f i =>
        show I.role R (ι d) (I.fn i (ι d)) ↔ I1.role R d (I1.fn i d)
        rw [hf]; exact hr R _ _
    | inn R t => cases t with
      | z k =>
        show I.role R (e k) (ι d) ↔ I1.role R (e1 k) d
        rw [hz _ ha k rfl]; exact hr R _ _
      | f i =>
        show I.role R (I.fn i (ι d)) (ι d) ↔ I1.role R (I1.fn i d) d
        rw [hf]; exact hr R _ _
  obtain ⟨a, ha, hah⟩ := hI1 oc hoc d e1 (fun a ha =>
    (htr a (List.mem_append_left _ ha)).1 (hb a ha))
  exact ⟨a, ha, (htr a (List.mem_append_right _ ha)).2 hah⟩

theorem sum_model {O : List (OClause F Con Rol)} (hms : ∀ oc ∈ O, msB oc = true)
    {D1 D2 : Type} (I1 : Interp F Con Rol D1) (I2 : Interp F Con Rol D2)
    (h1 : Model I1 O) (h2 : Model I2 O) : Model (sumI I1 I2) O := by
  intro oc hoc x e hb
  cases x with
  | inl d =>
    refine comp_model hms I1 (sumI I1 I2) Sum.inl (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      (fun _ _ => rfl) ?_ h1 oc hoc d e hb
    intro R a y hy
    cases y with
    | inl b => exact ⟨b, rfl⟩
    | inr b => rcases hy with hy | hy <;> exact hy.elim
  | inr d =>
    refine comp_model hms I2 (sumI I1 I2) Sum.inr (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      (fun _ _ => rfl) ?_ h2 oc hoc d e hb
    intro R a y hy
    cases y with
    | inl b => rcases hy with hy | hy <;> exact hy.elim
    | inr b => exact ⟨b, rfl⟩

end Sum

/-! ## Uniformity from the closure for `Op`, and the witness -/

/-- The uniformity clause `n(x) ∧ P(x) → ⊥`. -/
def uCl (n P : Con) : OClause F Con Rol := ⟨[.cx n, .cx P], []⟩

theorem unif_of_model {O Op : List (OClause F Con Rol)} (hsub : ∀ oc ∈ O, oc ∈ Op)
    {n : Con} {τ : Con → Bool} (hT : ∀ P, τ P = true → Entails O n P)
    (hU : ∀ P, τ P = false → uCl n P ∈ Op) {D : Type} (I : Interp F Con Rol D)
    (hI : Model I Op) : Unif I n τ := by
  intro d hd B
  cases hB : τ B with
  | true =>
    simp only [iff_true]
    exact hT B hB D I (fun oc hoc => hI oc (hsub oc hoc)) d hd
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro hBd
    obtain ⟨a, ha, -⟩ := hI _ (hU B hB) d (fun _ => d) (by
      intro a ha
      simp only [uCl, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hd
      · exact hBd)
    simp [uCl] at ha

/-- Witnesses of the proxies added by disjoint unions. -/
theorem add_wit {Op : List (OClause F Con Rol)} (hms : ∀ oc ∈ Op, msB oc = true) :
    ∀ (L : List Con), (∀ n ∈ L, ¬ Unsat Op n) → ∀ {D : Type} (J : Interp F Con Rol D),
    Model J Op → ∀ d : D, ∃ (D' : Type) (J' : Interp F Con Rol D'), Model J' Op ∧
      (∀ n ∈ L, ∃ a, J'.conc n a) ∧ ∃ a, ∀ B, J'.conc B a ↔ J.conc B d
  | [], _, D, J, hJ, d => ⟨D, J, hJ, by simp, d, fun _ => Iff.rfl⟩
  | n :: L, hne, D, J, hJ, d => by
    obtain ⟨D1, J1, hJ1, hL1, a1, ha1⟩ :=
      add_wit hms L (fun m hm => hne m (List.mem_cons_of_mem _ hm)) J hJ d
    have hn := hne n (List.mem_cons_self ..)
    simp only [Unsat, not_forall, not_not] at hn
    obtain ⟨D2, J2, hJ2, d2, hd2⟩ := hn
    refine ⟨D1 ⊕ D2, sumI J1 J2, sum_model hms J1 J2 hJ1 hJ2, ?_, .inl a1, ha1⟩
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨.inr d2, hd2⟩
    · obtain ⟨a, ha⟩ := hL1 m hm
      exact ⟨.inl a, ha⟩

/-- **The witness.**  A model of `Op` with an element `d` gives a model of
`Op` in which every proxy has exactly one element, and an element with the
names of `d`. -/
theorem nom_witness {Op : List (OClause F Con Rol)} (hms : ∀ oc ∈ Op, msB oc = true)
    (noms : List Con) (τ : Con → Con → Bool)
    (hunif : ∀ (D : Type) (I : Interp F Con Rol D), Model I Op → ∀ n ∈ noms, Unif I n (τ n))
    (hne : ∀ n ∈ noms, ¬ Unsat Op n) {D : Type} (J : Interp F Con Rol D) (hJ : Model J Op)
    (d : D) : ∃ (D' : Type) (J' : Interp F Con Rol D'), Model J' Op ∧
      (∀ n ∈ noms, ∃ a, J'.conc n a ∧ ∀ a', J'.conc n a' → a' = a) ∧
      ∃ a, ∀ B, J'.conc B a ↔ J.conc B d := by
  obtain ⟨D1, J1, hJ1, hL1, a1, ha1⟩ := add_wit hms noms hne J hJ d
  obtain ⟨D2, J2, -, hJ2, -, -, hcov, hs⟩ := merge_all hms τ noms J1 hJ1
    (fun n hn => ⟨hunif D1 J1 hJ1 n hn, hL1 n hn⟩)
  refine ⟨D2, J2, hJ2, fun n hn => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hL1 n hn
    obtain ⟨a, ha⟩ := hcov b
    exact ⟨a, (ha n).2 hb, fun a' ha' => hs n hn a' a ha' ((ha n).2 hb)⟩
  · obtain ⟨a, ha⟩ := hcov a1
    exact ⟨a, fun B => (ha B).trans (ha1 B)⟩

/-! ## The source semantics with nominals and the readouts -/

/-- Each proxy denotes exactly one element (the semantics of `{o}`). -/
def NomS {D : Type} (I : DI Con Rol D) (noms : List Con) : Prop :=
  ∀ n ∈ noms, ∃ d, I.conc n d ∧ ∀ d', I.conc n d' → d' = d

def DEntailsN (S : List (GAx Con Rol)) (noms : List Con) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModel I S → NomS I noms → ∀ d, I.conc A d → I.conc B d

def DUnsatN (S : List (GAx Con Rol)) (noms : List Con) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModel I S → NomS I noms → ∀ d, ¬ I.conc A d

def DConsistentN (S : List (GAx Con Rol)) (noms : List Con) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModel I S ∧ NomS I noms

section Readouts

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
variable (O0 Op : List (OClause F Con Rol)) (noms : List Con) (τ : Con → Con → Bool)

/-- What the checker establishes for the nominals of a run with clause set `O0`. -/
structure NomOK : Prop where
  sub : ∀ oc ∈ O0, oc ∈ Op
  ms : ∀ oc ∈ Op, msB oc = true
  unif : ∀ (D : Type) (I : Interp F Con Rol D), Model I Op → ∀ n ∈ noms, Unif I n (τ n)
  ne : ∀ n ∈ noms, ¬ Unsat Op n

theorem NomOK.of_clauses (hsub : ∀ oc ∈ O0, oc ∈ Op) (hms : ∀ oc ∈ Op, msB oc = true)
    (hT : ∀ n ∈ noms, ∀ P, τ n P = true → Entails O0 n P)
    (hU : ∀ n ∈ noms, ∀ P, τ n P = false → uCl n P ∈ Op) (hne : ∀ n ∈ noms, ¬ Unsat Op n) :
    NomOK O0 Op noms τ :=
  ⟨hsub, hms, fun _ I hI n hn => unif_of_model hsub (hT n hn) (hU n hn) I hI, hne⟩

variable {fi : FIn F Con Rol}
variable {O0 Op noms τ}

/-- **Named subsumption with nominals.**  What the clauses entail, the
source with the nominal semantics entails; what the source entails, `Op`
entails. -/
theorem front_entailsNom (h : frontOK fi = true) (hN : NomOK fi.O.toList Op noms τ) {A B : Con}
    (hA : fi.psi A = none) (hB : fi.psi B = none) :
    (Entails fi.O.toList A B → DEntailsN fi.S.toList noms A B) ∧
      (DEntailsN fi.S.toList noms A B → Entails Op A B) := by
  constructor
  · intro hE D I hI _ d hAd
    have := hE D (jOf fi I) (model_of_dmodel fi h hI) d ((jOf_name fi I hA d).2 hAd)
    exact (jOf_name fi I hB d).1 this
  · intro hE D J hJ d hAd
    by_contra hBd
    obtain ⟨D', J', hJ', hnom, a, ha⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : Model J' fi.O.toList := fun oc hoc => hJ' oc (hN.sub oc hoc)
    exact hBd ((ha B).1 (hE D' (dI (enl fi.pru J')) (dmodel_of_model fi h hO) hnom a
      ((ha A).2 hAd)))

/-- **Unsatisfiable names with nominals.** -/
theorem front_unsatNom (h : frontOK fi = true) (hN : NomOK fi.O.toList Op noms τ) {A : Con}
    (hA : fi.psi A = none) :
    (Unsat fi.O.toList A → DUnsatN fi.S.toList noms A) ∧
      (DUnsatN fi.S.toList noms A → Unsat Op A) := by
  constructor
  · intro hU D I hI _ d hAd
    exact hU D (jOf fi I) (model_of_dmodel fi h hI) d ((jOf_name fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    obtain ⟨D', J', hJ', hnom, a, ha⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : Model J' fi.O.toList := fun oc hoc => hJ' oc (hN.sub oc hoc)
    exact hU D' (dI (enl fi.pru J')) (dmodel_of_model fi h hO) hnom a ((ha A).2 hAd)

/-- **Consistency with nominals.** -/
theorem front_consistentNom (h : frontOK fi = true) (hN : NomOK fi.O.toList Op noms τ) :
    (Consistent Op → DConsistentN fi.S.toList noms) ∧
      (DConsistentN fi.S.toList noms → Consistent fi.O.toList) := by
  constructor
  · rintro ⟨D, J, ⟨d⟩, hJ⟩
    obtain ⟨D', J', hJ', hnom, a, -⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : Model J' fi.O.toList := fun oc hoc => hJ' oc (hN.sub oc hoc)
    exact ⟨D', dI (enl fi.pru J'), ⟨a⟩, dmodel_of_model fi h hO, hnom⟩
  · rintro ⟨D, I, hne, hI, -⟩
    exact ⟨D, jOf fi I, hne, model_of_dmodel fi h hI⟩

/-! ### With transitive roles (`FrontCheckT`, equality-free runs) -/

def DEntailsTN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) (noms : List Con)
    (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelT I S Fs Ts → NomS I noms → ∀ d, I.conc A d → I.conc B d

def DUnsatTN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol) (noms : List Con)
    (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelT I S Fs Ts → NomS I noms → ∀ d, ¬ I.conc A d

def DConsistentTN (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (noms : List Con) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelT I S Fs Ts ∧ NomS I noms

variable {x : FInT F Con Rol}

theorem front_entailsTNom (h : frontOKT x = true) (hOE : x.OE = O0.map liftE)
    (hN : NomOK O0 Op noms τ) {A B : Con} (hA : x.fi.psi A = none) (hB : x.fi.psi B = none) :
    (Entails O0 A B → DEntailsTN x.fi.S.toList x.Fs x.Ts noms A B) ∧
      (DEntailsTN x.fi.S.toList x.Fs x.Ts noms A B → Entails Op A B) := by
  constructor
  · intro hE D I hI _ d hAd
    have hm : Model (jOf x.fi I) O0 := (modelE_lift_iff _ O0).1 (hOE ▸ modelT_of_dmodelT h hI)
    exact (jOf_name x.fi I hB d).1 (hE D _ hm d ((jOf_name x.fi I hA d).2 hAd))
  · intro hE D J hJ d hAd
    by_contra hBd
    obtain ⟨D', J', hJ', hnom, a, ha⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : ModelE J' x.OE := hOE ▸ (modelE_lift_iff J' O0).2 (fun oc hoc => hJ' oc (hN.sub oc hoc))
    exact hBd ((ha B).1 (hE D' _ (dmodelT_of_modelE h hO) hnom a ((ha A).2 hAd)))

theorem front_unsatTNom (h : frontOKT x = true) (hOE : x.OE = O0.map liftE)
    (hN : NomOK O0 Op noms τ) {A : Con} (hA : x.fi.psi A = none) :
    (Unsat O0 A → DUnsatTN x.fi.S.toList x.Fs x.Ts noms A) ∧
      (DUnsatTN x.fi.S.toList x.Fs x.Ts noms A → Unsat Op A) := by
  constructor
  · intro hU D I hI _ d hAd
    have hm : Model (jOf x.fi I) O0 := (modelE_lift_iff _ O0).1 (hOE ▸ modelT_of_dmodelT h hI)
    exact hU D _ hm d ((jOf_name x.fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    obtain ⟨D', J', hJ', hnom, a, ha⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : ModelE J' x.OE := hOE ▸ (modelE_lift_iff J' O0).2 (fun oc hoc => hJ' oc (hN.sub oc hoc))
    exact hU D' _ (dmodelT_of_modelE h hO) hnom a ((ha A).2 hAd)

theorem front_consistentTNom (h : frontOKT x = true) (hOE : x.OE = O0.map liftE)
    (hN : NomOK O0 Op noms τ) :
    (Consistent Op → DConsistentTN x.fi.S.toList x.Fs x.Ts noms) ∧
      (DConsistentTN x.fi.S.toList x.Fs x.Ts noms → Consistent O0) := by
  constructor
  · rintro ⟨D, J, ⟨d⟩, hJ⟩
    obtain ⟨D', J', hJ', hnom, a, -⟩ := nom_witness hN.ms noms τ hN.unif hN.ne J hJ d
    have hO : ModelE J' x.OE := hOE ▸ (modelE_lift_iff J' O0).2 (fun oc hoc => hJ' oc (hN.sub oc hoc))
    exact ⟨D', _, ⟨a⟩, dmodelT_of_modelE h hO, hnom⟩
  · rintro ⟨D, I, hne, hI, -⟩
    exact ⟨D, jOf x.fi I, hne, (modelE_lift_iff _ O0).1 (hOE ▸ modelT_of_dmodelT h hI)⟩

end Readouts

end ContextCalculus.CBAlg.FrontNom
