import ContextCalculus.KoncludeHT.DType

/-!
# Datatypes with value counts: finite ranges and literals

`DType` assumed that every combination of data atoms allowed by the
datatype theory `axD` has at least `qBound` values.  That fails for finite
ranges (`xsd:boolean`, a finite integer interval) and for literals (a
`__dt__val__` concept has exactly one value), which the bridge's gate
admits.  This file replaces the uniform lower bound by **count axioms**:

* `cax : List (XC × Nat)`, pairs `(c, k)` of a data concept and a number:
  at most `k` values satisfy `c` (`hcax`, valid in the value space).  The
  translation `dElimC` adds `⊤ ⊑ ≤k p.c` for every data role `p` and every
  pair (`cAx`); this is the Lean form of the port's value-count cells and
  enumerated covers (a literal `L` is `(L, 1)`; `xsd:boolean` is the cover
  `B ⊑ T ⊔ F` in `axD` with `(T, 1)`, `(F, 1)`).
* The realizability hypothesis `hreal` now asks, for every type `P`
  allowed by `axD`, for a list of distinct values of type `P` that is
  either at least `qMax` long (`qMax` = the largest number of witnesses one
  data quantifier needs, at least 1; the sum `qBound` is no longer needed)
  or at least `k` long for a count axiom `(c, k)` with `P ⊨ c`.

The completeness construction (`CCtx`) gives every object, for every data
role `p` and type `P`, the first `m` values of a fixed list of values of
type `P`, `m` the number of `p`-successors of type `P` in the model of the
translation (capped).  Prefixes make the data role hierarchy hold
(`p ⊑ q` gives fewer `p`- than `q`-successors), and counting per type
makes every data quantifier keep its truth value.

Main results: `dElimC_sound`, `CCtx.model`, `dElimC_iff`, `ddataC_exact`,
`ddataC_subsumption`.
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

/-- The count axioms `⊤ ⊑ ≤k p.c` for every data role `p`. -/
def cAx (S : DSig) (cax : List (XC × Nat)) : List XGCI :=
  S.dr.flatMap (fun n => cax.map (fun p => (⟨.top, .atMost p.2 ⟨n, false⟩ p.1⟩ : XGCI)))

/-- The translation with count axioms. -/
def dElimC (S : DSig) (axD : List XGCI) (cax : List (XC × Nat)) (O : XTBox) : XTBox :=
  ⟨(dElim S axD O).gcis ++ cAx S cax, O.rias, O.trans, []⟩

/-- The largest number of witnesses a data quantifier of the input needs (at
least 1). -/
def qMax (O : XTBox) (A : XABox) : Nat := ((dqL O A).map dcost).foldr max 1

theorem foldr_max_spec : ∀ l : List Nat, 1 ≤ l.foldr max 1 ∧ ∀ x ∈ l, x ≤ l.foldr max 1
  | [] => by simp
  | x :: l => by
      obtain ⟨h1, h2⟩ := foldr_max_spec l
      simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨le_trans h1 (Nat.le_max_right _ _), Nat.le_max_left _ _,
        fun y hy => le_trans (h2 y hy) (Nat.le_max_right _ _)⟩

theorem one_le_qMax (O : XTBox) (A : XABox) : 1 ≤ qMax O A := (foldr_max_spec _).1

theorem dcost_le_qMax {O : XTBox} {A : XABox} {q : XC} (h : q ∈ dqL O A) : dcost q ≤ qMax O A :=
  (foldr_max_spec _).2 _ (List.mem_map.2 ⟨q, h, rfl⟩)

theorem rel_pos {D : Type} (I : XInterp D) (n : Nat) (x y : D) :
    I.rel ⟨n, false⟩ x y ↔ I.role n x y := by
  simp [XInterp.rel, XInterp.toInterp, Interp.rel]

theorem idxOf_lt_of_mem_take {α : Type} {l : List α} {v : α} :
    ∀ {m : Nat}, v ∈ l.take m → l.idxOf v < m := by
  induction l with
  | nil => intro m h; simp at h
  | cons a l ih =>
      intro m h
      cases m with
      | zero => simp at h
      | succ k =>
          by_cases hv : v = a
          · subst hv; simp
          · rw [List.take_succ_cons, List.mem_cons] at h
            rcases h with h | h
            · exact absurd h hv
            · rw [List.idxOf_cons_ne _ (fun h' => hv (by simpa using h'.symm))]
              have := ih h
              omega

theorem getElem_mem_take {α : Type} {l : List α} {i m : Nat} (hi : i < l.length) (hm : i < m) :
    l[i] ∈ l.take m := by
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

theorem exists_inr {Ob V : Type} : ∀ {l : List (Ob ⊕ V)}, (∀ y ∈ l, ∃ v, y = .inr v) →
    ∃ vs : List V, l = vs.map Sum.inr
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
      obtain ⟨v, rfl⟩ := h y (by simp)
      obtain ⟨vs, hvs⟩ := exists_inr (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact ⟨v :: vs, by rw [hvs]; rfl⟩

/-! ## Soundness -/

section Sound

variable {S : DSig} {V : Type} {ext : Nat → V → Prop} {O : XTBox} {A : XABox} {Ob : Type}
  {I : XInterp (Ob ⊕ V)} {axD : List XGCI} {cax : List (XC × Nat)}

/-- **Soundness of the translation with count axioms.** -/
theorem dElimC_sound (hF : DFrag S axD O A) (hcD : ∀ p ∈ cax, p.1.DataC S.da)
    (hM : IsDModel S ext O A I)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs)
    (hcax : ∀ p ∈ cax, ∀ l : List V, l.Nodup → (∀ v ∈ l, DSatT (fun a => ext a v) p.1) →
      l.length ≤ p.2) :
    (dJ S I).modelsTBox (dElimC S axD cax O) ∧ (dJ S I).modelsABox (dElimA S A) ∧
      ∀ a, a ≠ S.dat → ∀ o, ((dJ S I).atom a (.inl o) ↔ I.atom a (.inl o)) := by
  obtain ⟨h1, h2, h3⟩ := dElim_sound hF hM hvalid
  refine ⟨⟨?_, h1.2.1, h1.2.2.1, by simp [dElimC]⟩, h2, h3⟩
  intro g hg x _
  rcases List.mem_append.1 hg with hg | hg
  · exact h1.1 g hg x ‹_›
  · simp only [cAx, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨n, hn, p, hp, rfl⟩ := hg
    intro l hnd hall
    have hv : ∀ y ∈ l, ∃ v, y = .inr v ∧ DSatT (fun a => ext a v) p.1 := by
      intro y hy
      obtain ⟨hr, hs⟩ := hall y hy
      have hr' : I.role n x y := (rel_pos _ n x y).1 hr
      obtain ⟨o, v, rfl, rfl⟩ := hM.dsort n hn _ _ hr'
      refine ⟨v, rfl, ?_⟩
      rw [dJ_data hF.datda _ (hcD p hp), sat_dataC _ _ (hcD p hp)] at hs
      exact (dsatT_congr (fun a ha => hM.datom a ha v) _ (hcD p hp)).1 hs
    obtain ⟨vs, rfl⟩ := exists_inr (fun y hy => (hv y hy).imp fun _ h => h.1)
    rw [List.length_map]
    refine hcax p hp vs ((List.nodup_map_iff Sum.inr_injective).1 hnd) fun v hvs => ?_
    obtain ⟨v', h1, h2⟩ := hv _ (List.mem_map.2 ⟨v, hvs, rfl⟩)
    cases h1; exact h2

end Sound

/-! ## Completeness -/

/-- A type mentions only data atoms. -/
def DNorm (S : DSig) (P : Nat → Prop) : Prop := ∀ a, P a → a ∈ S.da

/-- The data of the completeness construction with value counts. -/
structure CCtx (S : DSig) (D V : Type) where
  J : XInterp D
  ext : Nat → V → Prop
  axD : List XGCI
  cax : List (XC × Nat)
  L : List XC
  M : Nat
  hM1 : 1 ≤ M
  hML : ∀ q ∈ L, dcost q ≤ M
  hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a)) ∧
      (M ≤ l.length ∨ ∃ p ∈ cax, DSatT P p.1 ∧ p.2 ≤ l.length)
  o₀ : D
  ho₀ : ¬ J.atom S.dat o₀

namespace CCtx

variable {S : DSig} {D V : Type} (C : CCtx S D V)

def Dt (x : D) : Prop := C.J.atom S.dat x

abbrev Ob := {x : D // ¬ C.Dt x}

/-- The type of an element (the data atoms that hold). -/
def Pe (e : D) : Nat → Prop := fun a => a ∈ S.da ∧ C.J.atom a e

def Adm (P : Nat → Prop) : Prop := ∀ g ∈ C.axD, DSatT P g.lhs → DSatT P g.rhs

/-- The values of type `P`. -/
def vl (P : Nat → Prop) : List V := if h : C.Adm P then Classical.choose (C.hreal P h) else []

def cap (P : Nat → Prop) : Nat := min (C.vl P).length C.M

/-- `x` has `m` distinct `n`-successors of type `P`. -/
def HasL (x : D) (n : Nat) (P : Nat → Prop) (m : Nat) : Prop :=
  ∃ w : List D, w.Nodup ∧ w.length = m ∧ ∀ e ∈ w, C.J.role n x e ∧ C.Pe e = P

/-- The number of `n`-successors of type `P`, capped. -/
def mc (x : D) (n : Nat) (P : Nat → Prop) : Nat := Nat.findGreatest (C.HasL x n P) (C.cap P)

theorem vl_spec {P : Nat → Prop} (h : C.Adm P) : (C.vl P).Nodup ∧
    (∀ v ∈ C.vl P, ∀ a ∈ S.da, (C.ext a v ↔ P a)) ∧
    (C.M ≤ (C.vl P).length ∨ ∃ p ∈ C.cax, DSatT P p.1 ∧ p.2 ≤ (C.vl P).length) := by
  have hv : C.vl P = Classical.choose (C.hreal P h) := by simp only [vl, dif_pos h]
  rw [hv]; exact Classical.choose_spec (C.hreal P h)

theorem adm_of_mem {P : Nat → Prop} {v : V} (h : v ∈ C.vl P) : C.Adm P := by
  by_contra hn; simp [vl, dif_neg hn] at h

theorem vl_nodup (P : Nat → Prop) : (C.vl P).Nodup := by
  by_cases h : C.Adm P
  · exact (C.vl_spec h).1
  · simp [vl, dif_neg h]

theorem vl_type {P : Nat → Prop} {v : V} (h : v ∈ C.vl P) : ∀ a ∈ S.da, (C.ext a v ↔ P a) :=
  (C.vl_spec (C.adm_of_mem h)).2.1 v h

theorem norm_eq {P P' : Nat → Prop} {v : V} (hP : DNorm S P) (hP' : DNorm S P') (h : v ∈ C.vl P)
    (h' : v ∈ C.vl P') : P = P' := by
  funext a; apply propext
  have s := C.vl_type h
  have s' := C.vl_type h'
  constructor
  · intro ha; have hd := hP a ha; exact (s' a hd).1 ((s a hd).2 ha)
  · intro ha; have hd := hP' a ha; exact (s a hd).1 ((s' a hd).2 ha)

theorem norm_Pe (e : D) : DNorm S (C.Pe e) := fun _ h => h.1

theorem hasL_zero (x : D) (n : Nat) (P : Nat → Prop) : C.HasL x n P 0 :=
  ⟨[], List.nodup_nil, rfl, by simp⟩

theorem mc_spec (x : D) (n : Nat) (P : Nat → Prop) : C.HasL x n P (C.mc x n P) :=
  Nat.findGreatest_spec (Nat.zero_le _) (C.hasL_zero x n P)

theorem mc_le_cap (x : D) (n : Nat) (P : Nat → Prop) : C.mc x n P ≤ C.cap P := Nat.findGreatest_le _

theorem le_mc {x : D} {n : Nat} {P : Nat → Prop} {m : Nat} (hm : m ≤ C.cap P) (h : C.HasL x n P m) :
    m ≤ C.mc x n P := Nat.le_findGreatest hm h

/-- A list of `mc x n P` distinct `n`-successors of type `P`. -/
def WL (x : D) (n : Nat) (P : Nat → Prop) : List D := Classical.choose (C.mc_spec x n P)

theorem WL_spec (x : D) (n : Nat) (P : Nat → Prop) : (C.WL x n P).Nodup ∧
    (C.WL x n P).length = C.mc x n P ∧ ∀ e ∈ C.WL x n P, C.J.role n x e ∧ C.Pe e = P :=
  Classical.choose_spec (C.mc_spec x n P)

/-- **The two-sorted interpretation.** -/
def dI : XInterp (C.Ob ⊕ V) where
  atom a y := match y with
    | .inl o => C.J.atom a o.1
    | .inr v => C.ext a v
  role n y z := match y, z with
    | .inl o, .inl o' => n ∉ S.dr ∧ C.J.role n o.1 o'.1
    | .inl o, .inr v => n ∈ S.dr ∧ ∃ P, DNorm S P ∧ v ∈ (C.vl P).take (C.mc o.1 n P)
    | _, _ => False
  ind i := if h : ¬ C.Dt (C.J.ind i) then .inl ⟨C.J.ind i, h⟩ else .inl ⟨C.o₀, C.ho₀⟩

theorem dI_relO {r : Role} (hr : ORole S r) (y z : C.Ob ⊕ V) :
    C.dI.rel r y z ↔ ∃ o o' : C.Ob, y = .inl o ∧ z = .inl o' ∧ C.J.rel r o.1 o'.1 := by
  rcases r with ⟨n, b⟩
  have hn := hr.2
  cases b <;> rcases y with o | v <;> rcases z with o' | v' <;>
    simp [XInterp.rel, XInterp.toInterp, Interp.rel, dI, hn]

theorem dI_relD {n : Nat} (hn : n ∈ S.dr) (y z : C.Ob ⊕ V) :
    C.dI.rel ⟨n, false⟩ y z ↔ ∃ (o : C.Ob) (v : V), y = .inl o ∧ z = .inr v ∧
      ∃ P, DNorm S P ∧ v ∈ (C.vl P).take (C.mc o.1 n P) := by
  rw [rel_pos]
  rcases y with o | v <;> rcases z with o' | v' <;> simp [dI, hn]

theorem link {y : C.Ob ⊕ V} {e : D} (h : ∀ a ∈ S.da, (C.dI.atom a y ↔ C.J.atom a e)) {c : XC}
    (hc : c.DataC S.da) : C.dI.sat c y ↔ C.J.sat c e := by
  rw [sat_dataC _ c hc, sat_dataC _ c hc]
  exact dsatT_congr h c hc

theorem sat_Pe {c : XC} (hc : c.DataC S.da) (e : D) : C.J.sat c e ↔ DSatT (C.Pe e) c := by
  rw [sat_dataC _ c hc]
  exact dsatT_congr (fun a ha => by simp [Pe, ha]) c hc

section Facts

variable {O : XTBox} (hJ : C.J.modelsTBox (dElimC S C.axD C.cax O))
include hJ

theorem mem_dElim {g : XGCI} (hg : g ∈ (dElim S C.axD O).gcis) : ∀ x, C.J.sat g.lhs x → C.J.sat g.rhs x :=
  hJ.1 g (List.mem_append_left _ hg)

theorem dt_of_data {n : Nat} (hn : n ∈ S.dr) {x e : D} (h : C.J.role n x e) : C.Dt e := by
  have hg : (⟨.top, .all ⟨n, false⟩ (.atom S.dat)⟩ : XGCI) ∈ (dElim S C.axD O).gcis :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨n, hn, by simp⟩))))
  exact C.mem_dElim hJ hg x trivial e ((rel_pos _ _ _ _).2 h)

theorem ndt_of_obj {r : Role} (hr : ORole S r) {x y : D} (h : C.J.rel r x y) : ¬ C.Dt y := by
  intro hy
  rcases r with ⟨n, b⟩
  have hg : (⟨.atom S.dat, .all (Role.inverse ⟨n, b⟩) .bottom⟩ : XGCI) ∈ (dElim S C.axD O).gcis :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, hr.1, by cases b <;> simp [Role.inverse]⟩))))
  exact C.mem_dElim hJ hg y hy x ((C.J.rel_inverse _ y x).2 h)

theorem adm_of_dt (hax : ∀ g ∈ C.axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da) {e : D} (he : C.Dt e) :
    C.Adm (C.Pe e) := by
  intro g hg h1
  have hm : dGuardD S.dat g ∈ (dElim S C.axD O).gcis :=
    List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩)
  rw [← C.sat_Pe (hax g hg).1] at h1
  rw [← C.sat_Pe (hax g hg).2]
  exact C.mem_dElim hJ hm e ⟨he, h1⟩

theorem cax_le {n : Nat} (hn : n ∈ S.dr) {p : XC × Nat} (hp : p ∈ C.cax) {x : D} {w : List D}
    (hnd : w.Nodup) (hw : ∀ e ∈ w, C.J.role n x e ∧ C.J.sat p.1 e) : w.length ≤ p.2 := by
  have hg : (⟨.top, .atMost p.2 ⟨n, false⟩ p.1⟩ : XGCI) ∈ (dElimC S C.axD C.cax O).gcis :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨p, hp, rfl⟩⟩)
  exact hJ.1 _ hg x trivial w hnd fun e he => ⟨(rel_pos _ _ _ _).2 (hw e he).1, (hw e he).2⟩

variable (hax : ∀ g ∈ C.axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da)
  (hcD : ∀ p ∈ C.cax, p.1.DataC S.da)
include hax hcD

/-- The successors of one type in a short list are within the cap of that
type. -/
theorem filt_le_cap {x : D} {n : Nat} (hn : n ∈ S.dr) {w : List D} (hnd : w.Nodup)
    (hw : ∀ e ∈ w, C.J.role n x e) (hlen : w.length ≤ C.M) {e₀ : D} (he₀ : e₀ ∈ w) :
    (w.filter (fun e => Decidable.decide (C.Pe e = C.Pe e₀))).length ≤ C.cap (C.Pe e₀) := by
  have hf := List.length_filter_le (fun e => Decidable.decide (C.Pe e = C.Pe e₀)) w
  refine le_min ?_ (by omega)
  have hadm := C.adm_of_dt hJ hax (C.dt_of_data hJ hn (hw e₀ he₀))
  rcases (C.vl_spec hadm).2.2 with h | ⟨p, hp, hs, hk⟩
  · omega
  · refine le_trans (C.cax_le hJ hn hp (x := x) (hnd.filter _) fun e he => ?_) hk
    rw [List.mem_filter, decide_eq_true_iff] at he
    exact ⟨hw e he.1, (C.sat_Pe (hcD p hp) e).2 (he.2 ▸ hs)⟩

/-- **From the model of the translation to the two-sorted model**: distinct
data successors (not more than `M`) give as many distinct values. -/
theorem toD {o : C.Ob} {n : Nat} (hn : n ∈ S.dr) {w : List D} (hnd : w.Nodup)
    (hw : ∀ e ∈ w, C.J.role n o.1 e) (hlen : w.length ≤ C.M) :
    ∃ u : List (C.Ob ⊕ V), u.Nodup ∧ u.length = w.length ∧
      ∀ y ∈ u, C.dI.rel ⟨n, false⟩ (.inl o) y ∧ ∃ e ∈ w, ∀ a ∈ S.da, (C.dI.atom a y ↔ C.J.atom a e) := by
  rcases w with _ | ⟨e₀, w'⟩
  · exact ⟨[], List.nodup_nil, rfl, by simp⟩
  set w := e₀ :: w' with hwdef
  have he₀ : e₀ ∈ w := by simp [hwdef]
  let F : D → List D := fun e => w.filter (fun e' => Decidable.decide (C.Pe e' = C.Pe e))
  have hFm : ∀ e ∈ w, e ∈ F e := fun e he => by simp [F, he]
  have hFc : ∀ e ∈ w, (F e).length ≤ C.cap (C.Pe e) := fun e he => C.filt_le_cap hJ hax hcD hn hnd hw hlen he
  have hFmc : ∀ e ∈ w, (F e).length ≤ C.mc o.1 n (C.Pe e) := by
    intro e he
    refine C.le_mc (hFc e he) ⟨F e, hnd.filter _, rfl, fun e' he' => ?_⟩
    rw [List.mem_filter, decide_eq_true_iff] at he'
    exact ⟨hw e' he'.1, he'.2⟩
  have hidx : ∀ e ∈ w, (F e).idxOf e < (C.vl (C.Pe e)).length := by
    intro e he
    have h1 := List.idxOf_lt_length_of_mem (hFm e he)
    have h2 := hFc e he
    have h3 : C.cap (C.Pe e) ≤ (C.vl (C.Pe e)).length := min_le_left _ _
    omega
  have v₀ : V := (C.vl (C.Pe e₀))[0]'(by have := hidx e₀ he₀; omega)
  let f : D → V := fun e => (C.vl (C.Pe e)).getD ((F e).idxOf e) v₀
  have hf : ∀ e (he : e ∈ w), f e = (C.vl (C.Pe e))[(F e).idxOf e]'(hidx e he) := by
    intro e he
    simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx e he), Option.getD_some]
  have hfm : ∀ e ∈ w, f e ∈ C.vl (C.Pe e) := fun e he => by rw [hf e he]; exact List.getElem_mem _
  have hft : ∀ e ∈ w, ∀ a ∈ S.da, (C.ext a (f e) ↔ C.J.atom a e) := by
    intro e he a ha
    rw [C.vl_type (hfm e he) a ha]
    simp [Pe, ha]
  refine ⟨w.map fun e => .inr (f e), hnd.map_on ?_, by simp, ?_⟩
  · intro e₁ h₁ e₂ h₂ heq
    simp only [Sum.inr.injEq] at heq
    have hP : C.Pe e₁ = C.Pe e₂ := C.norm_eq (C.norm_Pe e₁) (C.norm_Pe e₂) (hfm e₁ h₁) (heq ▸ hfm e₂ h₂)
    have hF : F e₁ = F e₂ := by simp only [F, hP]
    have i₁ : (C.vl (C.Pe e₁)).idxOf (f e₁) = (F e₁).idxOf e₁ := by
      rw [hf e₁ h₁]; exact (C.vl_nodup _).idxOf_getElem _ _
    have i₂ : (C.vl (C.Pe e₂)).idxOf (f e₂) = (F e₂).idxOf e₂ := by
      rw [hf e₂ h₂]; exact (C.vl_nodup _).idxOf_getElem _ _
    rw [hP, heq, i₂, ← hF] at i₁
    have m₂ : e₂ ∈ F e₁ := by rw [hF]; exact hFm e₂ h₂
    have g₁ := List.getElem?_idxOf (hFm e₁ h₁)
    have g₂ := List.getElem?_idxOf m₂
    rw [i₁, g₁] at g₂
    exact Option.some.inj g₂
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    refine ⟨(C.dI_relD hn _ _).2 ⟨o, f e, rfl, rfl, C.Pe e, C.norm_Pe e, ?_⟩, e, he, hft e he⟩
    rw [hf e he]
    exact getElem_mem_take _ (lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hFm e he)) (hFmc e he))

/-- **From the two-sorted model to the model of the translation**: distinct
values give as many distinct data successors. -/
theorem fromD {o : C.Ob} {n : Nat} (hn : n ∈ S.dr) {u : List (C.Ob ⊕ V)} (hnd : u.Nodup)
    (hu : ∀ y ∈ u, C.dI.rel ⟨n, false⟩ (.inl o) y) :
    ∃ w : List D, w.Nodup ∧ w.length = u.length ∧
      ∀ e ∈ w, C.J.role n o.1 e ∧ ∃ y ∈ u, ∀ a ∈ S.da, (C.dI.atom a y ↔ C.J.atom a e) := by
  have hin : ∀ y ∈ u, ∃ v, y = .inr v ∧ ∃ P, DNorm S P ∧ v ∈ (C.vl P).take (C.mc o.1 n P) := by
    intro y hy
    obtain ⟨o1, v, h1, rfl, h⟩ := (C.dI_relD hn _ _).1 (hu y hy)
    cases h1; exact ⟨v, rfl, h⟩
  obtain ⟨vs, rfl⟩ := exists_inr (fun y hy => (hin y hy).imp fun _ h => h.1)
  have hP : ∀ v ∈ vs, ∃ P, DNorm S P ∧ v ∈ (C.vl P).take (C.mc o.1 n P) := by
    intro v hv
    obtain ⟨v', h1, h2⟩ := hin _ (List.mem_map.2 ⟨v, hv, rfl⟩)
    cases h1; exact h2
  let PV : V → (Nat → Prop) := fun v =>
    if h : ∃ P, DNorm S P ∧ v ∈ (C.vl P).take (C.mc o.1 n P) then Classical.choose h else fun _ => False
  have hPV : ∀ v ∈ vs, DNorm S (PV v) ∧ v ∈ (C.vl (PV v)).take (C.mc o.1 n (PV v)) := by
    intro v hv
    simp only [PV, dif_pos (hP v hv)]
    exact Classical.choose_spec (hP v hv)
  let g : V → D := fun v => (C.WL o.1 n (PV v)).getD ((C.vl (PV v)).idxOf v) o.1
  have hlt : ∀ v ∈ vs, (C.vl (PV v)).idxOf v < (C.WL o.1 n (PV v)).length := by
    intro v hv
    rw [(C.WL_spec _ _ _).2.1]
    exact idxOf_lt_of_mem_take (hPV v hv).2
  have hg : ∀ v (hv : v ∈ vs), g v = (C.WL o.1 n (PV v))[(C.vl (PV v)).idxOf v]'(hlt v hv) := by
    intro v hv
    simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt v hv), Option.getD_some]
  have hgm : ∀ v ∈ vs, g v ∈ C.WL o.1 n (PV v) := fun v hv => by rw [hg v hv]; exact List.getElem_mem _
  have hgP : ∀ v ∈ vs, C.Pe (g v) = PV v := fun v hv => ((C.WL_spec _ _ _).2.2 _ (hgm v hv)).2
  have hvm : ∀ v ∈ vs, v ∈ C.vl (PV v) := fun v hv => List.mem_of_mem_take (hPV v hv).2
  refine ⟨vs.map g, ?_, by simp, ?_⟩
  · rw [List.nodup_map_iff Sum.inr_injective] at hnd
    refine hnd.map_on fun v₁ h₁ v₂ h₂ heq => ?_
    have hPP : PV v₁ = PV v₂ := by rw [← hgP v₁ h₁, ← hgP v₂ h₂, heq]
    have e1 := hg v₁ h₁
    have e2 := hg v₂ h₂
    have hW := (C.WL_spec o.1 n (PV v₂)).1
    have hi : (C.vl (PV v₁)).idxOf v₁ = (C.vl (PV v₂)).idxOf v₂ := by
      have h3 : (C.WL o.1 n (PV v₂))[(C.vl (PV v₂)).idxOf v₁]'(by rw [← hPP]; exact hlt v₁ h₁) =
          (C.WL o.1 n (PV v₂))[(C.vl (PV v₂)).idxOf v₂]'(hlt v₂ h₂) := by
        rw [← e2, ← heq, e1]
        congr 1 <;> simp [hPP]
      rw [hPP]
      exact (hW.getElem_inj_iff).1 h3
    have g₁ := List.getElem?_idxOf (hvm v₁ h₁)
    have g₂ := List.getElem?_idxOf (hvm v₂ h₂)
    rw [hi, hPP] at g₁
    rw [g₁] at g₂
    exact Option.some.inj g₂
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    refine ⟨((C.WL_spec _ _ _).2.2 _ (hgm v hv)).1, .inr v, List.mem_map.2 ⟨v, hv, rfl⟩,
      fun a ha => ?_⟩
    show C.ext a v ↔ C.J.atom a (g v)
    rw [C.vl_type (hvm v hv) a ha, ← hgP v hv]
    simp [Pe, ha]

theorem obj_to {r : Role} (hr : ORole S r) {o : C.Ob} {P : D → Prop} {Q : C.Ob ⊕ V → Prop}
    (hPQ : ∀ o' : C.Ob, Q (.inl o') → P o'.1) {l : List (C.Ob ⊕ V)} (hnd : l.Nodup)
    (hall : ∀ y ∈ l, C.dI.rel r (.inl o) y ∧ Q y) :
    ∃ l' : List D, l'.Nodup ∧ l'.length = l.length ∧ ∀ y ∈ l', C.J.rel r o.1 y ∧ P y := by
  have hin : ∀ y ∈ l, ∃ o' : C.Ob, y = .inl o' ∧ C.J.rel r o.1 o'.1 := by
    intro y hy
    obtain ⟨o1, o', h1, rfl, h⟩ := (C.dI_relO hr _ _).1 (hall y hy).1
    cases h1; exact ⟨o', rfl, h⟩
  let h' : C.Ob ⊕ V → D := fun y => Sum.elim (fun o => o.1) (fun _ => C.o₀) y
  refine ⟨l.map h', hnd.map_on ?_, by simp, ?_⟩
  · intro y1 hy1 y2 hy2 heq
    obtain ⟨o1, rfl, -⟩ := hin y1 hy1
    obtain ⟨o2, rfl, -⟩ := hin y2 hy2
    simp only [h', Sum.elim_inl] at heq
    rw [Subtype.ext heq]
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    obtain ⟨o', rfl, hrel⟩ := hin y0 hy0
    exact ⟨hrel, hPQ o' (hall _ hy0).2⟩

theorem obj_from {r : Role} (hr : ORole S r) {o : C.Ob} {P : D → Prop} {Q : C.Ob ⊕ V → Prop}
    (hPQ : ∀ o' : C.Ob, P o'.1 → Q (.inl o')) {l' : List D} (hnd : l'.Nodup)
    (hall : ∀ y ∈ l', C.J.rel r o.1 y ∧ P y) :
    ∃ l : List (C.Ob ⊕ V), l.Nodup ∧ l.length = l'.length ∧ ∀ y ∈ l, C.dI.rel r (.inl o) y ∧ Q y := by
  have hnd' : ∀ y ∈ l', ¬ C.Dt y := fun y hy => C.ndt_of_obj hJ hr (hall y hy).1
  let g : D → C.Ob ⊕ V := fun y => if h : ¬ C.Dt y then .inl ⟨y, h⟩ else .inl ⟨C.o₀, C.ho₀⟩
  refine ⟨l'.map g, hnd.map_on ?_, by simp, ?_⟩
  · intro y1 hy1 y2 hy2 heq
    simp only [g, dif_pos (hnd' y1 hy1), dif_pos (hnd' y2 hy2), Sum.inl.injEq] at heq
    exact congrArg Subtype.val heq
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    simp only [g, dif_pos (hnd' y0 hy0)]
    exact ⟨(C.dI_relO hr _ _).2 ⟨o, ⟨y0, hnd' y0 hy0⟩, rfl, rfl, (hall y0 hy0).1⟩,
      hPQ ⟨y0, hnd' y0 hy0⟩ (hall y0 hy0).2⟩

theorem truth (hind : ∀ i ∈ S.ainds, ¬ C.Dt (C.J.ind i)) :
    ∀ c : XC, c.ObjC S → c.dq ⊆ C.L → ∀ o : C.Ob, (C.dI.sat c (.inl o) ↔ C.J.sat c o.1) := by
  intro c
  induction c with
  | top => intros; simp [XInterp.sat]
  | bottom => intros; simp [XInterp.sat]
  | atom a => intros; rfl
  | nom i =>
      intro hc _ o
      have hi : C.dI.ind i = .inl ⟨C.J.ind i, hind i hc⟩ := by simp only [dI, dif_pos (hind i hc)]
      simp only [XInterp.sat, hi, Sum.inl.injEq, Subtype.ext_iff]
  | not c ih => intro hc hq o; simp only [XInterp.sat, ih hc hq o]
  | and c d ihc ihd =>
      intro hc hq o
      have h1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      have h2 : d.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat, ihc hc.1 h1 o, ihd hc.2 h2 o]
  | or c d ihc ihd =>
      intro hc hq o
      have h1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      have h2 : d.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat, ihc hc.1 h1 o, ihd hc.2 h2 o]
  | self r =>
      intro hc _ o
      simp only [XInterp.sat, C.dI_relO hc]
      constructor
      · rintro ⟨o1, o2, h1, h2, h⟩; cases h1; cases h2; exact h
      · intro h; exact ⟨o, o, rfl, rfl, h⟩
  | allw w c _ => intro hc; exact absurd hc id
  | some r c ih =>
      intro hc hq o
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · rintro ⟨y, hy, hs⟩
          obtain ⟨o1, o', h1, rfl, h⟩ := (C.dI_relO hr _ _).1 hy
          cases h1
          exact ⟨o'.1, h, (ih hc hq1 o').1 hs⟩
        · rintro ⟨y, hy, hs⟩
          have hy' := C.ndt_of_obj hJ hr hy
          exact ⟨.inl ⟨y, hy'⟩, (C.dI_relO hr _ _).2 ⟨o, ⟨y, hy'⟩, rfl, rfl, hy⟩,
            (ih hc hq1 ⟨y, hy'⟩).2 hs⟩
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        constructor
        · rintro ⟨y, hy, hs⟩
          obtain ⟨w, -, hl, hw⟩ := C.fromD hJ hax hcD hn (List.nodup_singleton y) (by simpa using hy)
          obtain ⟨e, he⟩ : ∃ e, e ∈ w := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hre, y', hy', hlk⟩ := hw e he
          simp only [List.mem_singleton] at hy'; subst hy'
          exact ⟨e, (rel_pos _ _ _ _).2 hre, (C.link hlk hc).1 hs⟩
        · rintro ⟨e, he, hs⟩
          obtain ⟨u, -, hl, hu⟩ := C.toD hJ hax hcD hn (List.nodup_singleton e)
            (by simpa using (rel_pos _ _ _ _).1 he) (by simpa using C.hM1)
          obtain ⟨y, hy⟩ : ∃ y, y ∈ u := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hry, e', he', hlk⟩ := hu y hy
          simp only [List.mem_singleton] at he'; subst he'
          exact ⟨y, hry, (C.link hlk hc).2 hs⟩
  | all r c ih =>
      intro hc hq o
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · intro h y hy
          have hy' := C.ndt_of_obj hJ hr hy
          exact (ih hc hq1 ⟨y, hy'⟩).1 (h _ ((C.dI_relO hr _ _).2 ⟨o, ⟨y, hy'⟩, rfl, rfl, hy⟩))
        · intro h y hy
          obtain ⟨o1, o', h1, rfl, hj⟩ := (C.dI_relO hr _ _).1 hy
          cases h1
          exact (ih hc hq1 o').2 (h _ hj)
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        constructor
        · intro h e he
          obtain ⟨u, -, hl, hu⟩ := C.toD hJ hax hcD hn (List.nodup_singleton e)
            (by simpa using (rel_pos _ _ _ _).1 he) (by simpa using C.hM1)
          obtain ⟨y, hy⟩ : ∃ y, y ∈ u := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hry, e', he', hlk⟩ := hu y hy
          simp only [List.mem_singleton] at he'; subst he'
          exact (C.link hlk hc).1 (h y hry)
        · intro h y hy
          obtain ⟨w, -, hl, hw⟩ := C.fromD hJ hax hcD hn (List.nodup_singleton y) (by simpa using hy)
          obtain ⟨e, he⟩ : ∃ e, e ∈ w := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hre, y', hy', hlk⟩ := hw e he
          simp only [List.mem_singleton] at hy'; subst hy'
          exact (C.link hlk hc).2 (h e ((rel_pos _ _ _ _).2 hre))
  | atLeast n r c ih =>
      intro hc hq o
      have hq0 : XC.atLeast n r c ∈ C.L := hq (by simp [XC.dq])
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · rintro ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.obj_to hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').1 h) hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
        · rintro ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.obj_from hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').2 h) hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
      · rcases r with ⟨m, b⟩
        obtain ⟨hb, hm⟩ := hr
        simp only at hb hm; subst hb
        constructor
        · rintro ⟨l, hnd, hlen, hall⟩
          obtain ⟨w, h1, h2, h3⟩ := C.fromD hJ hax hcD hm hnd (fun y hy => (hall y hy).1)
          refine ⟨w, h1, h2.trans hlen, fun e he => ?_⟩
          obtain ⟨hre, y, hy, hlk⟩ := h3 e he
          exact ⟨(rel_pos _ _ _ _).2 hre, (C.link hlk hc).1 (hall y hy).2⟩
        · rintro ⟨w, hnd, hlen, hall⟩
          have hM := C.hML _ hq0
          simp only [dcost] at hM
          obtain ⟨u, h1, h2, h3⟩ := C.toD hJ hax hcD hm hnd (fun e he => (rel_pos _ _ _ _).1 (hall e he).1)
            (by omega)
          refine ⟨u, h1, h2.trans hlen, fun y hy => ?_⟩
          obtain ⟨hry, e, he, hlk⟩ := h3 y hy
          exact ⟨hry, (C.link hlk hc).2 (hall e he).2⟩
  | atMost n r c ih =>
      intro hc hq o
      have hq0 : XC.atMost n r c ∈ C.L := hq (by simp [XC.dq])
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · intro h l' hnd hall
          obtain ⟨l, h1, h2, h3⟩ := C.obj_from hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').2 h) hnd hall
          have := h l h1 h3; omega
        · intro h l hnd hall
          obtain ⟨l', h1, h2, h3⟩ := C.obj_to hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').1 h) hnd hall
          have := h l' h1 h3; omega
      · rcases r with ⟨m, b⟩
        obtain ⟨hb, hm⟩ := hr
        simp only at hb hm; subst hb
        constructor
        · intro h w hnd hall
          by_contra hlt
          have hM := C.hML _ hq0
          simp only [dcost] at hM
          have ht : (w.take (n + 1)).length = n + 1 := by simp; omega
          obtain ⟨u, h1, h2, h3⟩ := C.toD hJ hax hcD hm (w := w.take (n + 1)) (hnd.sublist (List.take_sublist _ _))
            (fun e he => (rel_pos _ _ _ _).1 (hall e (List.mem_of_mem_take he)).1) (by omega)
          have := h u h1 fun y hy => by
            obtain ⟨hry, e, he, hlk⟩ := h3 y hy
            exact ⟨hry, (C.link hlk hc).2 (hall e (List.mem_of_mem_take he)).2⟩
          omega
        · intro h l hnd hall
          obtain ⟨w, h1, h2, h3⟩ := C.fromD hJ hax hcD hm hnd (fun y hy => (hall y hy).1)
          have := h w h1 fun e he => by
            obtain ⟨hre, y, hy, hlk⟩ := h3 e he
            exact ⟨(rel_pos _ _ _ _).2 hre, (C.link hlk hc).1 (hall y hy).2⟩
          omega

end Facts

/-- **Completeness of the translation with count axioms**: the two-sorted
interpretation built from a model of the translated TBox and ABox is a
two-sorted model. -/
theorem model {O : XTBox} {A : XABox} (hF : DFrag S C.axD O A) (hcD : ∀ p ∈ C.cax, p.1.DataC S.da)
    (hL : C.L = dqL O A) (hJ : C.J.modelsTBox (dElimC S C.axD C.cax O))
    (hJA : C.J.modelsABox (dElimA S A)) :
    IsDModel S C.ext O A C.dI := by
  have hax := hF.axD
  have hind : ∀ i ∈ S.ainds, ¬ C.Dt (C.J.ind i) := by
    intro i hi
    exact hJA.1 (i, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩))
  have hieq : ∀ i (hi : i ∈ S.ainds), C.dI.ind i = .inl ⟨C.J.ind i, hind i hi⟩ := by
    intro i hi; simp only [dI, dif_pos (hind i hi)]
  have htr := C.truth hJ hax hcD hind
  have hsub : ∀ g ∈ O.gcis, g.lhs.dq ⊆ C.L ∧ g.rhs.dq ⊆ C.L := by
    intro g hg
    rw [hL]
    exact ⟨fun q h => by simp only [dqL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inl h⟩,
      fun q h => by simp only [dqL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inr h⟩⟩
  refine ⟨?_, ?_, fun _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dI] at h
    · exact absurd hn h.1
    · exact ⟨o, v', rfl, rfl⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dI] at h
    · exact ⟨o, o', rfl, rfl⟩
    · exact absurd h.1 hn
  · intro i
    by_cases h : ¬ C.Dt (C.J.ind i)
    · exact ⟨⟨C.J.ind i, h⟩, by simp only [dI, dif_pos h]⟩
    · exact ⟨⟨C.o₀, C.ho₀⟩, by simp only [dI, dif_neg h]⟩
  · intro g hg o hl
    rw [htr _ (hF.gcis g hg).1 (hsub g hg).1] at hl
    rw [htr _ (hF.gcis g hg).2 (hsub g hg).2]
    exact C.mem_dElim hJ (g := dGuard S.dat g) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨g, hg, rfl⟩))) o.1 ⟨o.2, hl⟩
  · intro a ha x y h
    rcases hF.rias a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨o, o', rfl, rfl, hj⟩ := (C.dI_relO h1 _ _).1 h
      exact (C.dI_relO h2 _ _).2 ⟨o, o', rfl, rfl, hJ.2.1 a ha _ _ hj⟩
    · rcases a with ⟨⟨n₁, b₁⟩, ⟨n₂, b₂⟩⟩
      obtain ⟨hb₁, hn₁⟩ := h1
      obtain ⟨hb₂, hn₂⟩ := h2
      simp only at hb₁ hb₂ hn₁ hn₂; subst hb₁; subst hb₂
      obtain ⟨o, v, rfl, rfl, P, hP, hv⟩ := (C.dI_relD hn₁ _ _).1 h
      have hria : ∀ e, C.J.role n₁ o.1 e → C.J.role n₂ o.1 e := fun e he =>
        (rel_pos _ _ _ _).1 (hJ.2.1 _ ha o.1 e ((rel_pos _ _ _ _).2 he))
      have hle : C.mc o.1 n₁ P ≤ C.mc o.1 n₂ P := by
        obtain ⟨w, h1, h2, h3⟩ := C.mc_spec o.1 n₁ P
        exact C.le_mc (C.mc_le_cap _ _ _) ⟨w, h1, h2, fun e he => ⟨hria e (h3 e he).1, (h3 e he).2⟩⟩
      exact (C.dI_relD hn₂ _ _).2 ⟨o, v, rfl, rfl, P, hP, List.take_subset_take_left _ hle hv⟩
  · intro n hn x y z h1 h2
    have hnd := hF.trans n hn
    rcases x with o | v <;> rcases y with o' | v' <;> rcases z with o'' | v'' <;>
      simp [dI, hnd] at h1 h2 ⊢
    exact hJ.2.2.1 n hn _ _ _ h1 h2
  · intro p hp
    have hp1 := (hF.types p hp)
    show C.dI.sat p.2 (C.dI.ind p.1)
    rw [hieq _ hp1.1, htr _ hp1.2 (by
      rw [hL]; intro q h; simp only [dqL, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨p, hp, h⟩)]
    exact hJA.1 p (List.mem_append_left _ hp)
  · intro p hp
    obtain ⟨hr, h1, h2⟩ := hF.roles p hp
    rw [hieq _ h1, hieq _ h2]
    exact (C.dI_relO hr _ _).2 ⟨_, _, rfl, rfl, hJA.2.1 p hp⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := hF.diff p hp
    rw [hieq _ h1, hieq _ h2]
    intro h
    simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
    exact hJA.2.2 p hp h

end CCtx

/-! ## The restricted search on the translated input -/

section Search

variable {S : DSig} {axD : List XGCI} {cax : List (XC × Nat)} {O : XTBox} {A : XABox}
  {inds : List Nat}

theorem cAx_prop {P : XC → Prop} (hP : ∀ p ∈ cax, ∀ n ∈ S.dr, P .top ∧ P (.atMost p.2 ⟨n, false⟩ p.1)) :
    ∀ g ∈ cAx S cax, P g.lhs ∧ P g.rhs := by
  intro g hg
  simp only [cAx, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨n, hn, p, hp, rfl⟩ := hg
  exact hP p hp n hn

theorem dFragC_shoiq (hF : DFrag S axD O A) (hcD : ∀ p ∈ cax, p.1.DataC S.da)
    (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds) :
    (dElimC S axD cax O).ShoiqFrag inds := by
  refine ⟨rfl, fun g hg d hd => ?_⟩
  have key : g.lhs.SOK (xtop (dElimC S axD cax O)) inds ∧ g.rhs.SOK (xtop (dElimC S axD cax O)) inds := by
    rcases List.mem_append.1 hg with hg | hg
    · exact dElim_gci_prop (P := fun c => c.SOK (xtop (dElimC S axD cax O)) inds)
        (fun c h => ⟨trivial, h⟩) (fun c h => ⟨trivial, h⟩)
        (fun g hg => ⟨sok_congr (T := xtop O) (T' := xtop (dElimC S axD cax O)) (fun _ h => h) _ (hSO g hg).1,
          sok_congr (T := xtop O) (T' := xtop (dElimC S axD cax O)) (fun _ h => h) _ (hSO g hg).2⟩)
        (fun g hg => ⟨dataC_sok _ (hF.axD g hg).1, dataC_sok _ (hF.axD g hg).2⟩)
        (dAx_prop trivial trivial (fun _ => trivial) (fun _ h => h) (fun _ _ h => h)) g hg
    · exact cAx_prop (fun p hp n hn => ⟨trivial, hsimp n hn, dataC_sok _ (hcD p hp)⟩) g hg
  rcases List.mem_append.1 hd with hd | hd
  · exact sok_xsubs _ _ key.1 d hd
  · exact sok_xsubs _ _ key.2 d hd

theorem dFragC_types (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) :
    ∀ e ∈ (dElimA S A).types.map (·.2) ++ [], ∀ d ∈ e.xsubs (dElimC S axD cax O).trans,
      d.ShoiqOK (xtop (dElimC S axD cax O)) inds := by
  intro e he d hd
  simp only [dElimA, List.append_nil, List.map_append, List.map_map, List.mem_append,
    List.mem_map, Function.comp] at he
  rcases he with ⟨p, hp, rfl⟩ | ⟨i, -, rfl⟩
  · exact sok_xsubs _ _ (sok_congr (fun _ h => h) _ (hSA p hp)) d hd
  · exact sok_xsubs _ _ (by simp [XC.SOK] : XC.SOK (xtop (dElimC S axD cax O)) inds (.not (.atom S.dat))) d hd

/-- The hypotheses on the datatype map: `axD` and the count axioms are valid,
and every type allowed by `axD` has enough values. -/
structure DMapOK (S : DSig) {V : Type} (ext : Nat → V → Prop) (axD : List XGCI)
    (cax : List (XC × Nat)) (M : Nat) : Prop where
  valid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs
  count : ∀ p ∈ cax, ∀ l : List V, l.Nodup → (∀ v ∈ l, DSatT (fun a => ext a v) p.1) → l.length ≤ p.2
  real : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a)) ∧
      (M ≤ l.length ∨ ∃ p ∈ cax, DSatT P p.1 ∧ p.2 ≤ l.length)

/-- The translation with count axioms has a model exactly when the input has
a two-sorted model. -/
theorem dElimC_iff {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hD : DMapOK S ext axD cax (qMax O A))
    {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    (∀ (D : Type) (J : XInterp D), J.modelsTBox (dElimC S axD cax O) → ¬ J.modelsABox (dElimA S A)) ↔
      ¬ HasDModel S ext O A := by
  constructor
  · rintro h ⟨Ob, I, hM⟩
    obtain ⟨h1, h2, -⟩ := dElimC_sound hF hcD hM hD.valid hD.count
    exact h _ _ h1 h2
  · intro h D J hJ hJA
    have ho₀ : ¬ J.atom S.dat (J.ind i₀) :=
      hJA.1 (i₀, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i₀, hi₀, rfl⟩))
    let C : CCtx S D V := ⟨J, ext, axD, cax, dqL O A, qMax O A, one_le_qMax O A,
      fun _ hq => dcost_le_qMax hq, hD.real, J.ind i₀, ho₀⟩
    exact h ⟨_, _, C.model hF hcD rfl hJ hJA⟩

/-- **Exact consistency of the datatype fragment with value counts under the
restricted search.**  Finite ranges and literals are count axioms; the search
on the translated input terminates, ends closed or complete, and closes
exactly when the input has no two-sorted model. -/
theorem ddataC_exact {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hD : DMapOK S ext axD cax (qMax O A)) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    Acc (fun T' T => RNextC (xtop (dElimC S axD cax O))
        (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) T T') (NS.init (dElimA S A) inds) ∧
    (RCloses (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ∨
      ∃ S', Relation.ReflTransGen (RNextC (xtop (dElimC S axD cax O))
          (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])) (NS.init (dElimA S A) inds) S' ∧
        RComplete (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) S' ∧
        ¬ S'.Clash (xtop (dElimC S axD cax O)).rias) ∧
    (RCloses (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ↔ ¬ HasDModel S ext O A) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  obtain ⟨hacc, hdec, hiff⟩ := owl_rport_exact_full RChainNV.nmS_inj RChainNV.nmS_inj
    RChainNV.nmS_inj (dFragC_shoiq hF hcD hsimp hSO) (dFragC_types hSA) ht hr hd (hai i₀ hi₀)
  refine ⟨hacc, hdec, hiff.trans ?_⟩
  rw [← xinc_iff_owl RChainNV.nmS_inj RChainNV.nmS_inj RChainNV.nmS_inj]
  exact dElimC_iff hF hcD hD hi₀

/-- **Exact subsumption with respect to TBox and ABox for the datatype
fragment with value counts.** -/
theorem ddataC_subsumption {V : Type} {ext : Nat → V → Prop} {j a b : Nat} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hjn : j ∈ inds) (hj : j ∉ S.ainds) (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j)
    (hAj : A.FreshInd j) (ha : a ∈ S.oa) (hb : b ≠ S.dat)
    (hD : DMapOK S ext axD cax (qMax O A)) :
    Acc (fun T' T => RNextC (xtop (dElimC S axD cax O))
      (nclFrag (dElimC S axD cax O) (aAdd (dElimA S A) j (subT a b)) inds []) T T')
      (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ∧
    (RCloses (xtop (dElimC S axD cax O))
        (nclFrag (dElimC S axD cax O) (aAdd (dElimA S A) j (subT a b)) inds [])
        (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ↔ DEntails S ext O A a b) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  have hfresh' : ∀ g ∈ (dElimC S axD cax O).gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact dElim_gci_prop (P := XC.NoNom j) (fun c h => ⟨trivial, h⟩) (fun c h => ⟨trivial, h⟩) hfresh
        (fun g hg => ⟨dataC_noNom _ (hF.axD g hg).1, dataC_noNom _ (hF.axD g hg).2⟩)
        (dAx_prop trivial trivial (fun _ => trivial) (fun _ h => h) (fun _ _ h => h)) g hg
    · exact cAx_prop (P := XC.NoNom j) (fun p hp n _ => ⟨trivial, (dataC_noNom _ (hcD p hp) : p.1.NoNom j)⟩) g hg
  have hAj' : (dElimA S A).FreshInd j := by
    refine ⟨fun p hp => ?_, hAj.2.1, hAj.2.2⟩
    simp only [dElimA, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨i, hi, rfl⟩
    · exact hAj.1 p hp
    · exact ⟨fun h => hj (h ▸ hi), trivial⟩
  obtain ⟨hacc, -, hiff⟩ := r_subsumption_exactA (a := a) (b := b) (E := [])
    (dFragC_shoiq hF hcD hsimp hSO) hjn hfresh' hAj' (dFragC_types hSA) ht hr hd
  refine ⟨hacc, hiff.trans ⟨?_, ?_⟩⟩
  · intro h Ob I hM o hao
    obtain ⟨h1, h2, h3⟩ := dElimC_sound hF hcD hM hD.valid hD.count
    exact (h3 b hb o).1 (h _ _ h1 h2 _ ((h3 a (hF.oa a ha).2 o).2 hao))
  · intro h D J hJ hJA x hxa
    have hx : ¬ J.atom S.dat x := hJ.1 ⟨.atom a, .not (.atom S.dat)⟩
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))))) x hxa
    let C : CCtx S D V := ⟨J, ext, axD, cax, dqL O A, qMax O A, one_le_qMax O A,
      fun _ hq => dcost_le_qMax hq, hD.real, x, hx⟩
    exact h _ _ (C.model hF hcD rfl hJ hJA) ⟨x, hx⟩ hxa

end Search

end

end ContextCalculus.KoncludeHT
