import ContextCalculus.KoncludeHT.DCount
import ContextCalculus.KoncludeHT.DTypeDisj

/-!
# Disjoint data properties with value counts

`DCount`'s construction gives a data role `n` from an object `o` the first
`mc o n P` values of one list `vl P` per type `P`, so different data roles
share values, which `DisjointDataProperties` forbids.  Here (`CCtxD`) every
object and type get **one joint witness list** across the data roles,
`JW o P` (the deduplicated union of the per-role witness lists `WL o n P`),
and value `i` of `vl P` stands for element `i` of `JW o P`: the role `n`
relates `o` to a value exactly when it relates `o` to the element it stands
for.  The data role hierarchy and disjointness of data roles then carry over
element-wise from the model of the translation (`CCtxD.dI_disj`).

`JW o P` must fit into `vl P`:

* a data role `u` above every data role (`hsubu`; in the input `⟨n, u⟩ ∈
  O.rias` for every other data role `n`), so the count axioms on `u` bound
  the data successors of a finite type over all roles together (the
  constraint behind the counterexample `d17`);
* for uncapped types, `|S.dr| · M` values (the sum over the data roles of the
  per-role cap `M`, not the maximum).

Main results: `CCtxD.model`, `CCtxD.dI_disj`, `dElimC_iff_disj`,
`ddataC_disj_exact`.
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

theorem idxOf_getD {α : Type} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup) {i : Nat}
    (hi : i < l.length) (d : α) : l.idxOf (l.getD i d) = i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hnd.idxOf_getElem _ _

theorem getD_mem {α : Type} {l : List α} {i : Nat} (hi : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem _

/-- The role name of a data quantifier. -/
def qname : XC → Nat
  | .some r _ => r.name
  | .all r _ => r.name
  | .atLeast _ r _ => r.name
  | .atMost _ r _ => r.name
  | _ => 0

/-- The data of the completeness construction with value counts. -/
structure CCtxD (S : DSig) (D V : Type) where
  J : XInterp D
  ext : Nat → V → Prop
  axD : List XGCI
  cax : List (XC × Nat)
  L : List XC
  Mf : Nat → Nat
  hML : ∀ q ∈ L, dcost q ≤ Mf (qname q)
  hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
    ∃ l : List V, l.Nodup ∧ (∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a)) ∧
      ((S.dr.map Mf).sum ≤ l.length ∨ ∃ p ∈ cax, DSatT P p.1 ∧ p.2 ≤ l.length)
  o₀ : D
  ho₀ : ¬ J.atom S.dat o₀
  u : Nat
  hu : u ∈ S.dr
  hsubu : ∀ n ∈ S.dr, ∀ x e, J.role n x e → J.role u x e

namespace CCtxD

variable {S : DSig} {D V : Type} (C : CCtxD S D V)

def Dt (x : D) : Prop := C.J.atom S.dat x

abbrev Ob := {x : D // ¬ C.Dt x}

/-- The type of an element (the data atoms that hold). -/
def Pe (e : D) : Nat → Prop := fun a => a ∈ S.da ∧ C.J.atom a e

def Adm (P : Nat → Prop) : Prop := ∀ g ∈ C.axD, DSatT P g.lhs → DSatT P g.rhs

/-- The values of type `P`. -/
def vl (P : Nat → Prop) : List V := if h : C.Adm P then Classical.choose (C.hreal P h) else []

def cap (n : Nat) (P : Nat → Prop) : Nat := min (C.vl P).length (C.Mf n)

/-- `x` has `m` distinct `n`-successors of type `P`. -/
def HasL (x : D) (n : Nat) (P : Nat → Prop) (m : Nat) : Prop :=
  ∃ w : List D, w.Nodup ∧ w.length = m ∧ ∀ e ∈ w, C.J.role n x e ∧ C.Pe e = P

/-- The number of `n`-successors of type `P`, capped. -/
def mc (x : D) (n : Nat) (P : Nat → Prop) : Nat := Nat.findGreatest (C.HasL x n P) (C.cap n P)

theorem vl_spec {P : Nat → Prop} (h : C.Adm P) : (C.vl P).Nodup ∧
    (∀ v ∈ C.vl P, ∀ a ∈ S.da, (C.ext a v ↔ P a)) ∧
    ((S.dr.map C.Mf).sum ≤ (C.vl P).length ∨ ∃ p ∈ C.cax, DSatT P p.1 ∧ p.2 ≤ (C.vl P).length) := by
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

theorem mc_le_cap (x : D) (n : Nat) (P : Nat → Prop) : C.mc x n P ≤ C.cap n P := Nat.findGreatest_le _

theorem le_mc {x : D} {n : Nat} {P : Nat → Prop} {m : Nat} (hm : m ≤ C.cap n P) (h : C.HasL x n P m) :
    m ≤ C.mc x n P := Nat.le_findGreatest hm h

/-- A list of `mc x n P` distinct `n`-successors of type `P`. -/
def WL (x : D) (n : Nat) (P : Nat → Prop) : List D := Classical.choose (C.mc_spec x n P)

theorem WL_spec (x : D) (n : Nat) (P : Nat → Prop) : (C.WL x n P).Nodup ∧
    (C.WL x n P).length = C.mc x n P ∧ ∀ e ∈ C.WL x n P, C.J.role n x e ∧ C.Pe e = P :=
  Classical.choose_spec (C.mc_spec x n P)

/-- The joint witness list of `x` for the type `P`, over all data roles. -/
def JW (x : D) (P : Nat → Prop) : List D := ((S.dr.map fun n => C.WL x n P).flatten).dedup

theorem JW_nodup (x : D) (P : Nat → Prop) : (C.JW x P).Nodup := List.nodup_dedup _

theorem mem_JW {x e : D} {P : Nat → Prop} : e ∈ C.JW x P ↔ ∃ n ∈ S.dr, e ∈ C.WL x n P := by
  simp [JW]

theorem JW_spec {x e : D} {P : Nat → Prop} (h : e ∈ C.JW x P) : C.J.role C.u x e ∧ C.Pe e = P := by
  obtain ⟨n, hn, he⟩ := C.mem_JW.1 h
  have := (C.WL_spec x n P).2.2 e he
  exact ⟨C.hsubu n hn x e this.1, this.2⟩

/-- **The two-sorted interpretation**: `n` relates `o` to the value of
`vl P` at the position of an `n`-successor in the joint list. -/
def dI : XInterp (C.Ob ⊕ V) where
  atom a y := match y with
    | .inl o => C.J.atom a o.1
    | .inr v => C.ext a v
  role n y z := match y, z with
    | .inl o, .inl o' => n ∉ S.dr ∧ C.J.role n o.1 o'.1
    | .inl o, .inr v => n ∈ S.dr ∧ ∃ P, DNorm S P ∧ v ∈ C.vl P ∧
        ∃ e ∈ C.JW o.1 P, C.J.role n o.1 e ∧ (C.JW o.1 P).idxOf e = (C.vl P).idxOf v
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
      ∃ P, DNorm S P ∧ v ∈ C.vl P ∧
        ∃ e ∈ C.JW o.1 P, C.J.role n o.1 e ∧ (C.JW o.1 P).idxOf e = (C.vl P).idxOf v := by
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
    (hw : ∀ e ∈ w, C.J.role n x e) (hlen : w.length ≤ C.Mf n) {e₀ : D} (he₀ : e₀ ∈ w) :
    (w.filter (fun e => Decidable.decide (C.Pe e = C.Pe e₀))).length ≤ C.cap n (C.Pe e₀) := by
  have hf := List.length_filter_le (fun e => Decidable.decide (C.Pe e = C.Pe e₀)) w
  refine le_min ?_ (by omega)
  have hadm := C.adm_of_dt hJ hax (C.dt_of_data hJ hn (hw e₀ he₀))
  rcases (C.vl_spec hadm).2.2 with h | ⟨p, hp, hs, hk⟩
  · have := List.le_sum_of_mem (List.mem_map.2 ⟨n, hn, rfl⟩ : C.Mf n ∈ S.dr.map C.Mf); omega
  · refine le_trans (C.cax_le hJ hn hp (x := x) (hnd.filter _) fun e he => ?_) hk
    rw [List.mem_filter, decide_eq_true_iff] at he
    exact ⟨hw e he.1, (C.sat_Pe (hcD p hp) e).2 (he.2 ▸ hs)⟩

/-- The joint list fits into the values of its type. -/
theorem JW_len (x : D) (P : Nat → Prop) : (C.JW x P).length ≤ (C.vl P).length := by
  rcases hne : C.JW x P with _ | ⟨e₀, l⟩
  · simp
  rw [← hne]
  have he₀ : e₀ ∈ C.JW x P := by rw [hne]; simp
  obtain ⟨n₀, hn₀, hw₀⟩ := C.mem_JW.1 he₀
  have hsp := (C.WL_spec x n₀ P).2.2 e₀ hw₀
  have hadm : C.Adm P := hsp.2 ▸ C.adm_of_dt hJ hax (C.dt_of_data hJ hn₀ hsp.1)
  rcases (C.vl_spec hadm).2.2 with h | ⟨p, hp, hs, hk⟩
  · refine le_trans ?_ h
    refine le_trans (List.dedup_sublist _).length_le ?_
    rw [List.length_flatten, List.map_map]
    apply List.sum_le_sum
    intro n hn
    simp only [Function.comp, (C.WL_spec x n P).2.1]
    exact le_trans (C.mc_le_cap _ _ _) (min_le_right _ _)
  · refine le_trans (C.cax_le hJ C.hu hp (x := x) (C.JW_nodup x P) fun e he => ?_) hk
    obtain ⟨h1, h2⟩ := C.JW_spec he
    exact ⟨h1, (C.sat_Pe (hcD p hp) e).2 (h2 ▸ hs)⟩

/-- **From the model of the translation to the two-sorted model**: distinct
data successors (not more than `M`) give as many distinct values. -/
theorem toD {o : C.Ob} {n : Nat} (hn : n ∈ S.dr) {w : List D} (hnd : w.Nodup)
    (hw : ∀ e ∈ w, C.J.role n o.1 e) (hlen : w.length ≤ C.Mf n) :
    ∃ u : List (C.Ob ⊕ V), u.Nodup ∧ u.length = w.length ∧
      ∀ y ∈ u, C.dI.rel ⟨n, false⟩ (.inl o) y ∧ ∃ e ∈ w, ∀ a ∈ S.da, (C.dI.atom a y ↔ C.J.atom a e) := by
  rcases w with _ | ⟨e₀, w'⟩
  · exact ⟨[], List.nodup_nil, rfl, by simp⟩
  set w := e₀ :: w' with hwdef
  have he₀ : e₀ ∈ w := by simp [hwdef]
  let F : D → List D := fun e => w.filter (fun e' => Decidable.decide (C.Pe e' = C.Pe e))
  have hFm : ∀ e ∈ w, e ∈ F e := fun e he => by simp [F, he]
  have hFc : ∀ e ∈ w, (F e).length ≤ C.cap n (C.Pe e) := fun e he => C.filt_le_cap hJ hax hcD hn hnd hw hlen he
  have hFmc : ∀ e ∈ w, (F e).length ≤ C.mc o.1 n (C.Pe e) := by
    intro e he
    refine C.le_mc (hFc e he) ⟨F e, hnd.filter _, rfl, fun e' he' => ?_⟩
    rw [List.mem_filter, decide_eq_true_iff] at he'
    exact ⟨hw e' he'.1, he'.2⟩
  have hj : ∀ e ∈ w, (F e).idxOf e < (C.WL o.1 n (C.Pe e)).length := by
    intro e he; rw [(C.WL_spec _ _ _).2.1]
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hFm e he)) (hFmc e he)
  let gw : D → D := fun e => (C.WL o.1 n (C.Pe e)).getD ((F e).idxOf e) e
  have hgwm : ∀ e ∈ w, gw e ∈ C.WL o.1 n (C.Pe e) := fun e he => getD_mem (hj e he) e
  have hgwi : ∀ e ∈ w, (C.WL o.1 n (C.Pe e)).idxOf (gw e) = (F e).idxOf e :=
    fun e he => idxOf_getD (C.WL_spec _ _ _).1 (hj e he) e
  have hgJ : ∀ e ∈ w, gw e ∈ C.JW o.1 (C.Pe e) := fun e he => C.mem_JW.2 ⟨n, hn, hgwm e he⟩
  have hi2 : ∀ e ∈ w, (C.JW o.1 (C.Pe e)).idxOf (gw e) < (C.vl (C.Pe e)).length :=
    fun e he => lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hgJ e he)) (C.JW_len hJ hax hcD _ _)
  have v₀ : V := (C.vl (C.Pe e₀))[0]'(by have := hi2 e₀ he₀; omega)
  let f : D → V := fun e => (C.vl (C.Pe e)).getD ((C.JW o.1 (C.Pe e)).idxOf (gw e)) v₀
  have hfm : ∀ e ∈ w, f e ∈ C.vl (C.Pe e) := fun e he => getD_mem (hi2 e he) v₀
  have hfi : ∀ e ∈ w, (C.vl (C.Pe e)).idxOf (f e) = (C.JW o.1 (C.Pe e)).idxOf (gw e) :=
    fun e he => idxOf_getD (C.vl_nodup _) (hi2 e he) v₀
  have hft : ∀ e ∈ w, ∀ a ∈ S.da, (C.ext a (f e) ↔ C.J.atom a e) := by
    intro e he a ha
    rw [C.vl_type (hfm e he) a ha]
    simp [Pe, ha]
  refine ⟨w.map fun e => .inr (f e), hnd.map_on ?_, by simp, ?_⟩
  · intro e₁ h₁ e₂ h₂ heq
    simp only [Sum.inr.injEq] at heq
    have hP : C.Pe e₁ = C.Pe e₂ := C.norm_eq (C.norm_Pe e₁) (C.norm_Pe e₂) (hfm e₁ h₁) (heq ▸ hfm e₂ h₂)
    have k1 := hfi e₁ h₁
    have k2 := hfi e₂ h₂
    rw [hP, heq, k2] at k1
    have hg1 : gw e₁ ∈ C.JW o.1 (C.Pe e₂) := hP ▸ hgJ e₁ h₁
    have hgg : gw e₁ = gw e₂ := (List.idxOf_inj hg1).1 k1.symm
    have m1 := hgwi e₁ h₁
    have m2 := hgwi e₂ h₂
    rw [hP, hgg, m2] at m1
    have hF : F e₁ = F e₂ := by simp only [F, hP]
    rw [hF] at m1
    have hm1 : e₁ ∈ F e₂ := hF ▸ hFm e₁ h₁
    exact (List.idxOf_inj hm1).1 m1.symm
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    refine ⟨(C.dI_relD hn _ _).2 ⟨o, f e, rfl, rfl, C.Pe e, C.norm_Pe e, hfm e he, gw e, hgJ e he,
      ((C.WL_spec _ _ _).2.2 _ (hgwm e he)).1, (hfi e he).symm⟩, e, he, hft e he⟩

/-- **From the two-sorted model to the model of the translation**: distinct
values give as many distinct data successors. -/
theorem fromD {o : C.Ob} {n : Nat} (hn : n ∈ S.dr) {u : List (C.Ob ⊕ V)} (hnd : u.Nodup)
    (hu : ∀ y ∈ u, C.dI.rel ⟨n, false⟩ (.inl o) y) :
    ∃ w : List D, w.Nodup ∧ w.length = u.length ∧
      ∀ e ∈ w, C.J.role n o.1 e ∧ ∃ y ∈ u, ∀ a ∈ S.da, (C.dI.atom a y ↔ C.J.atom a e) := by
  let Q : V → Prop := fun v => ∃ P, DNorm S P ∧ v ∈ C.vl P ∧
    ∃ e ∈ C.JW o.1 P, C.J.role n o.1 e ∧ (C.JW o.1 P).idxOf e = (C.vl P).idxOf v
  have hin : ∀ y ∈ u, ∃ v, y = .inr v ∧ Q v := by
    intro y hy
    obtain ⟨o1, v, h1, rfl, h⟩ := (C.dI_relD hn _ _).1 (hu y hy)
    cases h1; exact ⟨v, rfl, h⟩
  obtain ⟨vs, rfl⟩ := exists_inr (fun y hy => (hin y hy).imp fun _ h => h.1)
  have hQ : ∀ v ∈ vs, Q v := by
    intro v hv
    obtain ⟨v', h1, h2⟩ := hin _ (List.mem_map.2 ⟨v, hv, rfl⟩)
    cases h1; exact h2
  let PV : V → (Nat → Prop) := fun v => if h : Q v then Classical.choose h else fun _ => False
  have hPV : ∀ v ∈ vs, DNorm S (PV v) ∧ v ∈ C.vl (PV v) ∧ ∃ e ∈ C.JW o.1 (PV v),
      C.J.role n o.1 e ∧ (C.JW o.1 (PV v)).idxOf e = (C.vl (PV v)).idxOf v := by
    intro v hv
    simp only [PV, dif_pos (hQ v hv)]
    exact Classical.choose_spec (hQ v hv)
  let g : V → D := fun v => if h : v ∈ vs then Classical.choose (hPV v h).2.2 else o.1
  have hg : ∀ v (hv : v ∈ vs), g v ∈ C.JW o.1 (PV v) ∧ C.J.role n o.1 (g v) ∧
      (C.JW o.1 (PV v)).idxOf (g v) = (C.vl (PV v)).idxOf v := by
    intro v hv
    have := Classical.choose_spec (hPV v hv).2.2
    simp only [g, dif_pos hv]
    exact ⟨this.1, this.2⟩
  have hgP : ∀ v ∈ vs, C.Pe (g v) = PV v := fun v hv => (C.JW_spec (hg v hv).1).2
  refine ⟨vs.map g, ?_, by simp, ?_⟩
  · rw [List.nodup_map_iff Sum.inr_injective] at hnd
    refine hnd.map_on fun v₁ h₁ v₂ h₂ heq => ?_
    have hPP : PV v₁ = PV v₂ := by rw [← hgP v₁ h₁, ← hgP v₂ h₂, heq]
    have k1 := (hg v₁ h₁).2.2
    have k2 := (hg v₂ h₂).2.2
    rw [hPP, heq, k2] at k1
    have hm1 : v₁ ∈ C.vl (PV v₂) := hPP ▸ (hPV v₁ h₁).2.1
    exact (List.idxOf_inj hm1).1 k1.symm
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    refine ⟨(hg v hv).2.1, .inr v, List.mem_map.2 ⟨v, hv, rfl⟩, fun a ha => ?_⟩
    show C.ext a v ↔ C.J.atom a (g v)
    rw [C.vl_type (hPV v hv).2.1 a ha, ← hgP v hv]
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
            (by simpa using (rel_pos _ _ _ _).1 he)
            (by have := C.hML _ (hq List.mem_cons_self); simpa [dcost, qname] using this)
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
            (by simpa using (rel_pos _ _ _ _).1 he)
            (by have := C.hML _ (hq List.mem_cons_self); simpa [dcost, qname] using this)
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
          simp only [dcost, qname] at hM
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
          simp only [dcost, qname] at hM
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
      obtain ⟨o, v, rfl, rfl, P, hP, hv, e, he, hr, hi⟩ := (C.dI_relD hn₁ _ _).1 h
      have hria : C.J.role n₂ o.1 e :=
        (rel_pos _ _ _ _).1 (hJ.2.1 _ ha o.1 e ((rel_pos _ _ _ _).2 hr))
      exact (C.dI_relD hn₂ _ _).2 ⟨o, v, rfl, rfl, P, hP, hv, e, he, hria, hi⟩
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

end CCtxD

namespace CCtxD

variable {S : DSig} {D V : Type} (C : CCtxD S D V)

/-- **The two-sorted model keeps role disjointness** (data roles: the value
of a position stands for one element of the joint list). -/
theorem dI_disj {dj : List (Role × Role)} (hs : DisjSorted S dj) (hdj : C.J.modelsDisj dj) :
    C.dI.modelsDisj dj := by
  rintro ⟨r1, r2⟩ hp y z ⟨h1, h2⟩
  rcases hs _ hp with ⟨o1, o2⟩ | ⟨d1, d2⟩
  · obtain ⟨o, o', rfl, rfl, j1⟩ := (C.dI_relO o1 _ _).1 h1
    obtain ⟨u, u', h, h', j2⟩ := (C.dI_relO o2 _ _).1 h2
    cases Sum.inl.inj h; cases Sum.inl.inj h'
    exact hdj _ hp _ _ ⟨j1, j2⟩
  · rcases r1 with ⟨n1, b1⟩
    rcases r2 with ⟨n2, b2⟩
    obtain ⟨hb1, hn1⟩ := d1
    obtain ⟨hb2, hn2⟩ := d2
    simp only at hb1 hb2 hn1 hn2; subst hb1; subst hb2
    obtain ⟨o, v, rfl, rfl, P1, hP1, hv1, e1, he1, hr1, hi1⟩ := (C.dI_relD hn1 _ _).1 h1
    obtain ⟨o', v', h, h', P2, hP2, hv2, e2, he2, hr2, hi2⟩ := (C.dI_relD hn2 _ _).1 h2
    cases Sum.inl.inj h; cases Sum.inr.inj h'
    have hPP : P1 = P2 := C.norm_eq hP1 hP2 hv1 hv2
    subst hPP
    have he : e1 = e2 := (List.idxOf_inj he1).1 (hi1.trans hi2.symm)
    subst he
    exact hdj _ hp _ _ ⟨(rel_pos _ _ _ _).2 hr1, (rel_pos _ _ _ _).2 hr2⟩

end CCtxD

theorem sum_ite_le {x k : Nat} : ∀ ns : List Nat, ns.Nodup →
    (ns.map fun m => if x = m then k else 0).sum ≤ k
  | [], _ => by simp
  | m :: ns, hnd => by
      have ih := sum_ite_le (x := x) (k := k) ns (List.nodup_cons.1 hnd).2
      by_cases h : x = m
      · have h0 : (ns.map fun m => if x = m then k else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro t ht
          obtain ⟨m', hm', rfl⟩ := List.mem_map.1 ht
          have : x ≠ m' := fun e => (List.nodup_cons.1 hnd).1 (h ▸ e ▸ hm')
          simp [this]
        simp [h] at h0 ⊢; omega
      · simp [h]; exact ih

/-- The per-role sums of the quantifier costs add up to at most the total. -/
theorem sum_filter_le {α : Type} (g : α → Nat) (c : α → Nat) : ∀ (L : List α) (ns : List Nat),
    ns.Nodup → (ns.map fun m => ((L.filter fun q => Decidable.decide (g q = m)).map c).sum).sum ≤ (L.map c).sum
  | [], ns, _ => by simp
  | a :: L, ns, hnd => by
      have ih := sum_filter_le g c L ns hnd
      have hsplit : (ns.map fun m => (((a :: L).filter fun q => Decidable.decide (g q = m)).map c).sum).sum =
          (ns.map fun m => if g a = m then c a else 0).sum +
            (ns.map fun m => ((L.filter fun q => Decidable.decide (g q = m)).map c).sum).sum := by
        rw [← List.sum_map_add]
        congr 1
        apply List.map_congr_left
        intro m _
        by_cases h : g a = m <;> simp [List.filter_cons, h]
      have h2 := sum_ite_le (x := g a) (k := c a) ns hnd
      rw [hsplit]; simp only [List.map_cons, List.sum_cons]; omega

/-- The per-role cap: the costs of the data quantifiers on the role. -/
def roleCost (O : XTBox) (A : XABox) (m : Nat) : Nat :=
  (((dqL O A).filter fun q => Decidable.decide (qname q = m)).map dcost).sum

theorem dcost_le_roleCost {O : XTBox} {A : XABox} {q : XC} (hq : q ∈ dqL O A) :
    dcost q ≤ roleCost O A (qname q) :=
  List.le_sum_of_mem (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simp⟩, rfl⟩)

theorem roleCost_sum {O : XTBox} {A : XABox} {ns : List Nat} (hnd : ns.Nodup) :
    (ns.map (roleCost O A)).sum ≤ qBound O A :=
  sum_filter_le qname dcost _ ns hnd

theorem le_foldr_max : ∀ (l : List Nat) {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, x, h => by
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · simp only [List.foldr_cons]; exact le_trans (le_foldr_max l h) (le_max_right _ _)

theorem foldr_max_le_sum : ∀ l : List Nat, l.foldr max 0 ≤ l.sum
  | [] => le_rfl
  | a :: l => by
      simp only [List.foldr_cons, List.sum_cons]
      have := foldr_max_le_sum l
      omega

/-- The per-role cap used by the construction: the largest cost of a data
quantifier on the role. -/
def roleMax (O : XTBox) (A : XABox) (m : Nat) : Nat :=
  (((dqL O A).filter fun q => Decidable.decide (qname q = m)).map dcost).foldr max 0

theorem dcost_le_roleMax {O : XTBox} {A : XABox} {q : XC} (hq : q ∈ dqL O A) :
    dcost q ≤ roleMax O A (qname q) :=
  le_foldr_max _ (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simp⟩, rfl⟩)

/-- **The value requirement for uncapped types**: the sum over the data
roles of the largest cost of a quantifier on the role. -/
def dMax (S : DSig) (O : XTBox) (A : XABox) : Nat := (S.dr.map (roleMax O A)).sum

/-- It is at most the sum of the costs of all quantifiers (`qBound`). -/
theorem dMax_le_qBound {S : DSig} {O : XTBox} {A : XABox} (hdr : S.dr.Nodup) :
    dMax S O A ≤ qBound O A := by
  refine le_trans ?_ (roleCost_sum (O := O) (A := A) hdr)
  exact List.sum_le_sum fun m _ => foldr_max_le_sum _

theorem DMapOK.mono {S : DSig} {V : Type} {ext : Nat → V → Prop} {axD : List XGCI}
    {cax : List (XC × Nat)} {M M' : Nat} (h : DMapOK S ext axD cax M') (hM : M ≤ M') :
    DMapOK S ext axD cax M := by
  refine ⟨h.valid, h.count, fun P hP => ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := h.real P hP
  exact ⟨l, h1, h2, h3.imp (fun h => le_trans hM h) id⟩

section Search

variable {S : DSig} {axD : List XGCI} {cax : List (XC × Nat)} {O : XTBox} {A : XABox}
  {inds : List Nat} {dj : List (Role × Role)}

/-- A data role above every data role. -/
def SupD (S : DSig) (O : XTBox) (u : Nat) : Prop :=
  u ∈ S.dr ∧ ∀ n ∈ S.dr, n = u ∨ (⟨⟨n, false⟩, ⟨u, false⟩⟩ : RIA) ∈ O.rias

/-- The translation with count axioms and disjointness has a model exactly
when the input has a two-sorted model with disjointness, given a data
super-role and, for every type, `qBound` values or a count limit. -/
theorem dElimC_iff_disj {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hs : DisjSorted S dj) {u : Nat}
    (hu : SupD S O u) (hD : DMapOK S ext axD cax (dMax S O A)) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    (¬ ∃ (D : Type) (J : XInterp D), J.modelsTBox (dElimC S axD cax O) ∧
        J.modelsABox (dElimA S A) ∧ J.modelsDisj dj) ↔
      ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I ∧ I.modelsDisj dj := by
  constructor
  · rintro h ⟨Ob, I, hM, hd⟩
    obtain ⟨h1, h2, -⟩ := dElimC_sound hF hcD hM hD.valid hD.count
    exact h ⟨_, _, h1, h2, fun p hp x y hxy => hd p hp x y hxy⟩
  · rintro h ⟨D, J, hJ, hJA, hdj⟩
    have ho₀ : ¬ J.atom S.dat (J.ind i₀) :=
      hJA.1 (i₀, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i₀, hi₀, rfl⟩))
    have hsub : ∀ n ∈ S.dr, ∀ x e, J.role n x e → J.role u x e := by
      intro n hn x e he
      rcases hu.2 n hn with rfl | hr
      · exact he
      · exact (rel_pos _ _ _ _).1 (hJ.2.1 _ hr x e ((rel_pos _ _ _ _).2 he))
    let C : CCtxD S D V := ⟨J, ext, axD, cax, dqL O A, roleMax O A,
      fun _ hq => dcost_le_roleMax hq, hD.real, J.ind i₀, ho₀, u, hu.1, hsub⟩
    exact h ⟨_, _, C.model hF hcD rfl hJ hJA, C.dI_disj hs hdj⟩

/-- **Exact consistency of the datatype fragment with value counts and
disjoint data (and object) properties under the restricted search.**  The
hypothesis on values is `DCount`'s with `dMax` (for every data role the
largest cost of a quantifier on it, summed over the data roles; at most
`qBound`, `dMax_le_qBound`, `DMapOK.mono`) in place of `qMax`; finite types need only their
count limit, which the count axioms on the data super-role `u` enforce over
all data roles together. -/
theorem ddataC_disj_exact {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hs : DisjSorted S dj)
    (hsimpD : ∀ p ∈ dj, Simple (xtop (dElimC S axD cax O)) p.1 ∧
      Simple (xtop (dElimC S axD cax O)) p.2)
    {u : Nat} (hu : SupD S O u) (hD : DMapOK S ext axD cax (dMax S O A))
    {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    Acc (fun T' T => RNextD (xtop (dElimC S axD cax O))
      (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) dj T T') (NS.init (dElimA S A) inds) ∧
    (RClosesD (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) dj
        (NS.init (dElimA S A) inds) ↔
      ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I ∧ I.modelsDisj dj) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  obtain ⟨hacc, -, hiff⟩ := owl_rdisj_exact RChainNV.nmS_inj RChainNV.nmS_inj
    RChainNV.nmS_inj (dFragC_shoiq hF hcD hsimp hSO) (dFragC_types hSA) ht hr hd (hai i₀ hi₀)
    hsimpD
  refine ⟨hacc, hiff.trans ?_⟩
  rw [← rd_inconsistent_iff_owl RChainNV.nmS_inj RChainNV.nmS_inj RChainNV.nmS_inj]
  exact dElimC_iff_disj hF hcD hs hu hD hi₀

end Search

end

end ContextCalculus.KoncludeHT
