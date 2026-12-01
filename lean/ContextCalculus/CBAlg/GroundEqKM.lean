import ContextCalculus.CBAlg.GroundEq

/-!
# H5: KM's ground state and its encoding (the link of step 2)

`GroundEq` works on clauses of `EqPred` (`GP`-encoded atoms).  KM's ground
context holds clauses over ground atoms `GA` and equations between ground
terms (`KA`), with one atom `R(a, o)` where the encoding has two
(`out R a (o)`, `inn R o (a)`).  This file states KM's Eq, Factor and Eq into
an atom on `KA` (`KClosed`, for the order `lrK` read through the canonical
encoding) and shows that the set of **all encodings** of KM's clauses is
closed under `EqPred`'s rules (**`encClosed`**), so `ground_eq_model` applies
to KM's state (**`km_ground_eq_model`**).

Shape of KM's state used: every atom is of the ground context (`GAOK`),
equations are oriented, no head equation has an individual as its larger
side (no individual merges), no ground atom in a body, no empty clause.
-/

namespace ContextCalculus.CBAlg.GroundEqKM

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred GroundEq

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- KM's ground atoms: ground atoms and equations. -/
inductive KA (F Con Rol Ind : Type) where
  | a : GA F Con Rol Ind → KA F Con Rol Ind
  | e : GT F Ind → GT F Ind → KA F Con Rol Ind
deriving DecidableEq

abbrev KC (F Con Rol Ind : Type) := PClause (KA F Con Rol Ind)
abbrev M (F Con Rol Ind : Type) := MA (GT F Ind) (GP Con Rol Ind)

/-- The encodings of a KM atom. -/
def encK : KA F Con Rol Ind → Finset (M F Con Rol Ind)
  | .a x => encS x
  | .e s t => {.e s t}

/-- The canonical encoding. -/
def canon : KA F Con Rol Ind → M F Con Rol Ind
  | .a x => encA x
  | .e s t => .e s t

/-- `mc` is an encoding of `kc` (each literal by one of its encodings). -/
def IsEnc (kc : KC F Con Rol Ind) (mc : GEC F Con Rol Ind) : Prop :=
  ∃ chn chp : KA F Con Rol Ind → M F Con Rol Ind, (∀ x ∈ kc.neg, chn x ∈ encK x) ∧
    (∀ x ∈ kc.pos, chp x ∈ encK x) ∧ mc.neg = kc.neg.image chn ∧ mc.pos = kc.pos.image chp

/-- `S` is the set of all encodings of the clauses of `KS`. -/
structure EncOf (KS : Finset (KC F Con Rol Ind)) (S : Finset (GEC F Con Rol Ind)) : Prop where
  sound : ∀ mc ∈ S, ∃ kc ∈ KS, IsEnc kc mc
  all : ∀ kc ∈ KS, ∀ mc, IsEnc kc mc → mc ∈ S

/-! ## KM's rules on `KA` -/

variable (tr : GT F Ind → ℕ) (lr : Bool × M F Con Rol Ind → ℕ)

def oriK (s t : GT F Ind) : KA F Con Rol Ind := .e (EqFlat.ori tr s t).1 (EqFlat.ori tr s t).2

/-- Rewrite the term `s` into `t` in a ground atom. -/
def rwG (s t : GT F Ind) : GA F Con Rol Ind → GA F Con Rol Ind
  | .c B u => .c B (if u = s then t else u)
  | .r R u v => .r R (if u = s then t else u) (if v = s then t else v)

def supPK (c₀ c : KC F Con Rol Ind) (s t u : GT F Ind) : KC F Con Rol Ind :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (.e s t) ∪ insert (oriK tr t u) (c.pos.erase (.e s u))⟩

def supNK (c₀ c : KC F Con Rol Ind) (s t u : GT F Ind) : KC F Con Rol Ind :=
  ⟨c₀.neg ∪ (if u = t then c.neg.erase (.e s u) else insert (oriK tr t u) (c.neg.erase (.e s u))),
    c₀.pos.erase (.e s t) ∪ c.pos⟩

def factK (c : KC F Con Rol Ind) (s t t' : GT F Ind) : KC F Con Rol Ind :=
  ⟨insert (oriK tr t t') c.neg, c.pos.erase (.e s t)⟩

/-- Eq of `s ≈ t` into the atom `x` (over `s`). -/
def supRK (c₀ c : KC F Con Rol Ind) (s t : GT F Ind) (x : GA F Con Rol Ind) : KC F Con Rol Ind :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (.e s t) ∪ insert (.a (rwG s t x)) (c.pos.erase (.a x))⟩

def mlitsK (c : KC F Con Rol Ind) : Finset (Bool × KA F Con Rol Ind) :=
  c.pos.image (fun a => (true, a)) ∪ c.neg.image (fun a => (false, a))

/-- KM's order, read through the canonical encoding. -/
def IsMaxK (c : KC F Con Rol Ind) (l : Bool × KA F Con Rol Ind) : Prop :=
  l ∈ mlitsK c ∧ ∀ l' ∈ mlitsK c, lr (l'.1, canon l'.2) ≤ lr (l.1, canon l.2)

def SubsumedK (c : KC F Con Rol Ind) (S : Finset (KC F Con Rol Ind)) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

/-- The term of a ground atom that Eq may rewrite (a Skolem term). -/
def OnS (s : GT F Ind) : GA F Con Rol Ind → Prop
  | .c _ u => u = s
  | .r _ u v => u = s ∨ v = s

/-- **KM's ground state is closed under its Eq rules** modulo subsumption. -/
structure KClosed (KS : Finset (KC F Con Rol Ind)) : Prop where
  supP : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t u, IsMaxK lr c₀ (true, .e s t) → IsMaxK lr c (true, .e s u) →
    u ≠ t → SubsumedK (supPK tr c₀ c s t u) KS
  supN : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t u, IsMaxK lr c₀ (true, .e s t) → IsMaxK lr c (false, .e s u) →
    SubsumedK (supNK tr c₀ c s t u) KS
  fact : ∀ c ∈ KS, ∀ s t t', IsMaxK lr c (true, .e s t) → KA.e s t' ∈ c.pos → t' ≠ t →
    SubsumedK (factK tr c s t t') KS
  supR : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t x, IsMaxK lr c₀ (true, .e s t) → IsMaxK lr c (true, .a x) →
    OnS s x → SubsumedK (supRK c₀ c s t x) KS

/-- The shape of KM's ground state. -/
structure KShape (KS : Finset (KC F Con Rol Ind)) : Prop where
  ok : ∀ c ∈ KS, ∀ x, (KA.a x ∈ c.neg ∪ c.pos) → GAOK x
  nopred : ∀ c ∈ KS, ∀ x, KA.a x ∉ c.neg
  orient : ∀ c ∈ KS, ∀ s t, KA.e s t ∈ c.neg ∪ c.pos → tr t < tr s
  noind : ∀ c ∈ KS, ∀ o t, KA.e (.i o) t ∉ c.pos
  nobot : PClause.bot ∉ KS

variable {tr lr}

/-! ## The encodings -/

theorem encK_e {x : KA F Con Rol Ind} {a b : GT F Ind} (h : MA.e a b ∈ encK x) : x = .e a b := by
  rcases x with x | ⟨s, t⟩
  · rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
    · simp [encK, encS] at h
    · rcases u with o | ⟨k, o⟩ <;> rcases v with o' | ⟨k', o'⟩ <;> simp [encK, encS] at h
  · simp only [encK, Finset.mem_singleton, MA.e.injEq] at h
    rw [h.1, h.2]

/-- The atom an encoding stands for (junk aside). -/
def dec : M F Con Rol Ind → Option (GA F Con Rol Ind)
  | .p (.c B) u => some (.c B u)
  | .p (.out R o) u => some (.r R (.i o) u)
  | .p (.inn R o) u => some (.r R u (.i o))
  | _ => none

theorem dec_encS {x : GA F Con Rol Ind} (hx : GAOK x) {m : M F Con Rol Ind} (h : m ∈ encS x) :
    dec m = some x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [encS, Finset.mem_singleton] at h; subst h; rfl
  · rcases u with o | ⟨k, o⟩ <;> rcases v with o' | ⟨k', o'⟩
    · simp only [encS, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> rfl
    · simp only [encS, Finset.mem_singleton] at h; subst h; rfl
    · simp only [encS, Finset.mem_singleton] at h; subst h; rfl
    · exact hx.elim

theorem encK_inj {x y : KA F Con Rol Ind} (hx : ∀ g, x = .a g → GAOK g) (hy : ∀ g, y = .a g → GAOK g)
    {m : M F Con Rol Ind} (h1 : m ∈ encK x) (h2 : m ∈ encK y) : x = y := by
  rcases x with x | ⟨s, t⟩
  · rcases y with y | ⟨s', t'⟩
    · have := (dec_encS (hx x rfl) h1).symm.trans (dec_encS (hy y rfl) h2)
      rw [Option.some.injEq] at this; rw [this]
    · simp only [encK, Finset.mem_singleton] at h2
      subst h2
      exact absurd (encK_e (x := .a x) h1) (by simp)
  · simp only [encK, Finset.mem_singleton] at h1
    subst h1; exact (encK_e h2).symm

/-- An encoding over a Skolem term is the canonical one. -/
theorem encS_skolem {x : GA F Con Rol Ind} {q : GP Con Rol Ind} {k : F} {o : Ind}
    (h : MA.p q (.f k o) ∈ encS x) : encA x = .p q (.f k o) := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [encS, Finset.mem_singleton] at h; rw [h]; rfl
  · rcases u with o₁ | ⟨k₁, o₁⟩ <;> rcases v with o' | ⟨k', o'⟩
    · simp [encS] at h
    · simp only [encS, Finset.mem_singleton] at h; rw [h]; rfl
    · simp only [encS, Finset.mem_singleton] at h; rw [h]; rfl
    · simp only [encS, Finset.mem_singleton] at h; rw [h]; rfl

/-- The level of the canonical encoding of an atom with a non-canonical
encoding lies at an individual. -/
theorem encS_other {x : GA F Con Rol Ind} {m : M F Con Rol Ind} (h : m ∈ encS x)
    (hne : m ≠ encA x) : ∃ q o', encA x = .p q (.i o') ∧ ∃ q' o'', m = .p q' (.i o'') := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [encS, Finset.mem_singleton] at h; exact absurd h hne
  · rcases u with o₁ | ⟨k₁, o₁⟩ <;> rcases v with o' | ⟨k', o'⟩
    · simp only [encS, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨_, _, rfl, _, _, rfl⟩
    all_goals (simp only [encS, Finset.mem_singleton] at h; exact absurd h hne)

/-- Eq into an encoding over `s` lands in an encoding of the rewritten atom. -/
theorem enc_rw {x : GA F Con Rol Ind} (hx : GAOK x) {q : GP Con Rol Ind} {k : F} {o : Ind}
    (h : MA.p q (.f k o) ∈ encS x) (t : GT F Ind) : MA.p q t ∈ encS (rwG (.f k o) t x) ∧
      OnS (.f k o) x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [encS, Finset.mem_singleton, MA.p.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rwG, encS, OnS]
  · rcases u with o₁ | ⟨k₁, o₁⟩ <;> rcases v with o' | ⟨k', o'⟩
    · simp [encS] at h
    · simp only [encS, Finset.mem_singleton, MA.p.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases h2
      refine ⟨?_, Or.inr rfl⟩
      simp only [rwG, if_true, show (GT.i o₁ : GT F Ind) ≠ .f k o from fun h => (by cases h), if_false]
      rcases t with o'' | ⟨k'', o''⟩ <;> simp [encS]
    · simp only [encS, Finset.mem_singleton, MA.p.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases h2
      refine ⟨?_, Or.inl rfl⟩
      simp only [rwG, if_true, show (GT.i o' : GT F Ind) ≠ .f k o from fun h => (by cases h), if_false]
      rcases t with o'' | ⟨k'', o''⟩ <;> simp [encS]
    · exact hx.elim

/-! ## Orders -/

variable (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr)

include hord hlow in
/-- A literal of an encoding of `kc`, ranked by its encoding, versus by the
canonical one: equal, or both below every literal at a Skolem level. -/
theorem lr_canon_le {x : KA F Con Rol Ind} {m : M F Con Rol Ind} (hm : m ∈ encK x)
    (b b' : Bool) {L : M F Con Rol Ind} (hL : ∃ k o, lev tr L = tr (.f k o))
    (hle : lr (b', m) ≤ lr (b, L)) : lr (b', canon x) ≤ lr (b, L) := by
  rcases x with x | ⟨s, t⟩
  · by_cases hc : m = encA x
    · show lr (b', encA x) ≤ _
      rw [← hc]; exact hle
    · obtain ⟨q, o', hq, -⟩ := encS_other hm hc
      show lr (b', encA x) ≤ _
      rw [hq]
      obtain ⟨k, o, hk⟩ := hL
      have hlt : tr (.i o') < lev tr L := by rw [hk]; exact hlow _ _ _
      cases L with
      | e a c => exact le_of_lt (hord.pe _ _ _ _ _ _ hlt)
      | p q' u => exact le_of_lt (hord.pp _ _ _ _ _ _ hlt)
  · simp only [encK, Finset.mem_singleton] at hm; subst hm; exact hle

/-! ## The encoded set is closed -/

section Closed

variable {KS : Finset (KC F Con Rol Ind)} {S : Finset (GEC F Con Rol Ind)}

theorem mem_image_ch {X : Finset (KA F Con Rol Ind)} {ch : KA F Con Rol Ind → M F Con Rol Ind}
    {m : M F Con Rol Ind} (h : m ∈ X.image ch) : ∃ x ∈ X, ch x = m := Finset.mem_image.1 h

/-- An encoding of `d` that lies inside `R`, from atom-wise covers. -/
theorem sub_of_cover (henc : EncOf KS S) {d : KC F Con Rol Ind} (hd : d ∈ KS) {R : GEC F Con Rol Ind}
    (hn : ∀ x ∈ d.neg, ∃ m ∈ encK x, m ∈ R.neg) (hp : ∀ x ∈ d.pos, ∃ m ∈ encK x, m ∈ R.pos) :
    EqPred.Subsumed R S := by
  classical
  choose chn hchn hchnR using hn
  choose chp hchp hchpR using hp
  let cn : KA F Con Rol Ind → M F Con Rol Ind := fun x => if h : x ∈ d.neg then chn x h else canon x
  let cp : KA F Con Rol Ind → M F Con Rol Ind := fun x => if h : x ∈ d.pos then chp x h else canon x
  refine ⟨⟨d.neg.image cn, d.pos.image cp⟩, henc.all d hd _ ⟨cn, cp, fun x hx => ?_,
    fun x hx => ?_, rfl, rfl⟩, fun m hm => ?_, fun m hm => ?_⟩
  · simp only [cn, dif_pos hx]; exact hchn x hx
  · simp only [cp, dif_pos hx]; exact hchp x hx
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm; simp only [cn, dif_pos hx]; exact hchnR x hx
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm; simp only [cp, dif_pos hx]; exact hchpR x hx

/-- The KM atom behind an equation of an encoding. -/
theorem e_of_enc {kc : KC F Con Rol Ind} {mc : GEC F Con Rol Ind} {chn chp : KA F Con Rol Ind → M F Con Rol Ind}
    (hn : ∀ x ∈ kc.neg, chn x ∈ encK x) (hp : ∀ x ∈ kc.pos, chp x ∈ encK x)
    (hmn : mc.neg = kc.neg.image chn) (hmp : mc.pos = kc.pos.image chp) {a b : GT F Ind} :
    (MA.e a b ∈ mc.pos → KA.e a b ∈ kc.pos) ∧ (MA.e a b ∈ mc.neg → KA.e a b ∈ kc.neg) := by
  constructor
  · intro h; rw [hmp] at h
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
    have := encK_e (hxe ▸ hp x hx); subst this; exact hx
  · intro h; rw [hmn] at h
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
    have := encK_e (hxe ▸ hn x hx); subst this; exact hx

include hord hlow in
/-- An `EqPred` maximum at a Skolem level is a KM maximum. -/
theorem isMaxK_of {kc : KC F Con Rol Ind} {mc : GEC F Con Rol Ind}
    {chn chp : KA F Con Rol Ind → M F Con Rol Ind}
    (hn : ∀ x ∈ kc.neg, chn x ∈ encK x) (hp : ∀ x ∈ kc.pos, chp x ∈ encK x)
    (hmn : mc.neg = kc.neg.image chn) (hmp : mc.pos = kc.pos.image chp)
    {b : Bool} {y : KA F Con Rol Ind} (hy : (b, y) ∈ mlitsK kc)
    (_hcy : (b, canon y) ∈ mlits mc) (hlev : ∃ k o, lev tr (canon y) = tr (.f k o))
    (hM : EqPred.IsMax lr mc (b, canon y)) : IsMaxK lr kc (b, y) := by
  refine ⟨hy, fun l' hl' => ?_⟩
  rcases l' with ⟨b', x⟩
  simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hl'
  rcases hl' with ⟨x', hx', rfl, rfl⟩ | ⟨x', hx', rfl, rfl⟩
  · have hmem : (true, chp x') ∈ mlits mc := by
      rw [mem_mlits]; left; exact ⟨rfl, by rw [hmp]; exact Finset.mem_image_of_mem _ hx'⟩
    exact lr_canon_le hord hlow (hp x' hx') b true hlev (hM.2 _ hmem)
  · have hmem : (false, chn x') ∈ mlits mc := by
      rw [mem_mlits]; right; exact ⟨rfl, by rw [hmn]; exact Finset.mem_image_of_mem _ hx'⟩
    exact lr_canon_le hord hlow (hn x' hx') b false hlev (hM.2 _ hmem)

theorem skolem_of_pos (hsh : KShape tr KS) {kc : KC F Con Rol Ind} (hk : kc ∈ KS) {s t : GT F Ind}
    (h : KA.e s t ∈ kc.pos) : ∃ k o, s = .f k o := by
  rcases s with o | ⟨k, o⟩
  · exact absurd h (hsh.noind kc hk o t)
  · exact ⟨k, o, rfl⟩

include hord hlow in
/-- **The set of all encodings of KM's ground state is closed under
`EqPred`'s Eq and Factor when KM's state is closed under its rules.** -/
theorem encClosed (hK : KClosed tr lr KS) (hsh : KShape tr KS) (henc : EncOf KS S) :
    EqPred.Closed tr lr S := by
  classical
  -- decompose an encoded clause
  have dec : ∀ mc ∈ S, ∃ kc ∈ KS, ∃ chn chp : KA F Con Rol Ind → M F Con Rol Ind,
      (∀ x ∈ kc.neg, chn x ∈ encK x) ∧ (∀ x ∈ kc.pos, chp x ∈ encK x) ∧
      mc.neg = kc.neg.image chn ∧ mc.pos = kc.pos.image chp := fun mc hmc => by
    obtain ⟨kc, hk, chn, chp, h1, h2, h3, h4⟩ := henc.sound mc hmc
    exact ⟨kc, hk, chn, chp, h1, h2, h3, h4⟩
  -- a maximal positive equation `s ≈ t` of an encoded clause
  have maxE : ∀ mc ∈ S, ∀ s t, EqPred.IsMax lr mc (true, .e s t) →
      ∃ kc ∈ KS, ∃ chn chp : KA F Con Rol Ind → M F Con Rol Ind,
        (∀ x ∈ kc.neg, chn x ∈ encK x) ∧ (∀ x ∈ kc.pos, chp x ∈ encK x) ∧
        mc.neg = kc.neg.image chn ∧ mc.pos = kc.pos.image chp ∧ KA.e s t ∈ kc.pos ∧
        (∃ k o, s = .f k o) ∧ IsMaxK lr kc (true, .e s t) := by
    intro mc hmc s t hM
    obtain ⟨kc, hk, chn, chp, h1, h2, h3, h4⟩ := dec mc hmc
    have hin : MA.e s t ∈ mc.pos := ((mem_mlits.1 hM.1).resolve_right (by simp)).2
    have hke := (e_of_enc h1 h2 h3 h4).1 hin
    obtain ⟨k, o, hs⟩ := skolem_of_pos hsh hk hke
    refine ⟨kc, hk, chn, chp, h1, h2, h3, h4, hke, ⟨k, o, hs⟩, ?_⟩
    exact isMaxK_of hord hlow h1 h2 h3 h4 (by simp [mlitsK, hke]) hM.1 ⟨k, o, by rw [hs]; rfl⟩ hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Eq into an equation
    intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨k₀, hk₀, n₀, p₀, hn₀, hp₀, en₀, ep₀, he₀, ⟨k, o, hs⟩, hK₀⟩ := maxE c₀ h₀ s t hM₀
    obtain ⟨kc, hk, n, p, hn, hp, en, ep, he, -, hKc⟩ := maxE c h s u hM
    obtain ⟨d, hd, hdn, hdp⟩ := hK.supP k₀ hk₀ kc hk s t u hK₀ hKc hne
    refine sub_of_cover henc hd (fun x hx => ?_) (fun x hx => ?_)
    · rcases Finset.mem_union.1 (hdn hx) with hx | hx
      · exact ⟨n₀ x, hn₀ x hx, Finset.mem_union_left _ (by rw [en₀]; exact Finset.mem_image_of_mem _ hx)⟩
      · exact ⟨n x, hn x hx, Finset.mem_union_right _ (by rw [en]; exact Finset.mem_image_of_mem _ hx)⟩
    · rcases Finset.mem_union.1 (hdp hx) with hx | hx
      · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
        refine ⟨p₀ x, hp₀ x hx2, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hx1 ?_,
          by rw [ep₀]; exact Finset.mem_image_of_mem _ hx2⟩)⟩
        exact encK_e (h ▸ hp₀ x hx2)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨.e (EqFlat.ori tr t u).1 (EqFlat.ori tr t u).2, by simp [encK, oriK], Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
        · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
          refine ⟨p x, hp x hx2, Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨fun h => hx1 ?_, by rw [ep]; exact Finset.mem_image_of_mem _ hx2⟩))⟩
          exact encK_e (h ▸ hp x hx2)
  · -- Eq into an inequation
    intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨k₀, hk₀, n₀, p₀, hn₀, hp₀, en₀, ep₀, he₀, ⟨k, o, hs⟩, hK₀⟩ := maxE c₀ h₀ s t hM₀
    obtain ⟨kc, hk, n, p, hn, hp, en, ep⟩ := dec c h
    have hin : MA.e s u ∈ c.neg := ((mem_mlits.1 hM.1).resolve_left (by simp)).2
    have hke := (e_of_enc hn hp en ep).2 hin
    have hKc : IsMaxK lr kc (false, .e s u) :=
      isMaxK_of hord hlow hn hp en ep (by simp [mlitsK, hke]) hM.1 ⟨k, o, by rw [hs]; rfl⟩ hM
    obtain ⟨d, hd, hdn, hdp⟩ := hK.supN k₀ hk₀ kc hk s t u hK₀ hKc
    refine sub_of_cover henc hd (fun x hx => ?_) (fun x hx => ?_)
    · rcases Finset.mem_union.1 (hdn hx) with hx | hx
      · exact ⟨n₀ x, hn₀ x hx, Finset.mem_union_left _ (by rw [en₀]; exact Finset.mem_image_of_mem _ hx)⟩
      · by_cases hut : u = t
        · rw [if_pos hut] at hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
          refine ⟨n x, hn x hx2, Finset.mem_union_right _ ?_⟩
          rw [if_pos hut]
          exact Finset.mem_erase.2 ⟨fun h => hx1 (encK_e (h ▸ hn x hx2)),
            by rw [en]; exact Finset.mem_image_of_mem _ hx2⟩
        · rw [if_neg hut] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · refine ⟨.e (EqFlat.ori tr t u).1 (EqFlat.ori tr t u).2, by simp [encK, oriK], Finset.mem_union_right _ ?_⟩
            rw [if_neg hut]; exact Finset.mem_insert_self _ _
          · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
            refine ⟨n x, hn x hx2, Finset.mem_union_right _ ?_⟩
            rw [if_neg hut]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hx1 (encK_e (h ▸ hn x hx2)),
              by rw [en]; exact Finset.mem_image_of_mem _ hx2⟩)
    · rcases Finset.mem_union.1 (hdp hx) with hx | hx
      · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
        exact ⟨p₀ x, hp₀ x hx2, Finset.mem_union_left _ (Finset.mem_erase.2
          ⟨fun h => hx1 (encK_e (h ▸ hp₀ x hx2)), by rw [ep₀]; exact Finset.mem_image_of_mem _ hx2⟩)⟩
      · exact ⟨p x, hp x hx, Finset.mem_union_right _ (by rw [ep]; exact Finset.mem_image_of_mem _ hx)⟩
  · -- Factor
    intro c h s t t' hM ht' hne
    obtain ⟨kc, hk, n, p, hn, hp, en, ep, he, -, hKc⟩ := maxE c h s t hM
    have hke' := (e_of_enc hn hp en ep).1 ht'
    obtain ⟨d, hd, hdn, hdp⟩ := hK.fact kc hk s t t' hKc hke' hne
    refine sub_of_cover henc hd (fun x hx => ?_) (fun x hx => ?_)
    · rcases Finset.mem_insert.1 (hdn hx) with rfl | hx
      · exact ⟨.e (EqFlat.ori tr t t').1 (EqFlat.ori tr t t').2, by simp [encK, oriK], Finset.mem_insert_self _ _⟩
      · exact ⟨n x, hn x hx, Finset.mem_insert_of_mem (by rw [en]; exact Finset.mem_image_of_mem _ hx)⟩
    · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 (hdp hx)
      exact ⟨p x, hp x hx2, Finset.mem_erase.2 ⟨fun h => hx1 (encK_e (h ▸ hp x hx2)),
        by rw [ep]; exact Finset.mem_image_of_mem _ hx2⟩⟩
  · -- Eq into a predicate atom
    intro c₀ h₀ c h s t q hM₀ hM
    left
    obtain ⟨k₀, hk₀, n₀, p₀, hn₀, hp₀, en₀, ep₀, he₀, ⟨k, o, hs⟩, hK₀⟩ := maxE c₀ h₀ s t hM₀
    subst hs
    obtain ⟨kc, hk, n, p, hn, hp, en, ep⟩ := dec c h
    have hin : MA.p q (.f k o) ∈ c.pos := ((mem_mlits.1 hM.1).resolve_right (by simp)).2
    rw [ep] at hin
    obtain ⟨y, hy, hpy⟩ := Finset.mem_image.1 hin
    have hpyy := hp y hy
    rw [hpy] at hpyy
    rcases y with x | ⟨a, b⟩
    swap
    · simp [encK] at hpyy
    have hxok : GAOK x := hsh.ok kc hk x (Finset.mem_union_right _ hy)
    have hcan : canon (.a x) = MA.p q (.f k o) := encS_skolem hpyy
    have hKc : IsMaxK lr kc (true, .a x) :=
      isMaxK_of hord hlow hn hp en ep (by simp [mlitsK, hy]) (by rw [hcan]; exact hM.1)
        ⟨k, o, by rw [hcan]; rfl⟩ (by rw [hcan]; exact hM)
    obtain ⟨hrw, hon⟩ := enc_rw hxok hpyy t
    obtain ⟨d, hd, hdn, hdp⟩ := hK.supR k₀ hk₀ kc hk _ t x hK₀ hKc hon
    refine sub_of_cover henc hd (fun z hz => ?_) (fun z hz => ?_)
    · rcases Finset.mem_union.1 (hdn hz) with hz | hz
      · exact ⟨n₀ z, hn₀ z hz, Finset.mem_union_left _ (by rw [en₀]; exact Finset.mem_image_of_mem _ hz)⟩
      · exact ⟨n z, hn z hz, Finset.mem_union_right _ (by rw [en]; exact Finset.mem_image_of_mem _ hz)⟩
    · rcases Finset.mem_union.1 (hdp hz) with hz | hz
      · obtain ⟨hz1, hz2⟩ := Finset.mem_erase.1 hz
        exact ⟨p₀ z, hp₀ z hz2, Finset.mem_union_left _ (Finset.mem_erase.2
          ⟨fun h => hz1 (encK_e (h ▸ hp₀ z hz2)), by rw [ep₀]; exact Finset.mem_image_of_mem _ hz2⟩)⟩
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨_, hrw, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
        · obtain ⟨hz1, hz2⟩ := Finset.mem_erase.1 hz
          refine ⟨p z, hp z hz2, Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨fun h => hz1 ?_, by rw [ep]; exact Finset.mem_image_of_mem _ hz2⟩))⟩
          have hzok : ∀ g, z = .a g → GAOK g := fun g hg =>
            hsh.ok kc hk g (Finset.mem_union_right _ (hg ▸ hz2))
          exact encK_inj hzok (fun g hg => by cases hg; exact hxok) (hp z hz2) (h ▸ hpyy)

end Closed

/-! ## The model of KM's ground state -/

include hord hlow in
/-- **`ground_eq_model` for KM's ground state**: the set of all encodings of
a closed KM ground state of the right shape has the merged model, with every
individual fixed. -/
theorem km_ground_eq_model [Fintype F] [Fintype Ind] {KS : Finset (KC F Con Rol Ind)}
    {S : Finset (GEC F Con Rol Ind)} (hK : KClosed tr lr KS) (hsh : KShape tr KS)
    (henc : EncOf KS S) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧ (∀ o, nf (.i o) = .i o) ∧
      (∀ c ∈ S, c.sat (EqPred.val nf J)) ∧ (∀ q u, nf u = u → J q u → EqPred.Supp lr S nf J q u) := by
  classical
  have dec : ∀ mc ∈ S, ∃ kc ∈ KS, ∃ chn chp : KA F Con Rol Ind → M F Con Rol Ind,
      (∀ x ∈ kc.neg, chn x ∈ encK x) ∧ (∀ x ∈ kc.pos, chp x ∈ encK x) ∧
      mc.neg = kc.neg.image chn ∧ mc.pos = kc.pos.image chp := fun mc hmc => by
    obtain ⟨kc, hk, chn, chp, h1, h2, h3, h4⟩ := henc.sound mc hmc
    exact ⟨kc, hk, chn, chp, h1, h2, h3, h4⟩
  refine ground_eq_model hord (fun c hc a b hab => ?_) (fun c hc q u hq => ?_)
    (encClosed hord hlow hK hsh henc) (fun hb => ?_) (fun c hc o t ht => ?_)
  · obtain ⟨kc, hk, n, p, hn, hp, en, ep⟩ := dec c hc
    rcases Finset.mem_union.1 hab with h | h
    · exact hsh.orient kc hk a b (Finset.mem_union_left _ ((e_of_enc hn hp en ep).2 h))
    · exact hsh.orient kc hk a b (Finset.mem_union_right _ ((e_of_enc hn hp en ep).1 h))
  · obtain ⟨kc, hk, n, p, hn, hp, en, ep⟩ := dec c hc
    rw [en] at hq
    obtain ⟨y, hy, hny⟩ := Finset.mem_image.1 hq
    have := hn y hy
    rw [hny] at this
    rcases y with x | ⟨a, b⟩
    · exact hsh.nopred kc hk x hy
    · simp [encK] at this
  · obtain ⟨kc, hk, n, p, hn, hp, en, ep⟩ := dec _ hb
    apply hsh.nobot
    have h1 : kc.neg = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have : n x ∈ (PClause.bot : GEC F Con Rol Ind).neg := by
        rw [en]; exact Finset.mem_image_of_mem _ hx
      simp [PClause.bot] at this
    have h2 : kc.pos = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have : p x ∈ (PClause.bot : GEC F Con Rol Ind).pos := by
        rw [ep]; exact Finset.mem_image_of_mem _ hx
      simp [PClause.bot] at this
    have : kc = PClause.bot := by cases kc; simp_all [PClause.bot]
    exact this ▸ hk
  · obtain ⟨kc, hk, n, p, hn, hp, en, ep⟩ := dec c hc
    exact hsh.noind kc hk o t ((e_of_enc hn hp en ep).1 ht)

end ContextCalculus.CBAlg.GroundEqKM
