import ContextCalculus.CBAlg.EqLayer
import ContextCalculus.CompletenessProp

/-!
# Rewrite-system model for flat equational clauses

The equational core of the per-context model of the CB calculus with
equality (docs/CB-ALGORITHM-PROOF.md section 4.10): ground clauses whose
literals are equations `s ≈ t` and inequations `s ≉ t` between constants
(the neighbour terms of a context), each atom oriented with its larger side
first.  The literal order is term-major on the larger side, and for one
larger side every equation lies below every inequation: the order of the
published calculus, used by the engine since the `lteq` change of
2026-11-28.

`flat_model`: a set of such clauses that is closed under the engine's Eq
(into equations and into inequations, `build_eq`) and Factor
(`factor_with_evidence`) modulo subsumption, and does not contain the empty
clause, has a model given by a normal-form map `nf` (idempotent, never
increasing the rank).  The proof goes up the term order; at each term the
value is chosen by `EqLayer.layer_choice`.
-/

namespace ContextCalculus.CBAlg.EqFlat

open ContextCalculus.PropRes

variable {Tm : Type} [DecidableEq Tm]

abbrev At (Tm : Type) := Tm × Tm
abbrev Cl (Tm : Type) := PClause (At Tm)
abbrev Lit (Tm : Type) := Bool × At Tm

/-- An atom is true when both sides have the same normal form. -/
def tv (nf : Tm → Tm) (a : At Tm) : Prop := nf a.1 = nf a.2

/-- The literals of a clause (`true`: in the head as an equation). -/
def lits (c : Cl Tm) : Finset (Lit Tm) :=
  c.pos.image (fun a => (true, a)) ∪ c.neg.image (fun a => (false, a))

variable (tr : Tm → ℕ) (lr : Lit Tm → ℕ)

/-- The oriented atom for `a`, `b`. -/
def ori (a b : Tm) : At Tm := if tr b < tr a then (a, b) else (b, a)

/-- `l` is a maximal literal of `c`. -/
def IsMax (c : Cl Tm) (l : Lit Tm) : Prop := l ∈ lits c ∧ ∀ l' ∈ lits c, lr l' ≤ lr l

def Subsumed (c : Cl Tm) (S : Finset (Cl Tm)) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

/-- Eq of `s ≈ t` (in `c₀`) into the equation `s ≈ u` of `c`. -/
def supP (c₀ c : Cl Tm) (s t u : Tm) : Cl Tm :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (s, t) ∪ insert (ori tr t u) (c.pos.erase (s, u))⟩

/-- Eq of `s ≈ t` (in `c₀`) into the inequation `s ≉ u` of `c`; `t ≉ t` is
dropped (Ineq). -/
def supN (c₀ c : Cl Tm) (s t u : Tm) : Cl Tm :=
  ⟨c₀.neg ∪ (if u = t then c.neg.erase (s, u) else insert (ori tr t u) (c.neg.erase (s, u))),
    c₀.pos.erase (s, t) ∪ c.pos⟩

/-- Factor: `s ≈ t ∨ s ≈ t'` gives `t ≉ t' ∨ s ≈ t'`. -/
def fact (c : Cl Tm) (s t t' : Tm) : Cl Tm := ⟨insert (ori tr t t') c.neg, c.pos.erase (s, t)⟩

/-- Closure under the equality rules modulo subsumption. -/
structure Closed (S : Finset (Cl Tm)) : Prop where
  supP : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, IsMax lr c₀ (true, (s, t)) → IsMax lr c (true, (s, u)) →
    u ≠ t → Subsumed (supP tr c₀ c s t u) S
  supN : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, IsMax lr c₀ (true, (s, t)) → IsMax lr c (false, (s, u)) →
    Subsumed (supN tr c₀ c s t u) S
  fact : ∀ c ∈ S, ∀ s t t', IsMax lr c (true, (s, t)) → (s, t') ∈ c.pos → t' ≠ t →
    Subsumed (fact tr c s t t') S
  noBot : PClause.bot ∉ S

/-- The closure conditions at one larger side `s` (all that the layer step
for `s` uses). -/
structure ClosedAt (S : Finset (Cl Tm)) (s : Tm) : Prop where
  supP : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ t u, IsMax lr c₀ (true, (s, t)) → IsMax lr c (true, (s, u)) →
    u ≠ t → Subsumed (supP tr c₀ c s t u) S
  supN : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ t u, IsMax lr c₀ (true, (s, t)) → IsMax lr c (false, (s, u)) →
    Subsumed (supN tr c₀ c s t u) S
  fact : ∀ c ∈ S, ∀ t t', IsMax lr c (true, (s, t)) → (s, t') ∈ c.pos → t' ≠ t →
    Subsumed (fact tr c s t t') S

theorem Closed.at {S : Finset (Cl Tm)} (h : Closed tr lr S) (s : Tm) : ClosedAt tr lr S s :=
  ⟨fun c₀ h₀ c hc t u => h.supP c₀ h₀ c hc s t u, fun c₀ h₀ c hc t u => h.supN c₀ h₀ c hc s t u,
    fun c hc t t' => h.fact c hc s t t'⟩

/-- The literal order: term-major on the larger side, equations below
inequations for one larger side. -/
structure OrdOK : Prop where
  tinj : Function.Injective tr
  linj : Function.Injective lr
  term : ∀ σ τ (a b : At Tm), tr a.1 < tr b.1 → lr (σ, a) < lr (τ, b)
  posNeg : ∀ s t u, lr (true, (s, t)) < lr (false, (s, u))

/-- Atoms are oriented. -/
def Oriented (S : Finset (Cl Tm)) : Prop := ∀ c ∈ S, ∀ a ∈ c.neg ∪ c.pos, tr a.2 < tr a.1

variable {tr lr}

theorem mem_lits {c : Cl Tm} {l : Lit Tm} :
    l ∈ lits c ↔ (l.1 = true ∧ l.2 ∈ c.pos) ∨ (l.1 = false ∧ l.2 ∈ c.neg) := by
  rcases l with ⟨b, a⟩
  cases b <;> simp [lits]

/-- The invariant after the terms of rank below `k`. -/
structure Inv (S : Finset (Cl Tm)) (k : ℕ) (nf : Tm → Tm) : Prop where
  above : ∀ u, k ≤ tr u → nf u = u
  idem : ∀ u, nf (nf u) = nf u
  dec : ∀ u, tr (nf u) ≤ tr u
  sat : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, tr a.1 < k) → c.sat (tv nf)

/-- Truth of atoms below `k` depends only on `nf` below `k`. -/
theorem tv_agree {k : ℕ} {nf nf' : Tm → Tm} (h : ∀ u, tr u < k → nf' u = nf u) {a : At Tm}
    (ha : tr a.1 < k) (ho : tr a.2 < tr a.1) : tv nf' a ↔ tv nf a := by
  unfold tv; rw [h _ ha, h _ (lt_trans ho ha)]

theorem sat_agree {k : ℕ} {nf nf' : Tm → Tm} (h : ∀ u, tr u < k → nf' u = nf u)
    {c : Cl Tm} (hlow : ∀ a ∈ c.neg ∪ c.pos, tr a.1 < k)
    (ho : ∀ a ∈ c.neg ∪ c.pos, tr a.2 < tr a.1) (hc : c.sat (tv nf)) : c.sat (tv nf') := by
  intro hneg
  obtain ⟨a, ha, hat⟩ := hc (fun b hb => (tv_agree h (hlow b (Finset.mem_union_left _ hb))
    (ho b (Finset.mem_union_left _ hb))).1 (hneg b hb))
  exact ⟨a, ha, (tv_agree h (hlow a (Finset.mem_union_right _ ha))
    (ho a (Finset.mem_union_right _ ha))).2 hat⟩

theorem inv_zero {S : Finset (Cl Tm)} (hbot : PClause.bot ∉ S) : Inv (tr := tr) S 0 id := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => le_rfl, fun c hc hlow => ?_⟩
  exfalso
  have hn : c.neg = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
    absurd (hlow a (Finset.mem_union_left _ ha)) (Nat.not_lt_zero _))
  have hp : c.pos = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
    absurd (hlow a (Finset.mem_union_right _ ha)) (Nat.not_lt_zero _))
  apply hbot
  have : c = PClause.bot := by cases c; simp_all [PClause.bot]
  exact this ▸ hc

section Step

variable {S : Finset (Cl Tm)} (hord : OrdOK tr lr) (hor : Oriented tr S) (hcl : Closed tr lr S)
  {k : ℕ} {nf : Tm → Tm} (hinv : Inv (tr := tr) S k nf) (s : Tm) (hs : tr s = k)

include hord hinv hs in
/-- A clause whose atoms lie at or below `s`, whose lower literals are false
and which holds no atom at `s` is impossible. -/
theorem has_s {d : Cl Tm} (hd : d ∈ S)
    (hle : ∀ a ∈ d.neg ∪ d.pos, tr a.1 ≤ k)
    (hpos : ∀ a ∈ d.pos, a.1 ≠ s → ¬ tv nf a) (hneg : ∀ a ∈ d.neg, a.1 ≠ s → tv nf a) :
    ∃ a ∈ d.neg ∪ d.pos, a.1 = s := by
  by_contra hno
  push Not at hno
  have hlow : ∀ a ∈ d.neg ∪ d.pos, tr a.1 < k := by
    intro a ha
    rcases lt_or_eq_of_le (hle a ha) with h | h
    · exact h
    · exact absurd (hord.tinj (h.trans hs.symm)) (hno a ha)
  obtain ⟨a, ha, hat⟩ := hinv.sat d hd hlow (fun b hb => hneg b hb (hno b (Finset.mem_union_left _ hb)))
  exact hpos a ha (hno a (Finset.mem_union_right _ ha)) hat

end Step

/-- Clauses of `S` at `s` whose lower literals are false. -/
def Active (S : Finset (Cl Tm)) (k : ℕ) (nf : Tm → Tm) (s : Tm) (c : Cl Tm) : Prop :=
  c ∈ S ∧ (∀ a ∈ c.neg ∪ c.pos, tr a.1 ≤ k) ∧ (∃ a ∈ c.neg ∪ c.pos, a.1 = s) ∧
    (∀ a ∈ c.pos, a.1 ≠ s → ¬ tv nf a) ∧ (∀ a ∈ c.neg, a.1 ≠ s → tv nf a)

/-- The residue of a clause at `s`. -/
def res (s : Tm) (c : Cl Tm) : Finset (EqLayer.Occ Tm) :=
  (c.pos.filter (fun a => a.1 = s)).image (fun a => (true, a.2)) ∪
    (c.neg.filter (fun a => a.1 = s)).image (fun a => (false, a.2))

theorem mem_res {s : Tm} {c : Cl Tm} {o : EqLayer.Occ Tm} :
    o ∈ res s c ↔ (o.1 = true ∧ (s, o.2) ∈ c.pos) ∨ (o.1 = false ∧ (s, o.2) ∈ c.neg) := by
  rcases o with ⟨b, t⟩
  constructor
  · intro h
    simp only [res, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at h
    rcases h with ⟨⟨a1, a2⟩, ⟨ha, rfl⟩, he⟩ | ⟨⟨a1, a2⟩, ⟨ha, rfl⟩, he⟩ <;>
      simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
    · exact Or.inl ⟨rfl, ha⟩
    · exact Or.inr ⟨rfl, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only at h1 <;> subst h1
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(s, t), Finset.mem_filter.2 ⟨h2, rfl⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, t), Finset.mem_filter.2 ⟨h2, rfl⟩, rfl⟩)

section Step2

variable {S : Finset (Cl Tm)} (hord : OrdOK tr lr) (hor : Oriented tr S) (hcl : Closed tr lr S)
  {k : ℕ} {nf : Tm → Tm} (hinv : Inv (tr := tr) S k nf) (s : Tm) (hs : tr s = k)

/-- The occurrence rank at `s`. -/
def ork (lr : Lit Tm → ℕ) (s : Tm) (o : EqLayer.Occ Tm) : ℕ := lr (o.1, (s, o.2))

include hord in
theorem ork_ok : EqLayer.OrdOK (ork lr s) := by
  refine ⟨fun o o' h => ?_, fun t u => hord.posNeg s t u⟩
  have := hord.linj h
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 this.2.2

include hord hs in
/-- A residue maximum is a maximal literal of the clause. -/
theorem isMax_of {c : Cl Tm} (hle : ∀ a ∈ c.neg ∪ c.pos, tr a.1 ≤ k) {m : EqLayer.Occ Tm}
    (hm : m ∈ res s c) (hmax : ∀ o ∈ res s c, ork lr s o ≤ ork lr s m) :
    IsMax lr c (m.1, (s, m.2)) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rcases mem_res.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [mem_lits] <;> simp [h1, h2]
  · rcases l with ⟨b, a⟩
    have haC : a ∈ c.neg ∪ c.pos := by
      rcases mem_lits.1 hl with ⟨_, h⟩ | ⟨_, h⟩
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
    by_cases has : a.1 = s
    · have : (b, a.2) ∈ res s c := by
        rw [mem_res]
        rcases mem_lits.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 <;> subst h1
        · left; exact ⟨rfl, by rw [← has]; exact h2⟩
        · right; exact ⟨rfl, by rw [← has]; exact h2⟩
      have := hmax _ this
      simp only [ork] at this
      have e : a = (s, a.2) := Prod.ext has rfl
      rw [e]; exact this
    · have hlt : tr a.1 < tr s := by
        rcases lt_or_eq_of_le (hle a haC) with h | h
        · omega
        · exact absurd (hord.tinj (h.trans hs.symm)) has
      exact le_of_lt (hord.term b m.1 a (s, m.2) hlt)

end Step2

omit [DecidableEq Tm] in
theorem tv_ori (nf : Tm → Tm) (a b : Tm) : tv nf (ori tr a b) ↔ nf a = nf b := by
  unfold ori tv; split_ifs <;> simp [eq_comm]

theorem ori_fst_lt {a b s : Tm} (ha : tr a < tr s) (hb : tr b < tr s) : tr (ori tr a b).1 < tr s := by
  unfold ori; split_ifs <;> assumption

theorem ori_fst_ne (_hinj : Function.Injective tr) {a b s : Tm} (ha : tr a < tr s)
    (hb : tr b < tr s) : (ori tr a b).1 ≠ s := by
  intro h
  have := ori_fst_lt (tr := tr) ha hb
  rw [h] at this; exact lt_irrefl _ this

theorem res_mono {s : Tm} {c d : Cl Tm} (hn : d.neg ⊆ c.neg) (hp : d.pos ⊆ c.pos) :
    res s d ⊆ res s c := by
  intro o ho
  rw [mem_res] at ho ⊢
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hp h2⟩
  · exact Or.inr ⟨h1, hn h2⟩

section Step3

variable {S : Finset (Cl Tm)} (hord : OrdOK tr lr) (hor : Oriented tr S)
  {k : ℕ} {nf : Tm → Tm} (hinv : Inv (tr := tr) S k nf) (s : Tm) (hs : tr s = k)
  (hcl : ClosedAt tr lr S s)

include hord hinv hs in
/-- A clause of `S` subsumed by a clause with true lower literals... is active. -/
theorem active_of {d : Cl Tm} (hd : d ∈ S) {N P : Finset (At Tm)} (hdn : d.neg ⊆ N)
    (hdp : d.pos ⊆ P) (hle : ∀ a ∈ N ∪ P, tr a.1 ≤ k)
    (hP : ∀ a ∈ P, a.1 ≠ s → ¬ tv nf a) (hN : ∀ a ∈ N, a.1 ≠ s → tv nf a) :
    Active (tr := tr) S k nf s d := by
  have hle' : ∀ a ∈ d.neg ∪ d.pos, tr a.1 ≤ k := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hle a (Finset.mem_union_left _ (hdn h))
    · exact hle a (Finset.mem_union_right _ (hdp h))
  refine ⟨hd, hle', has_s hord hinv s hs hd hle' (fun a ha => hP a (hdp ha))
    (fun a ha => hN a (hdn ha)), fun a ha => hP a (hdp ha), fun a ha => hN a (hdn ha)⟩

open Classical in
/-- The residues at `s`. -/
noncomputable def resSet (S : Finset (Cl Tm)) (k : ℕ) (nf : Tm → Tm) (s : Tm) :
    Finset (Finset (EqLayer.Occ Tm)) :=
  (S.filter (Active (tr := tr) S k nf s)).image (res s)

include hord hor hcl hinv hs in
theorem resSet_closed : EqLayer.Closed nf (ork lr s) (resSet (tr := tr) S k nf s) := by
  classical
  have memR : ∀ {C}, C ∈ resSet (tr := tr) S k nf s →
      ∃ c, Active (tr := tr) S k nf s c ∧ res s c = C := by
    intro C hC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨c, (Finset.mem_filter.1 hc).2, rfl⟩
  have toR : ∀ {c}, Active (tr := tr) S k nf s c → res s c ∈ resSet (tr := tr) S k nf s :=
    fun {c} hc => Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc.1, hc⟩, rfl⟩
  -- lower terms of an active clause
  have low : ∀ {c}, Active (tr := tr) S k nf s c → ∀ a ∈ c.neg ∪ c.pos, tr a.2 < tr s := by
    intro c hc a ha
    have h1 := hor c hc.1 a ha
    have h2 := hc.2.1 a ha
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := memR hC
    obtain ⟨a, ha, has⟩ := hc.2.2.1
    rcases Finset.mem_union.1 ha with h | h
    · exact ⟨(false, a.2), mem_res.2 (Or.inr ⟨rfl, by rw [← has]; exact h⟩)⟩
    · exact ⟨(true, a.2), mem_res.2 (Or.inl ⟨rfl, by rw [← has]; exact h⟩)⟩
  · intro C₀ hC₀ C hC m₀ hm₀ m hm hpos hmax₀ hmax hcase
    obtain ⟨c₀, hc₀, rfl⟩ := memR hC₀
    obtain ⟨c, hc, rfl⟩ := memR hC
    have hM₀ := isMax_of hord s hs hc₀.2.1 hm₀ hmax₀
    have hM := isMax_of hord s hs hc.2.1 hm hmax
    rw [hpos] at hM₀
    have hm₀mem : (s, m₀.2) ∈ c₀.pos := by
      rcases mem_res.1 hm₀ with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [hpos] at h; exact absurd h (by simp)
    have ht : tr m₀.2 < tr s := low hc₀ _ (Finset.mem_union_right _ hm₀mem)
    rcases hcase with ⟨hb, hv⟩ | ⟨hb, hv⟩
    · -- Eq into an equation
      rw [hb] at hM
      have hmmem : (s, m.2) ∈ c.pos := by
        rcases mem_res.1 hm with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hb] at h; exact absurd h (by simp)
      have hu : tr m.2 < tr s := low hc _ (Finset.mem_union_right _ hmmem)
      have hne : m.2 ≠ m₀.2 := fun h => hv (by rw [h])
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supP c₀ hc₀.1 c hc.1 m₀.2 m.2 hM₀ hM hne
      have hact := active_of hord hinv s hs hd hdn hdp
        (by
          intro a ha
          simp only [supP, Finset.mem_union, Finset.mem_insert] at ha
          rcases ha with (h | h) | h | h | h
          · exact hc₀.2.1 a (Finset.mem_union_left _ h)
          · exact hc.2.1 a (Finset.mem_union_left _ h)
          · exact hc₀.2.1 a (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))
          · subst h; have := ori_fst_lt (tr := tr) ht hu; omega
          · exact hc.2.1 a (Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
        (by
          intro a ha has
          rcases Finset.mem_union.1 ha with h | h
          · exact hc₀.2.2.2.1 a (Finset.mem_of_mem_erase h) has
          · rcases Finset.mem_insert.1 h with h | h
            · subst h; rw [tv_ori]; exact fun h => hv h.symm
            · exact hc.2.2.2.1 a (Finset.mem_of_mem_erase h) has)
        (by
          intro a ha has
          simp only [supP, Finset.mem_union] at ha
          rcases ha with h | h
          · exact hc₀.2.2.2.2 a h has
          · exact hc.2.2.2.2 a h has)
      refine ⟨res s d, toR hact, fun o ho => ?_⟩
      have ho' := res_mono hdn hdp ho
      rw [mem_res] at ho'
      simp only [supP, Finset.mem_union, Finset.mem_insert] at ho'
      rcases ho' with ⟨h1, (h | h | h)⟩ | ⟨h1, (h | h)⟩
      · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inl ⟨h1,
          Finset.mem_of_mem_erase h⟩)⟩)
        intro he; subst he
        exact (Finset.mem_erase.1 h).1 rfl
      · exact absurd (congrArg Prod.fst h).symm (ori_fst_ne hord.tinj ht hu)
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inl ⟨h1,
          Finset.mem_of_mem_erase h⟩)⟩)
        intro he; subst he
        exact (Finset.mem_erase.1 h).1 rfl
      · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inr ⟨h1, h⟩)⟩)
        intro he; subst he; rw [hpos] at h1; exact absurd h1 (by simp)
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inr ⟨h1, h⟩)⟩)
        intro he; subst he; rw [hb] at h1; exact absurd h1 (by simp)
    · -- Eq into an inequation
      rw [hb] at hM
      have hmmem : (s, m.2) ∈ c.neg := by
        rcases mem_res.1 hm with ⟨h, _⟩ | ⟨_, h⟩
        · rw [hb] at h; exact absurd h (by simp)
        · exact h
      have hu : tr m.2 < tr s := low hc _ (Finset.mem_union_left _ hmmem)
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supN c₀ hc₀.1 c hc.1 m₀.2 m.2 hM₀ hM
      have hact := active_of hord hinv s hs hd hdn hdp
        (by
          intro a ha
          simp only [supN, Finset.mem_union] at ha
          rcases ha with (h | h) | (h | h)
          · exact hc₀.2.1 a (Finset.mem_union_left _ h)
          · split_ifs at h with hut
            · exact hc.2.1 a (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
            · rcases Finset.mem_insert.1 h with h | h
              · subst h; have := ori_fst_lt (tr := tr) ht hu; omega
              · exact hc.2.1 a (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
          · exact hc₀.2.1 a (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))
          · exact hc.2.1 a (Finset.mem_union_right _ h))
        (by
          intro a ha has
          simp only [supN, Finset.mem_union] at ha
          rcases ha with h | h
          · exact hc₀.2.2.2.1 a (Finset.mem_of_mem_erase h) has
          · exact hc.2.2.2.1 a h has)
        (by
          intro a ha has
          simp only [supN, Finset.mem_union] at ha
          rcases ha with h | h
          · exact hc₀.2.2.2.2 a h has
          · split_ifs at h with hut
            · exact hc.2.2.2.2 a (Finset.mem_of_mem_erase h) has
            · rcases Finset.mem_insert.1 h with h | h
              · subst h; rw [tv_ori]; exact hv.symm
              · exact hc.2.2.2.2 a (Finset.mem_of_mem_erase h) has)
      refine ⟨res s d, toR hact, fun o ho => ?_⟩
      have ho' := res_mono hdn hdp ho
      rw [mem_res] at ho'
      simp only [supN, Finset.mem_union] at ho'
      rcases ho' with ⟨h1, (h | h)⟩ | ⟨h1, (h | h)⟩
      · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inl ⟨h1,
          Finset.mem_of_mem_erase h⟩)⟩)
        intro he; subst he
        exact (Finset.mem_erase.1 h).1 rfl
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inl ⟨h1, h⟩)⟩)
        intro he; subst he; rw [hb] at h1; exact absurd h1 (by simp)
      · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inr ⟨h1, h⟩)⟩)
        intro he; subst he; rw [hpos] at h1; exact absurd h1 (by simp)
      · have h' : (s, o.2) ∈ c.neg.erase (s, m.2) := by
          split_ifs at h with hut
          · exact h
          · rcases Finset.mem_insert.1 h with h | h
            · exact absurd (congrArg Prod.fst h).symm (ori_fst_ne hord.tinj ht hu)
            · exact h
        refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inr ⟨h1,
          Finset.mem_of_mem_erase h'⟩)⟩)
        intro he; subst he
        exact (Finset.mem_erase.1 h').1 rfl
  · intro C hC m hm o ho hmp hop hne hv hmax
    obtain ⟨c, hc, rfl⟩ := memR hC
    have hM := isMax_of hord s hs hc.2.1 hm hmax
    rw [hmp] at hM
    have hmmem : (s, m.2) ∈ c.pos := by
      rcases mem_res.1 hm with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [hmp] at h; exact absurd h (by simp)
    have homem : (s, o.2) ∈ c.pos := by
      rcases mem_res.1 ho with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [hop] at h; exact absurd h (by simp)
    have hne2 : o.2 ≠ m.2 := fun h => hne (Prod.ext (by rw [hop, hmp]) h)
    have ht : tr m.2 < tr s := low hc _ (Finset.mem_union_right _ hmmem)
    have ht' : tr o.2 < tr s := low hc _ (Finset.mem_union_right _ homem)
    obtain ⟨d, hd, hdn, hdp⟩ := hcl.fact c hc.1 m.2 o.2 hM homem hne2
    have hact := active_of hord hinv s hs hd hdn hdp
      (by
        intro a ha
        simp only [fact, Finset.mem_union, Finset.mem_insert] at ha
        rcases ha with (h | h) | h
        · subst h; have := ori_fst_lt (tr := tr) ht ht'; omega
        · exact hc.2.1 a (Finset.mem_union_left _ h)
        · exact hc.2.1 a (Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
      (by
        intro a ha has
        exact hc.2.2.2.1 a (Finset.mem_of_mem_erase ha) has)
      (by
        intro a ha has
        simp only [fact, Finset.mem_insert] at ha
        rcases ha with h | h
        · subst h; rw [tv_ori]; exact hv.symm
        · exact hc.2.2.2.2 a h has)
    refine ⟨res s d, toR hact, fun x hx => ?_⟩
    have hx' := res_mono hdn hdp hx
    rw [mem_res] at hx'
    simp only [fact, Finset.mem_insert] at hx'
    rcases hx' with ⟨h1, h⟩ | ⟨h1, (h | h)⟩
    · refine Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inl ⟨h1, Finset.mem_of_mem_erase h⟩)⟩
      intro he; subst he
      exact (Finset.mem_erase.1 h).1 rfl
    · exact absurd (congrArg Prod.fst h).symm (ori_fst_ne hord.tinj ht ht')
    · refine Finset.mem_erase.2 ⟨?_, mem_res.2 (Or.inr ⟨h1, h⟩)⟩
      intro he; subst he; rw [hmp] at h1; exact absurd h1 (by simp)

end Step3

section Main

variable {S : Finset (Cl Tm)} (hord : OrdOK tr lr) (hor : Oriented tr S) (hcl : Closed tr lr S)

include hord hor in
/-- The step for the terms of rank `k`: the new normal-form map agrees with
the old one off rank `k`, and a term of rank `k` that it reduces is reduced
by a *productive* clause (its maximal equation `s ≈ t₀` true, every other
literal false). -/
theorem step {k : ℕ} {nf : Tm → Tm} (hinv : Inv (tr := tr) S k nf)
    (hclk : ∀ s, tr s = k → ClosedAt tr lr S s) :
    ∃ nf', Inv (tr := tr) S (k + 1) nf' ∧ (∀ u, tr u ≠ k → nf' u = nf u) ∧
      ∀ s, tr s = k → nf' s ≠ s → ∃ c ∈ S, ∃ t₀, IsMax lr c (true, (s, t₀)) ∧
        nf' t₀ = nf' s ∧ (∀ a ∈ c.neg ∪ c.pos, tr a.1 ≤ k) ∧ (∀ a ∈ c.neg, tv nf' a) ∧
        ∀ a ∈ c.pos, a ≠ (s, t₀) → ¬ tv nf' a := by
  classical
  by_cases hex : ∃ s, tr s = k
  · obtain ⟨s, hs⟩ := hex
    obtain ⟨τ, hτ, hsat⟩ := EqLayer.layer_choice nf (ork lr s) (resSet (tr := tr) S k nf s)
      (ork_ok hord s) (resSet_closed hord hor hinv s hs (hclk s hs))
    let nf' : Tm → Tm := fun u => if u = s then τ.getD s else nf u
    have hagree : ∀ u, tr u < k → nf' u = nf u := by
      intro u hu
      have : u ≠ s := by rintro rfl; omega
      simp [nf', this]
    have hτlow : ∀ a, τ = some a → tr a < k ∧ nf a = a := by
      intro a ha
      rcases hτ with h | ⟨C, hC, o, ho, -, h, -, -⟩
      · rw [h] at ha; exact absurd ha (by simp)
      · rw [h] at ha
        obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hC
        have hc := (Finset.mem_filter.1 hc').2
        have hmem : (s, o.2) ∈ c.neg ∪ c.pos := by
          rcases mem_res.1 ho with ⟨_, h⟩ | ⟨_, h⟩
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ h
        have h1 := hor c hc.1 _ hmem
        simp only at h1
        have h2 := hinv.dec o.2
        obtain rfl := Option.some_injective _ ha
        exact ⟨by omega, hinv.idem o.2⟩
    have hns : ∀ u, u ≠ s → nf u ≠ s := by
      intro u hu h
      by_cases hk : tr u < k
      · have := hinv.dec u; rw [h] at this; omega
      · rw [hinv.above u (by omega)] at h; exact hu h
    have hInv : Inv (tr := tr) S (k + 1) nf' := by
      refine ⟨fun u hu => ?_, fun u => ?_, fun u => ?_, fun c hc hlow => ?_⟩
      · have : u ≠ s := by rintro rfl; omega
        simp only [nf', this, if_false]; exact hinv.above u (by omega)
      · by_cases hu : u = s
        · subst hu
          cases hτ' : τ with
          | none => simp [nf', hτ']
          | some a =>
            obtain ⟨h1, h2⟩ := hτlow a hτ'
            have : a ≠ u := by rintro rfl; omega
            simp [nf', hτ', this, h2]
        · simp only [nf', hu, if_false, hns u hu]; exact hinv.idem u
      · by_cases hu : u = s
        · subst hu
          cases hτ' : τ with
          | none => simp [nf', hτ']
          | some a =>
            obtain ⟨h1, -⟩ := hτlow a hτ'
            simp only [nf', if_true, hτ', Option.getD_some]; omega
        · simp only [nf', hu, if_false]; exact hinv.dec u
      · by_cases hall : ∀ a ∈ c.neg ∪ c.pos, tr a.1 < k
        · exact sat_agree hagree hall (hor c hc) (hinv.sat c hc hall)
        have hle : ∀ a ∈ c.neg ∪ c.pos, tr a.1 ≤ k := fun a ha => Nat.lt_succ_iff.1 (hlow a ha)
        push Not at hall
        obtain ⟨a, ha, hak⟩ := hall
        have has : a.1 = s := hord.tinj (le_antisymm (hle a ha) hak |>.trans hs.symm)
        have hlowt : ∀ b ∈ c.neg ∪ c.pos, b.1 ≠ s → tr b.1 < k := by
          intro b hb hne
          rcases lt_or_eq_of_le (hle b hb) with h | h
          · exact h
          · exact absurd (hord.tinj (h.trans hs.symm)) hne
        have tvlow : ∀ b ∈ c.neg ∪ c.pos, b.1 ≠ s → (tv nf' b ↔ tv nf b) := fun b hb hne =>
          tv_agree hagree (hlowt b hb hne) (hor c hc b hb)
        by_cases hact : Active (tr := tr) S k nf s c
        · obtain ⟨o, ho, hot⟩ := hsat (res s c) (Finset.mem_image.2 ⟨c, Finset.mem_filter.2
            ⟨hc, hact⟩, rfl⟩)
          have hmem : (s, o.2) ∈ c.neg ∪ c.pos := by
            rcases mem_res.1 ho with ⟨_, h⟩ | ⟨_, h⟩
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ h
          have hlt : tr o.2 < k := by have := hor c hc _ hmem; simp only at this; omega
          have hos : o.2 ≠ s := by rintro h; rw [h] at hlt; omega
          have hval : tv nf' (s, o.2) ↔ τ.getD s = nf o.2 := by
            simp [tv, nf', hos]
          unfold EqLayer.OTrue at hot
          rcases mem_res.1 ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1] at hot
            intro _
            exact ⟨_, h2, hval.2 (by rw [← hot]; rfl)⟩
          · rw [if_neg (by simp [h1])] at hot
            intro hneg
            exfalso
            have := hval.1 (hneg _ h2)
            cases hτ' : τ with
            | none =>
              rw [hτ'] at this
              simp only [Option.getD_none] at this
              have := hinv.dec o.2; rw [← ‹s = nf o.2›] at this; omega
            | some a => rw [hτ'] at this hot; exact hot (by rw [← this]; rfl)
        · simp only [Active, not_and_or] at hact
          rcases hact with h | h | h | h | h
          · exact absurd hc h
          · exact absurd hle h
          · exact absurd ⟨a, ha, has⟩ h
          · push Not at h
            obtain ⟨b, hb, hbs, hbt⟩ := h
            intro _
            exact ⟨b, hb, (tvlow b (Finset.mem_union_right _ hb) hbs).2 hbt⟩
          · push Not at h
            obtain ⟨b, hb, hbs, hbt⟩ := h
            intro hneg
            exact absurd ((tvlow b (Finset.mem_union_left _ hb) hbs).1 (hneg b hb)) hbt
    refine ⟨nf', hInv, fun u hu => ?_, fun s' hs' hred => ?_⟩
    · have : u ≠ s := by rintro rfl; exact hu hs
      simp [nf', this]
    · obtain rfl : s' = s := hord.tinj (hs'.trans hs.symm)
      rcases hτ with h | ⟨C, hC, o, ho, hop, h, homax, hoth⟩
      · exact absurd (by simp [nf', h]) hred
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hC
      have hact := (Finset.mem_filter.1 hc').2
      have hcS := hact.1
      have homem : (s', o.2) ∈ c.pos := by
        rcases mem_res.1 ho with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · rw [hop] at h1; exact absurd h1 (by simp)
      have hlt : tr o.2 < k := by
        have := hor c hcS _ (Finset.mem_union_right _ homem); simp only at this; omega
      have hos : o.2 ≠ s' := by rintro h; rw [h] at hlt; omega
      have hnfs : nf' s' = nf o.2 := by simp [nf', h]
      have hnfo : nf' o.2 = nf o.2 := hagree _ hlt
      have hlowt : ∀ b ∈ c.neg ∪ c.pos, b.1 ≠ s' → tr b.1 < k := by
        intro b hb hne
        rcases lt_or_eq_of_le (hact.2.1 b hb) with h' | h'
        · exact h'
        · exact absurd (hord.tinj (h'.trans hs.symm)) hne
      have tvlow : ∀ b ∈ c.neg ∪ c.pos, b.1 ≠ s' → (tv nf' b ↔ tv nf b) := fun b hb hne =>
        tv_agree hagree (hlowt b hb hne) (hor c hcS b hb)
      have hval : ∀ t, tr t < k → (tv nf' (s', t) ↔ τ.getD s' = nf t) := by
        intro t ht
        have : t ≠ s' := by rintro rfl; omega
        simp [tv, nf', this]
      have hlt2 : ∀ b ∈ c.neg ∪ c.pos, b.1 = s' → tr b.2 < k := by
        intro b hb hb1
        have := hor c hcS b hb; rw [hb1] at this; omega
      have hM := isMax_of hord s' hs hact.2.1 ho homax
      rw [hop] at hM
      refine ⟨c, hcS, o.2, hM, by rw [hnfo, hnfs], hact.2.1, fun a ha => ?_, fun a ha hne => ?_⟩
      · by_cases has : a.1 = s'
        · have hmem : (false, a.2) ∈ res s' c :=
            mem_res.2 (Or.inr ⟨rfl, by rw [← has]; exact ha⟩)
          have hne' : (false, a.2) ≠ o := by intro h'; rw [← h'] at hop; exact absurd hop (by simp)
          have hnt := hoth _ hmem hne'
          simp only [EqLayer.OTrue, h, Bool.false_eq_true, if_false, ne_eq, not_not] at hnt
          have e : a = (s', a.2) := Prod.ext has rfl
          rw [e, hval a.2 (hlt2 a (Finset.mem_union_left _ ha) has)]
          rw [Option.some_injective _ hnt, h]; rfl
        · exact (tvlow a (Finset.mem_union_left _ ha) has).2 (hact.2.2.2.2 a ha has)
      · by_cases has : a.1 = s'
        · have hmem : (true, a.2) ∈ res s' c :=
            mem_res.2 (Or.inl ⟨rfl, by rw [← has]; exact ha⟩)
          have hne' : (true, a.2) ≠ o := by
            intro h'; apply hne; exact Prod.ext has (by rw [← h'])
          have hnt := hoth _ hmem hne'
          simp only [EqLayer.OTrue, h, if_true] at hnt
          have e : a = (s', a.2) := Prod.ext has rfl
          rw [e, hval a.2 (hlt2 a (Finset.mem_union_right _ ha) has)]
          rw [h, Option.getD_some]
          intro h''; exact hnt (by rw [h''])
        · rw [tvlow a (Finset.mem_union_right _ ha) has]; exact hact.2.2.2.1 a ha has
  · refine ⟨nf, ⟨fun u hu => hinv.above u (by omega), hinv.idem, hinv.dec, fun c hc hlow => ?_⟩,
      fun _ _ => rfl, fun s hs _ => absurd ⟨s, hs⟩ hex⟩
    refine hinv.sat c hc (fun a ha => ?_)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (hlow a ha)) with h | h
    · exact h
    · exact absurd ⟨a.1, h⟩ hex

include hord hor hcl in
/-- **The rewrite-system model of flat equational clauses.** -/
theorem flat_model [Fintype Tm] :
    ∃ nf : Tm → Tm, (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      ∀ c ∈ S, c.sat (tv nf) := by
  have key : ∀ k, ∃ nf, Inv (tr := tr) S k nf := by
    intro k
    induction k with
    | zero => exact ⟨id, inv_zero hcl.noBot⟩
    | succ k ih =>
      obtain ⟨nf, h⟩ := ih
      obtain ⟨nf', h', -⟩ := step hord hor h (fun s _ => Closed.at _ _ hcl s)
      exact ⟨nf', h'⟩
  obtain ⟨nf, h⟩ := key (Finset.univ.sup tr + 1)
  refine ⟨nf, h.idem, h.dec, fun c hc => h.sat c hc (fun a _ => ?_)⟩
  have := Finset.le_sup (f := tr) (Finset.mem_univ a.1)
  omega

end Main

end ContextCalculus.CBAlg.EqFlat
