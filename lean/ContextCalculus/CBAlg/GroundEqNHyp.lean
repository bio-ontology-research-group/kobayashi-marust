import ContextCalculus.CBAlg.GroundEqNK

/-!
# H5 (d): Hyper at the individuals with merged individuals

The interpretation of the merged candidate model (`GroundEqN.model_n`) on
the normal forms: `B` and `R` read by `J` on normal forms, an individual
denotes its normal form (`gindN`), `f_k` at an individual element `b`
denotes `nf (f_k(b))`.  Merged individuals denote one element, the
representative `b` (`nf (.i b) = .i b`).

* **`holdsO_iffN`**: at a representative, an ontology atom holds iff KM's
  instance of it at `b` is true in the valuation (`valK`).
* **`geq_hyperN`**: when KM's ground state is closed under Hyper at the
  individuals (`GroundEqC.KHypClosed`, premises strictly maximal in KM's
  order), every ontology clause whose body has no Skolem term holds at
  every individual element, for every choice of neighbours among the normal
  forms.  No hypothesis on merges.
* **`km_geq_hyperN`**: KM's closed ground state has a model on the normal
  forms in which every ABox-style atom of the state (no Skolem term) is
  read exactly, and every such ontology clause holds at every individual.
-/

namespace ContextCalculus.CBAlg.GroundEqNHyp

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM GroundEqC GroundEqN GroundEqNK

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

variable {nf : GT F Ind → GT F Ind} (J : GA F Con Rol Ind → Prop) (hid : ∀ u, nf (nf u) = nf u)

/-- The interpretation on the normal forms. -/
def gIN : Interp F Con Rol (NF nf) where
  conc B d := J (.c B d.1)
  role R d e := J (.r R d.1 e.1)
  fn k d := match d.1 with
    | .i o => ⟨nf (.f k o), hid _⟩
    | .f _ _ => d

/-- An individual denotes its normal form. -/
def gindN (o : Ind) : NF nf := ⟨nf (.i o), hid _⟩

variable {J}

theorem evalO_gIN {b : Ind} (hb : nf (.i b) = .i b) (e : ℕ → NF nf) (t : OT F) :
    (evalO (gIN J hid) (gindN hid b) e t).1 = nf (instTG b (fun j => (e j).1) t) := by
  cases t with
  | z j => exact (e j).2.symm
  | f k =>
    show ((gIN J hid).fn k (gindN hid b)).1 = nf (.f k b)
    simp only [gIN, gindN, hb]

/-- At a representative, an ontology atom reads KM's instance at `b`. -/
theorem holdsO_iffN {b : Ind} (hb : nf (.i b) = .i b) (e : ℕ → NF nf) (a : OA F Con Rol) :
    holdsO (gIN J hid) (gindN hid b) e a ↔ valK nf J (.a (instG b (fun j => (e j).1) a)) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · show J (.c B (nf (.i b))) ↔ J (.c B (nf (.i b))); exact Iff.rfl
  · show J (.c B (evalO (gIN J hid) (gindN hid b) e t).1) ↔ _
    rw [evalO_gIN hid hb]
    cases t <;> rfl
  · show J (.r R (nf (.i b)) (evalO (gIN J hid) (gindN hid b) e t).1) ↔ _
    rw [evalO_gIN hid hb]
    cases t <;> rfl
  · show J (.r R (evalO (gIN J hid) (gindN hid b) e t).1 (nf (.i b))) ↔ _
    rw [evalO_gIN hid hb]
    cases t <;> rfl

theorem valK_oriK {tr : GT F Ind → ℕ} (s t : GT F Ind) :
    valK nf J (oriK (Con := Con) (Rol := Rol) tr s t) ↔ nf s = nf t := by
  unfold oriK EqFlat.ori
  split_ifs
  · rfl
  · exact eq_comm

/-- A body instance (no Skolem term) at a representative over normal forms
is an atom over normal forms. -/
theorem nfA_instG {b : Ind} (hb : nf (.i b) = .i b) (e : ℕ → NF nf) (a : OA F Con Rol)
    (hf : a.hasF = false) : nfA nf (instG b (fun j => (e j).1) a) = instG b (fun j => (e j).1) a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · simp [instG, nfA, hb]
  · rcases t with j | k
    · simp only [instG, nfA, (e j).2]
    · simp [OA.hasF, OA.term?] at hf
  · rcases t with j | k
    · simp only [instG, nfA, (e j).2, hb]
    · simp [OA.hasF, OA.term?] at hf
  · rcases t with j | k
    · simp only [instG, nfA, (e j).2, hb]
    · simp [OA.hasF, OA.term?] at hf

variable {tr : GT F Ind → ℕ} {lr : Bool × EqPred.MA (GT F Ind) (GP Con Rol Ind) → ℕ}

/-- **Every ontology clause holds at every individual element of the merged
model**, when KM's ground state is closed under Hyper at the individuals
and the bodies have no Skolem term. -/
theorem geq_hyperN {KS : Finset (KC F Con Rol Ind)} {O : List (OClauseE F Con Rol)}
    (hsat : ∀ c ∈ KS, c.sat (valK nf J))
    (hsupp : ∀ x, GAOK x → nfA nf x = x → J x → SuppN (lkC tr lr) KS nf J x)
    (hH : KHypClosed tr lr O KS) (hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false)
    {b : Ind} (hb : nf (.i b) = .i b) (oc : OClauseE F Con Rol) (hoc : oc ∈ O) (e : ℕ → NF nf)
    (hbody : ∀ a ∈ oc.body, holdsO (gIN J hid) (gindN hid b) e a) :
    (∃ a ∈ oc.head, holdsO (gIN J hid) (gindN hid b) e a) ∨
      (∃ q ∈ oc.heq, evalO (gIN J hid) (gindN hid b) e q.1 = evalO (gIN J hid) (gindN hid b) e q.2) ∨
      (∃ q ∈ oc.hne, evalO (gIN J hid) (gindN hid b) e q.1 ≠ evalO (gIN J hid) (gindN hid b) e q.2) := by
  classical
  set σ : ℕ → GT F Ind := fun j => (e j).1
  have hval : ∀ t t', evalO (gIN J hid) (gindN hid b) e t = evalO (gIN J hid) (gindN hid b) e t' ↔
      nf (instTG b σ t) = nf (instTG b σ t') := by
    intro t t'
    rw [Subtype.ext_iff, evalO_gIN hid hb, evalO_gIN hid hb]
  by_cases hne : ∃ q ∈ oc.hne, evalO (gIN J hid) (gindN hid b) e q.1 ≠ evalO (gIN J hid) (gindN hid b) e q.2
  · exact Or.inr (Or.inr hne)
  push Not at hne
  by_cases htr : ∃ q ∈ oc.heq, instTG b σ q.1 = instTG b σ q.2
  · obtain ⟨q, hq, hqe⟩ := htr
    exact Or.inr (Or.inl ⟨q, hq, (hval q.1 q.2).2 (by rw [hqe])⟩)
  push Not at htr
  have hpre : ∀ a ∈ oc.body, ∃ c, c ∈ KS ∧
      StrictMaxR (fun y => EqPred.rk lr (canonC tr y)) c (.a (instG b σ a)) ∧
      (∀ y ∈ c.neg, valK nf J y) ∧ ∀ y ∈ c.pos, y ≠ .a (instG b σ a) → ¬ valK nf J y := by
    intro a ha
    have hf := hbf oc hoc a ha
    have hn := nfA_instG hb e a hf
    have hv := (holdsO_iffN hid hb e a).1 (hbody a ha)
    have hJ : J (instG b σ a) := by
      have : J (nfA nf (instG b σ a)) := hv
      rwa [hn] at this
    exact hsupp _ (gaok_instG b σ a) hn hJ
  haveI : Nonempty (KC F Con Rol Ind) := ⟨PClause.bot⟩
  choose! prem hpS hpM hpN hpP using hpre
  obtain ⟨d, hd, hdn, hdp⟩ := hH b oc hoc σ prem (fun a ha => ⟨hpS a ha, hpM a ha⟩) htr
  obtain ⟨x, hx, hxt⟩ := hsat d hd (by
    intro y hy
    rcases Finset.mem_union.1 (hdn hy) with h | h
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 h
      exact hpN a (List.mem_toFinset.1 ha) y hya
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      rw [valK_oriK]; exact (hval q.1 q.2).1 (hne q (List.mem_filter.1 hq).1))
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_erase] at hxa
      exact absurd hxt (hpP a (List.mem_toFinset.1 ha) x hxa.2 hxa.1)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact Or.inl ⟨a, ha, (holdsO_iffN hid hb e a).2 hxt⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact Or.inr (Or.inl ⟨q, hq, (hval q.1 q.2).2 ((valK_oriK _ _).1 hxt)⟩)

/-- Every individual denotes a representative. -/
theorem gindN_rep (hdec : ∀ u, tr (nf u) ≤ tr u) (hlow : IndLow tr) (o : Ind) :
    ∃ b, (gindN hid o).1 = .i b ∧ nf (.i b) = .i b := by
  obtain ⟨b, hb⟩ := ind_of_le hlow (hdec (.i o))
  refine ⟨b, hb, ?_⟩
  rw [← hb]; exact hid _

/-- **KM's closed ground state with merged individuals**: the interpretation
on the normal forms satisfies every clause of the state whose atoms have no
Skolem term (the ABox and its consequences between individuals), and every
ontology clause whose body has no Skolem term holds at every individual
element. -/
theorem km_geq_hyperN [Fintype F] [Fintype Ind] {KS : Finset (KC F Con Rol Ind)}
    {O : List (OClauseE F Con Rol)} (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr)
    (hsym : SymMono tr lr) (hK : KClosedC tr lr KS) (hH : KHypClosed tr lr O KS) (hsh : KShapeN tr KS)
    (hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop) (hid : ∀ u, nf (nf u) = nf u),
      (∀ c ∈ KS, c.sat (valK nf J)) ∧
      (∀ o, ∃ b, (gindN hid o).1 = .i b ∧ nf (.i b) = .i b) ∧
      ∀ b, nf (.i b) = .i b → ∀ oc ∈ O, ∀ e : ℕ → NF nf,
        (∀ a ∈ oc.body, holdsO (gIN J hid) (gindN hid b) e a) →
        (∃ a ∈ oc.head, holdsO (gIN J hid) (gindN hid b) e a) ∨
        (∃ q ∈ oc.heq, evalO (gIN J hid) (gindN hid b) e q.1 = evalO (gIN J hid) (gindN hid b) e q.2) ∨
        (∃ q ∈ oc.hne, evalO (gIN J hid) (gindN hid b) e q.1 ≠ evalO (gIN J hid) (gindN hid b) e q.2) := by
  obtain ⟨nf, J, hid, hdec, hsat, hsupp, -⟩ := km_model_n hord hlow hsym hK hsh
  exact ⟨nf, J, hid, hsat, gindN_rep hid hdec hlow, fun b hb oc hoc e hbody =>
    geq_hyperN hid hsat hsupp hH hbf hb oc hoc e hbody⟩

end ContextCalculus.CBAlg.GroundEqNHyp
