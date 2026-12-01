import ContextCalculus.CBAlg.EqPredC
import ContextCalculus.CBAlg.GroundEqKM

/-!
# H5, steps 1–2 with KM's one atom per role assertion (route A of section 4.56)

`GroundEq` encodes a role atom `R(a, o)` between two individuals in two ways
(`out R a (o)` and `inn R o (a)`), at two levels, while KM stores one atom
ranked at `max(a, o)`.  Here every ground atom has **one** encoding, the
canonical one (`cnG`, `encC`): its rewritable term is the larger of the two
individuals (`out R o (o)` for a loop), and `EqPredC` reads every atom
through it.  Eq into `R(f(o'), o)` with `f(o') ≈ a` gives `R(a, o)`, which
KM ranks at `max(a, o)`; `EqPredC.supRC` produces exactly that encoding.

* `cnG`, `cnG_ok` (idempotent, monotone when individuals lie below Skolem
  terms), `cnG_swap` (the two encodings of `R(a, o)` have one canonical
  form).
* **`ground_eq_modelC`**: the merged model of a closed set of canonical
  ground clauses (`EqPredC.pred_modelC`), every individual fixed, a term
  moved only if it is the larger side of a head equation.
* `gIC`, **`holdsG_iffC`**: the interpretation on the normal forms reads
  every ground atom of the ground context exactly as the valuation does.
* `HypClosedC`, **`geq_hyperC`**: Hyper at the individuals over the
  canonical encoding gives every ontology clause at every individual.
* The link to KM's state (`KA`, one atom per assertion): `canonC`, `encCl`
  (each KM clause has one encoding), `IsMaxKC` (KM's order read through the
  canonical encoding), `KClosedC`, `KHypClosed` (KM's Eq, Factor and Hyper
  closure), **`encClosedC`**, **`km_hypClosed`**, **`km_ground_eq_modelC`**
  and **`km_geq_hyper`**: KM's closed ground state of this shape has the
  merged model, and every ontology clause holds at every individual.
-/

namespace ContextCalculus.CBAlg.GroundEqC

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

variable (tr : GT F Ind → ℕ)

/-- The canonical encoding: a role atom between two individuals is stored
with its larger individual rewritable (KM ranks it at `max(a, o)`). -/
def cnG : GP Con Rol Ind → GT F Ind → GP Con Rol Ind × GT F Ind
  | .out R o, .i o' => if tr (.i o') < tr (.i o) then (.inn R o', .i o) else (.out R o, .i o')
  | .inn R o, .i o' => if tr (.i o) < tr (.i o') then (.inn R o, .i o') else (.out R o', .i o)
  | q, u => (q, u)

/-- The canonical encoding of a ground atom. -/
def encC (x : GA F Con Rol Ind) : MA (GT F Ind) (GP Con Rol Ind) :=
  match encA x with
  | .p q u => .p (cnG tr q u).1 (cnG tr q u).2
  | .e s t => .e s t

variable {tr}

theorem cnG_skolem (q : GP Con Rol Ind) (k : F) (o : Ind) : cnG tr q (.f k o) = (q, .f k o) := by
  cases q <;> rfl

theorem cnG_c (B : Con) (u : GT F Ind) : cnG (Rol := Rol) tr (.c B) u = (.c B, u) := rfl

/-- The two encodings of `R(a, o)` have one canonical form. -/
theorem cnG_swap (R : Rol) (a o : Ind) :
    cnG tr (.inn R o) (.i a) = cnG (F := F) (Con := Con) tr (.out R a) (.i o) := rfl

theorem cnG_ind (q : GP Con Rol Ind) (o : Ind) : ∃ o', (cnG tr q (.i o)).2 = (.i o' : GT F Ind) := by
  cases q with
  | c B => exact ⟨o, rfl⟩
  | out R o₁ => simp only [cnG]; split_ifs <;> exact ⟨_, rfl⟩
  | inn R o₁ => simp only [cnG]; split_ifs <;> exact ⟨_, rfl⟩
  | junk => exact ⟨o, rfl⟩

/-- **The canonical encoding is admissible** when individuals lie below
Skolem terms. -/
theorem cnG_ok (hlow : IndLow tr) : CnOK (cnG (Con := Con) (Rol := Rol) tr) tr := by
  refine ⟨fun q u => ?_, fun q u v hq hv => ?_⟩
  · rcases u with o' | ⟨k, o'⟩
    · cases q with
      | c B => rfl
      | out R o =>
        simp only [cnG]
        by_cases h : tr (.i o') < tr (.i o)
        · simp only [h, if_true, cnG]
        · simp only [h, if_false, cnG]
      | inn R o =>
        simp only [cnG]
        by_cases h : tr (.i o) < tr (.i o')
        · simp only [h, if_true, cnG]
        · simp only [h, if_false, cnG]
      | junk => rfl
    · rw [cnG_skolem, cnG_skolem]
  · rcases v with o' | ⟨k, o'⟩
    · cases q with
      | c B => exact hv
      | junk => exact hv
      | out R o =>
        simp only [cnG]
        split_ifs with h
        · -- the canonical term is `o`
          show tr (.i o) ≤ tr u
          rcases u with u' | ⟨k', u'⟩
          · simp only [cnG] at hq
            split_ifs at hq with h'
            · simp at hq
            · omega
          · exact le_of_lt (hlow _ _ _)
        · exact hv
      | inn R o =>
        simp only [cnG]
        split_ifs with h
        · exact hv
        · show tr (.i o) ≤ tr u
          rcases u with u' | ⟨k', u'⟩
          · simp only [cnG] at hq
            split_ifs at hq with h'
            · omega
            · simp at hq
          · exact le_of_lt (hlow _ _ _)
    · rw [cnG_skolem]; exact hv

theorem encC_eq (x : GA F Con Rol Ind) (hx : GAOK x) :
    ∃ q u, encA x = .p q u ∧ encC tr x = .p (cnG tr q u).1 (cnG tr q u).2 := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · exact ⟨_, _, rfl, rfl⟩
  · rcases u with o | ⟨k, o⟩
    · exact ⟨_, _, rfl, rfl⟩
    · rcases v with o' | ⟨k', o'⟩
      · exact ⟨_, _, rfl, rfl⟩
      · exact hx.elim

theorem can_encC (hlow : IndLow tr) (x : GA F Con Rol Ind) (hx : GAOK x) : Can (cnG tr) (encC tr x) := by
  obtain ⟨q, u, -, h⟩ := encC_eq x hx
  rw [h]
  show cnG tr _ _ = _
  rw [(cnG_ok hlow).idem]

/-! ## The model -/

/-- **The ground context's merged model, one encoding per atom.** -/
theorem ground_eq_modelC [Fintype F] [Fintype Ind]
    {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ} {S : Finset (GEC F Con Rol Ind)}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr)
    (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a)
    (hnp : ∀ c ∈ S, ∀ q u, MA.p q u ∉ c.neg) (hcl : ClosedC (cnG tr) tr lr S)
    (hcan : ∀ c ∈ S, ∀ a ∈ c.neg ∪ c.pos, Can (cnG tr) a) (hbot : PClause.bot ∉ S)
    (hind : ∀ c ∈ S, ∀ o t, MA.e (.i o) t ∉ c.pos) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧ (∀ o, nf (.i o) = .i o) ∧
      (∀ c ∈ S, c.sat (valC (cnG tr) nf J)) ∧
      (∀ q u, nf u = u → J q u → SuppC (cnG tr) lr S nf J q u) ∧
      (∀ u, nf u ≠ u → ∃ c ∈ S, ∃ t, MA.e u t ∈ c.pos) := by
  have hnr : ∀ (q : GP Con Rol Ind) (v : GT F Ind), cnG tr q v = (q, v) ∨
      (NoRed S v ∧ NoRed S (cnG tr q v).2) := by
    intro q v
    rcases v with o | ⟨k, o⟩
    · right
      obtain ⟨o', ho'⟩ := cnG_ind (tr := tr) q o
      rw [ho']
      exact ⟨fun c hc t => hind c hc o t, fun c hc t => hind c hc o' t⟩
    · exact Or.inl (cnG_skolem q k o)
  obtain ⟨nf, J, hid, hdec, -, -, hsat, hsupp, hred⟩ := pred_modelC (k₀ := 0)
    (J₀ := fun _ _ => False) hord hor (fun c hc q u h => absurd h (hnp c hc q u))
    hcl (cnG_ok hlow) hcan hnr (fun c hc hlev => by
      have hn : c.neg = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
        absurd (hlev a (Finset.mem_union_left _ ha)) (Nat.not_lt_zero _))
      have hp : c.pos = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
        absurd (hlev a (Finset.mem_union_right _ ha)) (Nat.not_lt_zero _))
      have : c = PClause.bot := by cases c; simp_all [PClause.bot]
      exact absurd (this ▸ hc) hbot)
  refine ⟨nf, J, hid, hdec, fun o => ?_, hsat, fun q u h1 h2 => hsupp q u (Nat.zero_le _) h1 h2, hred⟩
  by_contra h
  obtain ⟨c, hc, t, ht⟩ := hred _ h
  exact hind c hc o t ht

section Interp

variable {nf : GT F Ind → GT F Ind} (J : GP Con Rol Ind → GT F Ind → Prop)

variable (tr) in
/-- The interpretation on the normal forms, every atom read through the
canonical encoding. -/
def gIC (hid : ∀ u, nf (nf u) = nf u) : Interp F Con Rol (NF nf) where
  conc B d := J (.c B) d.1
  role R d e := (∃ o : Ind, d.1 = .i o ∧ J (cnG (Con := Con) tr (.out R o) e.1).1
      (cnG (Con := Con) tr (.out R o) e.1).2) ∨
    (∃ o : Ind, e.1 = .i o ∧ J (cnG (Con := Con) tr (.inn R o) d.1).1
      (cnG (Con := Con) tr (.inn R o) d.1).2)
  fn k d := match d.1 with
    | .i o => ⟨nf (.f k o), hid _⟩
    | .f _ _ => d

variable {J}
variable (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o)

theorem evG_gIC (t : GT F Ind) : (evG (gIC tr J hid) (gind hfix) t).1 = nf t := by
  cases t with
  | i o => exact (hfix o).symm
  | f k o => rfl

/-- **The interpretation reads every atom of the ground context exactly as
the valuation does.** -/
theorem holdsG_iffC (x : GA F Con Rol Ind) (hx : GAOK x) :
    holdsG (gIC tr J hid) (gind hfix) x ↔ valC (cnG tr) nf J (encA x) := by
  rcases x with ⟨B, t⟩ | ⟨R, s, t⟩
  · show J (.c B) (evG (gIC tr J hid) (gind hfix) t).1 ↔ J (cnG tr (.c B) (nf t)).1 (cnG tr (.c B) (nf t)).2
    rw [evG_gIC hid hfix]; rfl
  · show (∃ o, (evG (gIC tr J hid) (gind hfix) s).1 = .i o ∧ _) ∨
      (∃ o, (evG (gIC tr J hid) (gind hfix) t).1 = .i o ∧ _) ↔ _
    rw [evG_gIC hid hfix, evG_gIC hid hfix]
    rcases s with o | ⟨k, o⟩
    · show _ ↔ J (cnG tr (.out R o) (nf t)).1 (cnG tr (.out R o) (nf t)).2
      constructor
      · rintro (⟨o₁, h1, h2⟩ | ⟨o₂, h1, h2⟩)
        · rw [hfix o] at h1; cases h1; exact h2
        · rw [hfix o, cnG_swap] at h2; rw [h1]; exact h2
      · intro h; exact Or.inl ⟨o, hfix o, h⟩
    · rcases t with o' | ⟨k', o'⟩
      · show _ ↔ J (cnG tr (.inn R o') (nf (.f k o))).1 (cnG tr (.inn R o') (nf (.f k o))).2
        constructor
        · rintro (⟨o₁, h1, h2⟩ | ⟨o₂, h1, h2⟩)
          · rw [hfix o', ← cnG_swap] at h2; rw [h1]; exact h2
          · rw [hfix o'] at h1; cases h1; exact h2
        · intro h; exact Or.inr ⟨o', hfix o', h⟩
      · exact hx.elim

include hfix in
/-- The canonical encoding has the value of the encoding when individuals
are fixed. -/
theorem valC_encC (x : GA F Con Rol Ind) (hx : GAOK x) (hlow : IndLow tr) :
    valC (cnG tr) nf J (encC tr x) ↔ valC (cnG tr) nf J (encA x) := by
  obtain ⟨q, u, h1, h2⟩ := encC_eq x hx
  rw [h1, h2]
  simp only [valC]
  rcases u with o | ⟨k, o⟩
  · obtain ⟨o', ho'⟩ := cnG_ind (tr := tr) q o
    rw [ho', hfix o', hfix o, ← ho', (cnG_ok hlow).idem]
  · rw [cnG_skolem]

end Interp

/-! ## Hyper at the individuals -/

variable (tr) (lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ)

/-- The Hyper resolvent with the canonical encoding of the body instances. -/
def hypResC (o : Ind) (σ : ℕ → GT F Ind) (oc : OClauseE F Con Rol)
    (prem : OA F Con Rol → GEC F Con Rol Ind) : GEC F Con Rol Ind :=
  ⟨oc.body.toFinset.biUnion (fun a => (prem a).neg) ∪
      ((oc.hne.filter (fun q => instTG o σ q.1 ≠ instTG o σ q.2)).map
        (fun q => eqA tr (instTG o σ q.1) (instTG o σ q.2))).toFinset,
    oc.body.toFinset.biUnion (fun a => (prem a).pos.erase (encC tr (instG o σ a))) ∪
      (oc.head.map (fun a => encC tr (instG o σ a))).toFinset ∪
      (oc.heq.map (fun q => eqA tr (instTG o σ q.1) (instTG o σ q.2))).toFinset⟩

/-- **Closure under Hyper at every individual**, premises productive for the
canonical encoding of the body instances. -/
def HypClosedC (O : List (OClauseE F Con Rol)) (S : Finset (GEC F Con Rol Ind)) : Prop :=
  ∀ o, ∀ oc ∈ O, ∀ (σ : ℕ → GT F Ind) (prem : OA F Con Rol → GEC F Con Rol Ind),
    (∀ a ∈ oc.body, prem a ∈ S ∧ StrictMaxR (EqPred.rk lr) (prem a) (encC tr (instG o σ a))) →
    (∀ p ∈ oc.heq, instTG o σ p.1 ≠ instTG o σ p.2) →
    EqPred.Subsumed (hypResC tr o σ oc prem) S

variable {tr lr}

theorem val_eqAC {nf : GT F Ind → GT F Ind} {J : GP Con Rol Ind → GT F Ind → Prop} (s t : GT F Ind) :
    valC (cnG tr) nf J (eqA tr s t) ↔ nf s = nf t := by
  unfold eqA EqFlat.ori
  split_ifs
  · rfl
  · exact eq_comm

section Hyper

variable {nf : GT F Ind → GT F Ind} {J : GP Con Rol Ind → GT F Ind → Prop}
  (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o)

theorem evalO_gIC (o : Ind) (e : ℕ → NF nf) (t : OT F) :
    evalO (gIC tr J hid) (gind hfix o) e t =
      evG (gIC tr J hid) (gind hfix) (instTG o (fun j => (e j).1) t) := by
  apply Subtype.ext
  rw [evG_gIC hid hfix]
  cases t with
  | z j => exact (e j).2.symm
  | f k => rfl

theorem holdsO_iff_instGC (o : Ind) (e : ℕ → NF nf) (a : OA F Con Rol) :
    holdsO (gIC tr J hid) (gind hfix o) e a ↔
      holdsG (gIC tr J hid) (gind hfix) (instG o (fun j => (e j).1) a) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact Iff.rfl
  · show (gIC tr J hid).conc B (evalO (gIC tr J hid) (gind hfix o) e t) ↔ _
    rw [evalO_gIC hid hfix]
    cases t <;> exact Iff.rfl
  · show (gIC tr J hid).role R (gind hfix o) (evalO (gIC tr J hid) (gind hfix o) e t) ↔ _
    rw [evalO_gIC hid hfix]
    cases t <;> exact Iff.rfl
  · show (gIC tr J hid).role R (evalO (gIC tr J hid) (gind hfix o) e t) (gind hfix o) ↔ _
    rw [evalO_gIC hid hfix]
    cases t <;> exact Iff.rfl

/-- A true body atom (no Skolem term) has a true canonical encoding over a
normal form. -/
theorem body_encC (hlow : IndLow tr) (o : Ind) (e : ℕ → NF nf) (a : OA F Con Rol)
    (hf : a.hasF = false) (h : holdsO (gIC tr J hid) (gind hfix o) e a) :
    ∃ q u, encC tr (instG o (fun j => (e j).1) a) = .p q u ∧ nf u = u ∧ J q u := by
  have hok := gaok_instG (F := F) (Con := Con) (Rol := Rol) o (fun j => (e j).1) a
  rw [holdsO_iff_instGC hid hfix, holdsG_iffC hid hfix _ hok] at h
  obtain ⟨q, u, h1, h2⟩ := encC_eq _ hok
  -- the encoded term is a normal form
  have hu : nf u = u := by
    rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
    · simp only [instG, encA, MA.p.injEq] at h1; rw [← h1.2]; exact hfix o
    · rcases t with j | k
      · simp only [instG, encA, MA.p.injEq] at h1; rw [← h1.2]; exact (e j).2
      · simp [OA.hasF, OA.term?] at hf
    · rcases t with j | k
      · simp only [instG, encA, MA.p.injEq] at h1; rw [← h1.2]; exact (e j).2
      · simp [OA.hasF, OA.term?] at hf
    · rcases t with j | k
      · simp only [instG] at h1
        rcases hej : (e j).1 with o' | ⟨k', o'⟩
        · rw [hej] at h1; simp only [encA, MA.p.injEq] at h1; rw [← h1.2]; exact hfix o
        · rw [hej] at h1; simp only [encA, MA.p.injEq] at h1; rw [← h1.2, ← hej]; exact (e j).2
      · simp [OA.hasF, OA.term?] at hf
  rw [h1] at h
  simp only [valC, hu] at h
  refine ⟨_, _, h2, ?_, h⟩
  rcases u with o' | ⟨k, o'⟩
  · obtain ⟨o'', ho''⟩ := cnG_ind (tr := tr) q o'
    rw [ho'']; exact hfix o''
  · rw [cnG_skolem]; exact hu

/-- **Every ontology clause holds at every individual element** of the
model, when the ground clauses are closed under Hyper at the individuals for
the canonical encoding and the bodies have no Skolem term. -/
theorem geq_hyperC (hlow : IndLow tr) {S : Finset (GEC F Con Rol Ind)} {O : List (OClauseE F Con Rol)}
    (hsat : ∀ c ∈ S, c.sat (valC (cnG tr) nf J))
    (hsupp : ∀ q u, nf u = u → J q u → SuppC (cnG tr) lr S nf J q u)
    (hhyp : HypClosedC tr lr O S) (hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false)
    (o : Ind) (oc : OClauseE F Con Rol) (hoc : oc ∈ O) (e : ℕ → NF nf)
    (hbody : ∀ a ∈ oc.body, holdsO (gIC tr J hid) (gind hfix o) e a) :
    (∃ a ∈ oc.head, holdsO (gIC tr J hid) (gind hfix o) e a) ∨
      (∃ q ∈ oc.heq, evalO (gIC tr J hid) (gind hfix o) e q.1 = evalO (gIC tr J hid) (gind hfix o) e q.2) ∨
      (∃ q ∈ oc.hne, evalO (gIC tr J hid) (gind hfix o) e q.1 ≠ evalO (gIC tr J hid) (gind hfix o) e q.2) := by
  classical
  set σ : ℕ → GT F Ind := fun j => (e j).1
  have hval : ∀ t t', evalO (gIC tr J hid) (gind hfix o) e t = evalO (gIC tr J hid) (gind hfix o) e t' ↔
      nf (instTG o σ t) = nf (instTG o σ t') := by
    intro t t'
    rw [evalO_gIC hid hfix, evalO_gIC hid hfix, Subtype.ext_iff, evG_gIC hid hfix, evG_gIC hid hfix]
  by_cases hne : ∃ q ∈ oc.hne, evalO (gIC tr J hid) (gind hfix o) e q.1 ≠ evalO (gIC tr J hid) (gind hfix o) e q.2
  · exact Or.inr (Or.inr hne)
  push Not at hne
  by_cases htr : ∃ q ∈ oc.heq, instTG o σ q.1 = instTG o σ q.2
  · obtain ⟨q, hq, hqe⟩ := htr
    exact Or.inr (Or.inl ⟨q, hq, (hval q.1 q.2).2 (by rw [hqe])⟩)
  push Not at htr
  have hpre : ∀ a ∈ oc.body, ∃ c, c ∈ S ∧
      StrictMaxR (EqPred.rk lr) c (encC tr (instG o σ a)) ∧ (∀ b ∈ c.neg, valC (cnG tr) nf J b) ∧
      ∀ b ∈ c.pos, b ≠ encC tr (instG o σ a) → ¬ valC (cnG tr) nf J b := by
    intro a ha
    obtain ⟨q, u, hm, hu, hJ⟩ := body_encC hid hfix hlow o e a (hbf oc hoc a ha) (hbody a ha)
    obtain ⟨c, hc, hsm, hn, hp⟩ := hsupp q u hu hJ
    refine ⟨c, hc, ?_, hn, ?_⟩
    · rw [hm]; exact hsm
    · rw [hm]; exact hp
  haveI : Nonempty (GEC F Con Rol Ind) := ⟨PClause.bot⟩
  choose! prem hpS hpM hpN hpP using hpre
  obtain ⟨d, hd, hdn, hdp⟩ := hhyp o oc hoc σ prem (fun a ha => ⟨hpS a ha, hpM a ha⟩) htr
  obtain ⟨x, hx, hxt⟩ := hsat d hd (by
    intro b hb
    rcases Finset.mem_union.1 (hdn hb) with h | h
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
      exact hpN a (List.mem_toFinset.1 ha) b hba
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      rw [val_eqAC]; exact (hval q.1 q.2).1 (hne q (List.mem_filter.1 hq).1))
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_erase] at hxa
      exact absurd hxt (hpP a (List.mem_toFinset.1 ha) x hxa.2 hxa.1)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      have hok := gaok_instG (F := F) (Con := Con) (Rol := Rol) o σ a
      exact Or.inl ⟨a, ha, (holdsO_iff_instGC hid hfix o e a).2
        ((holdsG_iffC hid hfix _ hok).2 ((valC_encC hfix _ hok hlow).1 hxt))⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact Or.inr (Or.inl ⟨q, hq, (hval q.1 q.2).2 ((val_eqAC _ _).1 hxt)⟩)

end Hyper

/-! ## The link to KM's state: one encoding per KM atom -/

variable (tr) in
/-- The canonical encoding of a KM atom. -/
def canonC : KA F Con Rol Ind → M F Con Rol Ind
  | .a x => encC tr x
  | .e s t => .e s t

variable (tr) in
/-- The encoding of a KM clause. -/
def encCl (kc : KC F Con Rol Ind) : GEC F Con Rol Ind :=
  ⟨kc.neg.image (canonC tr), kc.pos.image (canonC tr)⟩

variable (tr lr) in
/-- KM's order, read through the canonical encoding. -/
def IsMaxKC (c : KC F Con Rol Ind) (l : Bool × KA F Con Rol Ind) : Prop :=
  l ∈ mlitsK c ∧ ∀ l' ∈ mlitsK c, lr (l'.1, canonC tr l'.2) ≤ lr (l.1, canonC tr l.2)

variable (tr lr) in
/-- **KM's ground state is closed under its Eq rules** modulo subsumption,
for its order read through the canonical encoding. -/
structure KClosedC (KS : Finset (KC F Con Rol Ind)) : Prop where
  supP : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t u, IsMaxKC tr lr c₀ (true, .e s t) → IsMaxKC tr lr c (true, .e s u) →
    u ≠ t → SubsumedK (supPK tr c₀ c s t u) KS
  supN : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t u, IsMaxKC tr lr c₀ (true, .e s t) →
    IsMaxKC tr lr c (false, .e s u) → SubsumedK (supNK tr c₀ c s t u) KS
  fact : ∀ c ∈ KS, ∀ s t t', IsMaxKC tr lr c (true, .e s t) → KA.e s t' ∈ c.pos → t' ≠ t →
    SubsumedK (factK tr c s t t') KS
  supR : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t x, IsMaxKC tr lr c₀ (true, .e s t) → IsMaxKC tr lr c (true, .a x) →
    OnS s x → SubsumedK (supRK c₀ c s t x) KS

variable (tr) in
/-- KM's Hyper resolvent at the individual `o`. -/
def hypResK (o : Ind) (σ : ℕ → GT F Ind) (oc : OClauseE F Con Rol)
    (prem : OA F Con Rol → KC F Con Rol Ind) : KC F Con Rol Ind :=
  ⟨oc.body.toFinset.biUnion (fun a => (prem a).neg) ∪
      ((oc.hne.filter (fun q => instTG o σ q.1 ≠ instTG o σ q.2)).map
        (fun q => oriK tr (instTG o σ q.1) (instTG o σ q.2))).toFinset,
    oc.body.toFinset.biUnion (fun a => (prem a).pos.erase (.a (instG o σ a))) ∪
      (oc.head.map (fun a => KA.a (instG o σ a))).toFinset ∪
      (oc.heq.map (fun q => oriK tr (instTG o σ q.1) (instTG o σ q.2))).toFinset⟩

variable (tr lr) in
/-- **KM's ground state is closed under Hyper at every individual**, with
premises strictly maximal in KM's order (read through the canonical
encoding). -/
def KHypClosed (O : List (OClauseE F Con Rol)) (KS : Finset (KC F Con Rol Ind)) : Prop :=
  ∀ o, ∀ oc ∈ O, ∀ (σ : ℕ → GT F Ind) (prem : OA F Con Rol → KC F Con Rol Ind),
    (∀ a ∈ oc.body, prem a ∈ KS ∧
      StrictMaxR (fun y => EqPred.rk lr (canonC tr y)) (prem a) (.a (instG o σ a))) →
    (∀ p ∈ oc.heq, instTG o σ p.1 ≠ instTG o σ p.2) →
    SubsumedK (hypResK tr o σ oc prem) KS

/-! ### Injectivity of the canonical encoding -/

theorem dec_cnG (q : GP Con Rol Ind) (u : GT F Ind) :
    dec (.p (cnG tr q u).1 (cnG tr q u).2 : M F Con Rol Ind) = dec (.p q u) := by
  rcases u with o' | ⟨k, o'⟩
  · cases q with
    | c B => rfl
    | junk => rfl
    | out R o => simp only [cnG]; split_ifs <;> rfl
    | inn R o => simp only [cnG]; split_ifs <;> rfl
  · rw [cnG_skolem]

theorem dec_encC (x : GA F Con Rol Ind) (hx : GAOK x) : dec (encC tr x) = some x := by
  obtain ⟨q, u, h1, h2⟩ := encC_eq x hx
  rw [h2, dec_cnG, ← h1]
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · rfl
  · rcases u with o | ⟨k, o⟩
    · rfl
    · rcases v with o' | ⟨k', o'⟩
      · rfl
      · exact hx.elim

theorem encC_p (x : GA F Con Rol Ind) (hx : GAOK x) : ∃ q u, encC tr x = .p q u := by
  obtain ⟨q, u, -, h2⟩ := encC_eq x hx
  exact ⟨_, _, h2⟩

theorem mem_of_mlitsK {kc : KC F Con Rol Ind} {b : Bool} {y : KA F Con Rol Ind}
    (h : (b, y) ∈ mlitsK kc) : y ∈ kc.neg ∪ kc.pos := by
  simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at h
  rcases h with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
  · exact Finset.mem_union_right _ hx
  · exact Finset.mem_union_left _ hx

/-- Atoms of KM's ground context. -/
def KOK : KA F Con Rol Ind → Prop
  | .a x => GAOK x
  | .e _ _ => True

/-- Truth of a KM atom. -/
def holdsK {D : Type} (I : Interp F Con Rol D) (ind : Ind → D) : KA F Con Rol Ind → Prop
  | .a x => holdsG I ind x
  | .e s t => evG I ind s = evG I ind t

theorem kok_e (s t : GT F Ind) : KOK (Con := Con) (Rol := Rol) (KA.e s t) := trivial

theorem canonC_inj {x y : KA F Con Rol Ind} (hx : KOK x) (hy : KOK y)
    (h : canonC tr x = canonC tr y) : x = y := by
  rcases x with x | ⟨s, t⟩ <;> rcases y with y | ⟨s', t'⟩
  · have := (dec_encC (tr := tr) x hx).symm.trans ((congrArg dec h).trans (dec_encC y hy))
    rw [Option.some.injEq] at this; rw [this]
  · obtain ⟨q, u, hq⟩ := encC_p (tr := tr) x hx
    simp only [canonC, hq] at h; cases h
  · obtain ⟨q, u, hq⟩ := encC_p (tr := tr) y hy
    simp only [canonC, hq] at h; cases h
  · simp only [canonC, MA.e.injEq] at h; rw [h.1, h.2]

theorem canonC_e {x : KA F Con Rol Ind} (hx : KOK x) {s t : GT F Ind}
    (h : canonC tr x = .e s t) : x = .e s t :=
  canonC_inj hx trivial h

/-- Eq into the canonical encoding of an atom over a Skolem term lands in the
canonical encoding of the rewritten atom. -/
theorem encC_rw (hlow : IndLow tr) {x : GA F Con Rol Ind} (hx : GAOK x) {q : GP Con Rol Ind} {k : F}
    {o : Ind} (h : encC tr x = .p q (.f k o)) (t : GT F Ind) :
    encC tr (rwG (.f k o) t x) = .p (cnG tr q t).1 (cnG tr q t).2 ∧ OnS (.f k o) x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [encC, encA, cnG_c, MA.p.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [rwG, encC, encA, cnG_c, OnS]
  · rcases u with o₁ | ⟨k₁, o₁⟩ <;> rcases v with o' | ⟨k', o'⟩
    · obtain ⟨q', u', h1, h2⟩ := encC_eq (tr := tr) (GA.r R (.i o₁) (.i o') : GA F Con Rol Ind) trivial
      rw [h2] at h
      simp only [encA, MA.p.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨o'', ho''⟩ := cnG_ind (tr := tr) (GP.out R o₁ : GP Con Rol Ind) o'
      simp only [MA.p.injEq] at h
      rw [ho''] at h; cases h.2
    · simp only [encC, encA, cnG_skolem, MA.p.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases h2
      refine ⟨?_, Or.inr rfl⟩
      simp only [rwG, if_true, show (GT.i o₁ : GT F Ind) ≠ .f k o from fun h => (by cases h), if_false]
      rcases t with o'' | ⟨k'', o''⟩ <;> rfl
    · simp only [encC, encA, cnG_skolem, MA.p.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases h2
      refine ⟨?_, Or.inl rfl⟩
      simp only [rwG, if_true, show (GT.i o' : GT F Ind) ≠ .f k o from fun h => (by cases h), if_false]
      rcases t with o'' | ⟨k'', o''⟩
      · show MA.p (cnG tr (.out R o'') (.i o')).1 (cnG tr (.out R o'') (.i o')).2 = _
        rw [cnG_swap]
      · rfl
    · exact hx.elim

/-! ### The encoded state is closed -/

section Closed

variable {KS : Finset (KC F Con Rol Ind)}

theorem mem_encCl_pos {kc : KC F Con Rol Ind} {m : M F Con Rol Ind} :
    m ∈ (encCl tr kc).pos ↔ ∃ x ∈ kc.pos, canonC tr x = m := Finset.mem_image

theorem mem_encCl_neg {kc : KC F Con Rol Ind} {m : M F Con Rol Ind} :
    m ∈ (encCl tr kc).neg ↔ ∃ x ∈ kc.neg, canonC tr x = m := Finset.mem_image

/-- All atoms of a clause are of the ground context. -/
def ClOK (kc : KC F Con Rol Ind) : Prop := ∀ x ∈ kc.neg ∪ kc.pos, KOK x

theorem clOK_of (hsh : KShape tr KS) {kc : KC F Con Rol Ind} (hk : kc ∈ KS) : ClOK kc := by
  intro x hx
  rcases x with x | ⟨s, t⟩
  · exact hsh.ok kc hk x hx
  · trivial

/-- A maximum of the encoding is KM's maximum. -/
theorem isMax_enc {kc : KC F Con Rol Ind} {b : Bool} {m : M F Con Rol Ind}
    (h : EqPred.IsMax lr (encCl tr kc) (b, m)) :
    ∃ y, canonC tr y = m ∧ IsMaxKC tr lr kc (b, y) := by
  have hm := h.1
  rw [mem_mlits] at hm
  have key : ∀ l' ∈ mlitsK kc, lr (l'.1, canonC tr l'.2) ≤ lr (b, m) := by
    intro l' hl'
    rcases l' with ⟨b', x⟩
    simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hl'
    rcases hl' with ⟨x', hx', rfl, rfl⟩ | ⟨x', hx', rfl, rfl⟩
    · exact h.2 _ (mem_mlits.2 (Or.inl ⟨rfl, mem_encCl_pos.2 ⟨x', hx', rfl⟩⟩))
    · exact h.2 _ (mem_mlits.2 (Or.inr ⟨rfl, mem_encCl_neg.2 ⟨x', hx', rfl⟩⟩))
  rcases hm with ⟨hb, hm⟩ | ⟨hb, hm⟩ <;> simp only at hb <;> subst hb
  · obtain ⟨y, hy, rfl⟩ := mem_encCl_pos.1 hm
    exact ⟨y, rfl, by simp [mlitsK, hy], key⟩
  · obtain ⟨y, hy, rfl⟩ := mem_encCl_neg.1 hm
    exact ⟨y, rfl, by simp [mlitsK, hy], key⟩

/-- The KM conclusion's encoding lies in the encoded conclusion. -/
theorem sub_encCl (hsh : KShape tr KS) {d : KC F Con Rol Ind} (hd : d ∈ KS) {R : GEC F Con Rol Ind}
    {kR : KC F Con Rol Ind} (hdn : d.neg ⊆ kR.neg) (hdp : d.pos ⊆ kR.pos)
    (hn : ∀ x ∈ kR.neg, KOK x → x ∈ d.neg → canonC tr x ∈ R.neg)
    (hp : ∀ x ∈ kR.pos, KOK x → x ∈ d.pos → canonC tr x ∈ R.pos) :
    EqPred.Subsumed R (KS.image (encCl tr)) := by
  refine ⟨encCl tr d, Finset.mem_image_of_mem _ hd, fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_encCl_neg.1 hm
    exact hn x (hdn hx) (clOK_of hsh hd x (Finset.mem_union_left _ hx)) hx
  · obtain ⟨x, hx, rfl⟩ := mem_encCl_pos.1 hm
    exact hp x (hdp hx) (clOK_of hsh hd x (Finset.mem_union_right _ hx)) hx

theorem erase_enc {kc : KC F Con Rol Ind} (hok : ClOK kc) {x y : KA F Con Rol Ind}
    (hy : KOK y) (hx : x ∈ kc.pos.erase y) : canonC tr x ∈ (encCl tr kc).pos.erase (canonC tr y) := by
  obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
  exact Finset.mem_erase.2 ⟨fun h => hne (canonC_inj (hok x (Finset.mem_union_right _ hx)) hy h),
    mem_encCl_pos.2 ⟨x, hx, rfl⟩⟩

theorem skolem_of_posC (hsh : KShape tr KS) {kc : KC F Con Rol Ind} (hk : kc ∈ KS) {s t : GT F Ind}
    (h : KA.e s t ∈ kc.pos) : ∃ k o, s = .f k o := by
  rcases s with o | ⟨k, o⟩
  · exact absurd h (hsh.noind kc hk o t)
  · exact ⟨k, o, rfl⟩

variable (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr)

include hlow in
/-- **The encoding of KM's closed ground state is closed under `EqPredC`'s
rules.** -/
theorem encClosedC (hK : KClosedC tr lr KS) (hsh : KShape tr KS) :
    ClosedC (cnG tr) tr lr (KS.image (encCl tr)) := by
  classical
  have dE : ∀ mc ∈ KS.image (encCl tr), ∀ b s t, EqPred.IsMax lr mc (b, .e s t) →
      ∃ kc ∈ KS, mc = encCl tr kc ∧ IsMaxKC tr lr kc (b, .e s t) := by
    intro mc hmc b s t hM
    obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hmc
    obtain ⟨y, hy, hMK⟩ := isMax_enc hM
    have hyok : KOK y := by
      rcases y with y | ⟨a, c⟩
      · exact hsh.ok kc hk y (mem_of_mlitsK hMK.1)
      · trivial
    rw [canonC_e hyok hy] at hMK
    exact ⟨kc, hk, rfl, hMK⟩
  have encE : ∀ s t : GT F Ind, canonC tr (KA.e s t : KA F Con Rol Ind) = .e s t := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Eq into an equation
    intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨k₀, hk₀, rfl, hK₀⟩ := dE c₀ h₀ true s t hM₀
    obtain ⟨kc, hk, rfl, hKc⟩ := dE c h true s u hM
    obtain ⟨d, hd, hdn, hdp⟩ := hK.supP k₀ hk₀ kc hk s t u hK₀ hKc hne
    refine sub_encCl hsh hd hdn hdp (fun x hx _ _ => ?_) (fun x hx hxok _ => ?_)
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (mem_encCl_neg.2 ⟨x, hx, rfl⟩)
      · exact Finset.mem_union_right _ (mem_encCl_neg.2 ⟨x, hx, rfl⟩)
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (erase_enc (clOK_of hsh hk₀) (kok_e _ _) hx)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (erase_enc (clOK_of hsh hk) (kok_e _ _) hx))
  · -- Eq into an inequation
    intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨k₀, hk₀, rfl, hK₀⟩ := dE c₀ h₀ true s t hM₀
    obtain ⟨kc, hk, rfl, hKc⟩ := dE c h false s u hM
    obtain ⟨d, hd, hdn, hdp⟩ := hK.supN k₀ hk₀ kc hk s t u hK₀ hKc
    refine sub_encCl hsh hd hdn hdp (fun x hx hxok _ => ?_) (fun x hx _ _ => ?_)
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (mem_encCl_neg.2 ⟨x, hx, rfl⟩)
      · refine Finset.mem_union_right _ ?_
        have hne' : ∀ x ∈ kc.neg.erase (.e s u), canonC tr x ∈ (encCl tr kc).neg.erase (.e s u) := by
          intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
          exact Finset.mem_erase.2 ⟨fun h => h1 (canonC_e (clOK_of hsh hk x
            (Finset.mem_union_left _ h2)) h), mem_encCl_neg.2 ⟨x, h2, rfl⟩⟩
        by_cases hut : u = t
        · rw [if_pos hut] at hx ⊢; exact hne' x hx
        · rw [if_neg hut] at hx ⊢
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hne' x hx)
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (erase_enc (clOK_of hsh hk₀) (kok_e _ _) hx)
      · exact Finset.mem_union_right _ (mem_encCl_pos.2 ⟨x, hx, rfl⟩)
  · -- Factor
    intro c h s t t' hM ht' hne
    obtain ⟨kc, hk, rfl, hKc⟩ := dE c h true s t hM
    have hke' : KA.e s t' ∈ kc.pos := by
      obtain ⟨y, hy, hye⟩ := mem_encCl_pos.1 ht'
      rw [← canonC_e (clOK_of hsh hk y (Finset.mem_union_right _ hy)) hye]; exact hy
    obtain ⟨d, hd, hdn, hdp⟩ := hK.fact kc hk s t t' hKc hke' hne
    refine sub_encCl hsh hd hdn hdp (fun x hx _ _ => ?_) (fun x hx _ _ => ?_)
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_encCl_neg.2 ⟨x, hx, rfl⟩)
    · exact erase_enc (clOK_of hsh hk) (kok_e _ _) hx
  · -- Eq into a predicate atom
    intro c₀ h₀ c h s t q hM₀ hM
    obtain ⟨k₀, hk₀, rfl, hK₀⟩ := dE c₀ h₀ true s t hM₀
    obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨y, hy, hKc⟩ := isMax_enc hM
    have he₀ : KA.e s t ∈ k₀.pos := by
      have := hK₀.1; simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at this
      rcases this with ⟨x, hx, -, rfl⟩ | ⟨x, hx, h, -⟩
      · exact hx
      · cases h
    obtain ⟨k, o, rfl⟩ := skolem_of_posC hsh hk₀ he₀
    have hyin : y ∈ kc.pos := by
      have := hKc.1; simp only [mlitsK, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at this
      rcases this with ⟨x, hx, -, rfl⟩ | ⟨x, hx, h, -⟩
      · exact hx
      · cases h
    rcases y with x | ⟨a, b⟩
    swap
    · simp [canonC] at hy
    have hxok : GAOK x := hsh.ok kc hk x (Finset.mem_union_right _ hyin)
    obtain ⟨hrw, hon⟩ := encC_rw hlow hxok hy t
    obtain ⟨d, hd, hdn, hdp⟩ := hK.supR k₀ hk₀ kc hk _ t x hK₀ hKc hon
    refine sub_encCl hsh hd hdn hdp (fun z hz _ _ => ?_) (fun z hz hzok _ => ?_)
    · rcases Finset.mem_union.1 hz with hz | hz
      · exact Finset.mem_union_left _ (mem_encCl_neg.2 ⟨z, hz, rfl⟩)
      · exact Finset.mem_union_right _ (mem_encCl_neg.2 ⟨z, hz, rfl⟩)
    · rcases Finset.mem_union.1 hz with hz | hz
      · exact Finset.mem_union_left _ (erase_enc (clOK_of hsh hk₀) (kok_e _ _) hz)
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · refine Finset.mem_union_right _ ?_
          show canonC tr (.a (rwG (.f k o) t x)) ∈ _
          simp only [canonC, hrw]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
          have := erase_enc (tr := tr) (clOK_of hsh hk) (show KOK (KA.a x) from hxok) hz
          rwa [show canonC tr (KA.a x) = .p q (.f k o) from hy] at this

include hlow in
/-- Every atom of the encoding is canonical. -/
theorem can_encCl (hsh : KShape tr KS) : ∀ c ∈ KS.image (encCl tr), ∀ a ∈ c.neg ∪ c.pos,
    Can (cnG tr) a := by
  intro c hc a ha
  obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
  have : ∃ x ∈ kc.neg ∪ kc.pos, canonC tr x = a := by
    rcases Finset.mem_union.1 ha with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_encCl_neg.1 h; exact ⟨x, Finset.mem_union_left _ hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_encCl_pos.1 h; exact ⟨x, Finset.mem_union_right _ hx, rfl⟩
  obtain ⟨x, hx, rfl⟩ := this
  rcases x with x | ⟨s, t⟩
  · exact can_encC hlow x (hsh.ok kc hk x hx)
  · trivial

include hord hlow in
/-- **`ground_eq_modelC` for KM's ground state**: the encoding of a closed KM
ground state of the right shape has the merged model, every individual
fixed. -/
theorem km_ground_eq_modelC [Fintype F] [Fintype Ind] (hK : KClosedC tr lr KS) (hsh : KShape tr KS) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧ (∀ o, nf (.i o) = .i o) ∧
      (∀ c ∈ KS.image (encCl tr), c.sat (valC (cnG tr) nf J)) ∧
      (∀ q u, nf u = u → J q u → SuppC (cnG tr) lr (KS.image (encCl tr)) nf J q u) ∧
      (∀ u, nf u ≠ u → ∃ c ∈ KS.image (encCl tr), ∃ t, MA.e u t ∈ c.pos) := by
  classical
  refine ground_eq_modelC hord hlow (fun c hc a b hab => ?_) (fun c hc q u hq => ?_)
    (encClosedC hlow hK hsh) (can_encCl hlow hsh) (fun hb => ?_) (fun c hc o t ht => ?_)
  · obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
    rcases Finset.mem_union.1 hab with h | h
    · obtain ⟨x, hx, hxe⟩ := mem_encCl_neg.1 h
      rw [canonC_e (clOK_of hsh hk x (Finset.mem_union_left _ hx)) hxe] at hx
      exact hsh.orient kc hk a b (Finset.mem_union_left _ hx)
    · obtain ⟨x, hx, hxe⟩ := mem_encCl_pos.1 h
      rw [canonC_e (clOK_of hsh hk x (Finset.mem_union_right _ hx)) hxe] at hx
      exact hsh.orient kc hk a b (Finset.mem_union_right _ hx)
  · obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨x, hx, hxe⟩ := mem_encCl_neg.1 hq
    rcases x with x | ⟨s, t⟩
    · exact hsh.nopred kc hk x hx
    · cases hxe
  · obtain ⟨kc, hk, hkb⟩ := Finset.mem_image.1 hb
    apply hsh.nobot
    have h1 : kc.neg = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have : canonC tr x ∈ (PClause.bot : GEC F Con Rol Ind).neg := by
        rw [← hkb]; exact mem_encCl_neg.2 ⟨x, hx, rfl⟩
      simp [PClause.bot] at this
    have h2 : kc.pos = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have : canonC tr x ∈ (PClause.bot : GEC F Con Rol Ind).pos := by
        rw [← hkb]; exact mem_encCl_pos.2 ⟨x, hx, rfl⟩
      simp [PClause.bot] at this
    have : kc = PClause.bot := by cases kc; simp_all [PClause.bot]
    exact this ▸ hk
  · obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨x, hx, hxe⟩ := mem_encCl_pos.1 ht
    rw [canonC_e (clOK_of hsh hk x (Finset.mem_union_right _ hx)) hxe] at hx
    exact hsh.noind kc hk o t hx

/-- **KM's Hyper closure gives Hyper closure of the encoding.** -/
theorem km_hypClosed (hsh : KShape tr KS) {O : List (OClauseE F Con Rol)} (hH : KHypClosed tr lr O KS) :
    HypClosedC tr lr O (KS.image (encCl tr)) := by
  classical
  intro o oc hoc σ prem hpre htr
  have hkp : ∀ a ∈ oc.body, ∃ kp ∈ KS, encCl tr kp = prem a := fun a ha =>
    Finset.mem_image.1 (hpre a ha).1
  haveI : Nonempty (KC F Con Rol Ind) := ⟨PClause.bot⟩
  choose! kp hkpS hkpE using hkp
  have hinst : ∀ a, KOK (KA.a (instG o σ a) : KA F Con Rol Ind) := fun a =>
    gaok_instG (F := F) (Con := Con) (Rol := Rol) o σ a
  have hsm : ∀ a ∈ oc.body, StrictMaxR (fun y => EqPred.rk lr (canonC tr y)) (kp a) (.a (instG o σ a)) := by
    intro a ha
    have h := (hpre a ha).2
    rw [← hkpE a ha] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hok := clOK_of hsh (hkpS a ha)
    refine ⟨?_, fun hn => h2 (mem_encCl_neg.2 ⟨_, hn, rfl⟩), fun y hy hne => ?_⟩
    · obtain ⟨x, hx, hxe⟩ := mem_encCl_pos.1 h1
      rw [canonC_inj (hok x (Finset.mem_union_right _ hx)) (hinst a) (show canonC tr x = canonC tr (.a _) from hxe)] at hx
      exact hx
    · have hy' : y ∈ (kp a).neg ∪ (kp a).pos := Finset.mem_union.2 (mem_lits.1 hy)
      refine h3 (canonC tr y) ?_ (fun h => hne (canonC_inj (hok y hy') (hinst a) h))
      rcases mem_lits.1 hy with h | h
      · exact mem_lits.2 (Or.inl (mem_encCl_neg.2 ⟨y, h, rfl⟩))
      · exact mem_lits.2 (Or.inr (mem_encCl_pos.2 ⟨y, h, rfl⟩))
  obtain ⟨d, hd, hdn, hdp⟩ := hH o oc hoc σ kp (fun a ha => ⟨hkpS a ha, hsm a ha⟩) htr
  refine sub_encCl hsh hd hdn hdp (fun x hx _ _ => ?_) (fun x hx hxok _ => ?_)
  · rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩)
      rw [← hkpE a (List.mem_toFinset.1 ha)]; exact mem_encCl_neg.2 ⟨x, hxa, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩))
  · rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩))
        rw [← hkpE a (List.mem_toFinset.1 ha)]
        exact erase_enc (clOK_of hsh (hkpS a (List.mem_toFinset.1 ha))) (hinst a) hxa
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩))

include hord hlow in
/-- **KM's closed ground state: the merged model, and every ontology clause
(body without Skolem terms) holds at every individual.** -/
theorem km_geq_hyper [Fintype F] [Fintype Ind] {O : List (OClauseE F Con Rol)}
    (hK : KClosedC tr lr KS) (hH : KHypClosed tr lr O KS) (hsh : KShape tr KS)
    (hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GP Con Rol Ind → GT F Ind → Prop)
      (hid : ∀ u, nf (nf u) = nf u) (hfix : ∀ o, nf (.i o) = .i o),
      (∀ kc ∈ KS, (∀ x ∈ kc.neg, holdsK (gIC tr J hid) (gind hfix) x) →
        ∃ x ∈ kc.pos, holdsK (gIC tr J hid) (gind hfix) x) ∧
      ∀ o, ∀ oc ∈ O, ∀ e : ℕ → NF nf, (∀ a ∈ oc.body, holdsO (gIC tr J hid) (gind hfix o) e a) →
        (∃ a ∈ oc.head, holdsO (gIC tr J hid) (gind hfix o) e a) ∨
        (∃ q ∈ oc.heq, evalO (gIC tr J hid) (gind hfix o) e q.1 = evalO (gIC tr J hid) (gind hfix o) e q.2) ∨
        (∃ q ∈ oc.hne, evalO (gIC tr J hid) (gind hfix o) e q.1 ≠ evalO (gIC tr J hid) (gind hfix o) e q.2) := by
  obtain ⟨nf, J, hid, -, hfix, hsat, hsupp, -⟩ := km_ground_eq_modelC hord hlow hK hsh
  have hx : ∀ x : KA F Con Rol Ind, KOK x →
      (holdsK (gIC tr J hid) (gind hfix) x ↔ valC (cnG tr) nf J (canonC tr x)) := by
    intro x hok
    rcases x with x | ⟨s, t⟩
    · show holdsG _ _ x ↔ _
      rw [holdsG_iffC hid hfix x hok]
      exact (valC_encC hfix x hok hlow).symm
    · show evG _ _ s = evG _ _ t ↔ nf s = nf t
      rw [Subtype.ext_iff, evG_gIC hid hfix, evG_gIC hid hfix]
  refine ⟨nf, J, hid, hfix, fun kc hk hneg => ?_, fun o oc hoc e hbody =>
    geq_hyperC hid hfix hlow hsat hsupp (km_hypClosed hsh hH) hbf o oc hoc e hbody⟩
  have hok := clOK_of hsh hk
  obtain ⟨m, hm, hmt⟩ := hsat (encCl tr kc) (Finset.mem_image_of_mem _ hk) (fun m hm => by
    obtain ⟨x, hx', rfl⟩ := mem_encCl_neg.1 hm
    exact (hx x (hok x (Finset.mem_union_left _ hx'))).1 (hneg x hx'))
  obtain ⟨x, hx', rfl⟩ := mem_encCl_pos.1 hm
  exact ⟨x, hx', (hx x (hok x (Finset.mem_union_right _ hx'))).2 hmt⟩

end Closed

end ContextCalculus.CBAlg.GroundEqC
