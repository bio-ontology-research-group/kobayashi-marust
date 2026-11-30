import ContextCalculus.CBAlg.GroundEqN
import ContextCalculus.CBAlg.GroundEqJust

/-!
# H5 (d): locality of the merged model

`GroundEqJust.jinv_prod` read in the merged candidate model of
`GroundEqN.model_n` (valuation `valK nf J`, individuals compared by their
normal forms):

* **`loc_suppN`**: a true atom over normal forms with a productive clause is
  local up to the model's merges (a role atom between `a` and `f_k(o)` has
  `nf a = nf o`);
* **`loc_prodE`**: so is the productive equation of a reducible term;
* **`owner_nf`**: the normal form of a Skolem term `f_k(o)`, when it is a
  Skolem term `f_j(o')`, has an owner merged with `o`
  (`nf (.i o) = nf (.i o')`): the Skolem terms of one class hang below one
  merged individual;
* **`role_rep`**: a true role atom between a representative `a` and an
  irreducible `f_k(o)` (with a productive clause) has `nf (.i o) = .i a`.

These replace `GroundEqModel.KLocal` for the joined model with merged
individuals.
-/

namespace ContextCalculus.CBAlg.GroundEqNLoc

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM GroundEqN GroundEqMerge GroundEqJust

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

variable {tr : GT F Ind → ℕ} {lk : Bool × KA F Con Rol Ind → ℕ} {KS : Finset (KC F Con Rol Ind)}
  {nf : GT F Ind → GT F Ind} {J : GA F Con Rol Ind → Prop}
  (hJ : JInv tr KS) (hsat : ∀ c ∈ KS, c.sat (valK nf J))

include hJ hsat in
/-- **A productive atom is local up to the model's merges.** -/
theorem loc_suppN {x : GA F Con Rol Ind} (hs : SuppN lk KS nf J x) :
    LocK3 (fun a b => nf (.i a) = nf (.i b)) (.a x) := by
  obtain ⟨c, hc, hsm, hn, hp⟩ := hs
  exact jinv_prod (g := fun a => nf (.i a)) hJ hsat (fun a b h => h) hc hsm.1 hn hp

include hJ hsat in
/-- **The productive equation of a reducible term is local.** -/
theorem loc_prodE {w : GT F Ind} (hp : ProdE tr lk KS nf J w) :
    ∃ t, tr t < tr w ∧ nf t = nf w ∧ LocE3 (fun a b => nf (.i a) = nf (.i b)) w t := by
  obtain ⟨c, hc, t, hM, ht, hnf, hn, hpos⟩ := hp
  have hz : KA.e w t ∈ c.pos := by
    have := (mem_mlitsK.1 hM.1)
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · simp at h
  exact ⟨t, ht, hnf, jinv_prod (g := fun a => nf (.i a)) hJ hsat (fun a b h => h) hc hz hn hpos⟩

include hJ hsat in
/-- **The owner of a Skolem term's normal form is merged with its owner.** -/
theorem owner_nf (hlow : IndLow tr) (hdec : ∀ u, tr (nf u) ≤ tr u)
    (hprod : ∀ w, nf w ≠ w → ProdE tr lk KS nf J w) :
    ∀ (k : F) (o : Ind) (k' : F) (o' : Ind), nf (.f k o) = .f k' o' → nf (.i o) = nf (.i o') := by
  have key : ∀ n, ∀ (k : F) (o : Ind) (k' : F) (o' : Ind), tr (.f k o) < n →
      nf (.f k o) = .f k' o' → nf (.i o) = nf (.i o') := by
    intro n
    induction n with
    | zero => intro k o k' o' h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro k o k' o' hlt heq
      by_cases hirr : nf (.f k o) = .f k o
      · rw [hirr] at heq; cases heq; rfl
      obtain ⟨t, ht, hnf, hloc⟩ := loc_prodE hJ hsat (hprod _ hirr)
      rcases t with a | ⟨j, p⟩
      · exfalso
        obtain ⟨a', ha'⟩ := ind_of_le hlow (hdec (.i a))
        rw [← hnf, ha'] at heq
        cases heq
      · have h1 : nf (.i o) = nf (.i p) := hloc
        have h2 := ih j p k' o' (by omega) (by rw [hnf]; exact heq)
        exact h1.trans h2
  intro k o k' o' h
  exact key _ k o k' o' (Nat.lt_succ_self _) h

include hJ hsat in
/-- **A true role atom between a representative and an irreducible Skolem
term joins the representative and the owner.** -/
theorem role_rep {R : Rol} {a o : Ind} {k : F} (ha : nf (.i a) = .i a)
    (hs : SuppN lk KS nf J (.r R (.i a) (.f k o))) : nf (.i o) = .i a := by
  have := loc_suppN hJ hsat hs
  exact (this.symm.trans ha)

include hJ hsat in
theorem role_rep' {R : Rol} {a o : Ind} {k : F} (ha : nf (.i a) = .i a)
    (hs : SuppN lk KS nf J (.r R (.f k o) (.i a))) : nf (.i o) = .i a := by
  have := loc_suppN hJ hsat hs
  exact (this.trans ha)

end ContextCalculus.CBAlg.GroundEqNLoc
