import ContextCalculus.CBAlg.FrontPos

/-!
# The readout convention from the query context's rank

`posRun_entails_iff` and `km_posnom_entails` take KM's readout convention
`hB` as a hypothesis: a clause of the query context with `B(x)` maximal has
`B(x)` as its only head atom and its body in the core.  `hB_of_least` gave
the head part from `B(x)` lying below every other head atom; the body part
stayed open, and it is not a property of every clause: a clause
`A(x) ∧ G(o) → B(x)` with a ground body atom can lie in the query context
(Hyper with a copied ground premise; probes
`tools/cb_differential/readout_probes/rb1`–`rb8`).

What the readout needs is weaker: only the clause that **produces** `B(x)` in
the query context's candidate model must have that form.  The query context
has no interface, so its valuation is the Bachmair–Ganzinger candidate model
`ItrueOver rk SQ ⊥ J0` (`root_suppQ`).  A productive clause has `B(x)`
strictly maximal in the rank over all its literals; if every atom of smaller
rank than `B(x)` is the query atom `A(x)` (KM's readout order: the core
lowest, then the queried atom), its body lies in `{A(x)}` and its other head
atoms are false atoms of smaller rank, i.e. none.

* **`readout_of_rank`**: `B(x)` true in the candidate model gives a clause
  `A(x) → B(x)` or `→ B(x)` of the query context.
* **`posnom_entails_iff_rank`**, **`posRun_entails_iff_rank`**,
  **`km_posnom_entails_rank`**: the two-way readouts with `hB` replaced by
  the rank condition and the query element's valuation being the candidate
  model of its clauses.
-/

namespace ContextCalculus.CBAlg.ReadoutK

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundSk ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.EngineLoop
  ContextCalculus.CBAlg.SoundB ContextCalculus.CBAlg.PredK ContextCalculus.CBAlg.GroundReal

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

/-- **The readout clause from the rank.**  In the candidate model of a
context without interface, a true atom `B` all of whose rank-predecessors
are the true core atom `Q` is produced by a clause `Q → B` or `→ B`. -/
theorem readout_of_rank (rk : α → ℕ) (SQ : Finset (PClause α)) (J0 : α → Prop) {Q B : α}
    (hrk : ∀ b, rk b < rk B → b = Q)
    (hQ : ItrueOver rk SQ (fun _ => False) J0 Q)
    (hB : ItrueOver rk SQ (fun _ => False) J0 B) :
    ∃ c ∈ SQ, c.neg ⊆ {Q} ∧ c.pos ⊆ {B} := by
  rw [ItrueOver_def] at hB
  rcases hB with ⟨h, _⟩ | ⟨_, c, hc, hsm, -, hpos⟩
  · exact h.elim
  refine ⟨c, hc, fun b hb => ?_, fun b hb => ?_⟩
  · have hbB : b ≠ B := by rintro rfl; exact hsm.2.1 hb
    exact Finset.mem_singleton.2 (hrk b (hsm.2.2 b (mem_lits.2 (Or.inl hb)) hbB))
  · by_contra hne
    have hbB : b ≠ B := fun h => hne (Finset.mem_singleton.2 h)
    have hbQ := hrk b (hsm.2.2 b (mem_lits.2 (Or.inr hb)) hbB)
    subst hbQ
    exact hpos _ hb hbB hQ

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]
variable {O : List (OClause F Con Rol)} {nom : Ind → Con}

/-- **The two-way readout with the rank in place of `hB`.** -/
theorem posnom_entails_iff_rank {E : Type} {r : Real F Con Rol Ind E}
    {VB : E → XB F Con Rol Ind → Prop} (hVr : ∀ e a, r.V e a ↔ VB e (.a a)) {e0 : E}
    {Q B : Con} {SQ : Finset (PClause (XB F Con Rol Ind))}
    (hsound : ∀ c ∈ SQ, ValidB O nom {.a (.l (.cx Q))} c)
    (hfull : Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc Q e0)
    (rk : XB F Con Rol Ind → ℕ) (J0 : XB F Con Rol Ind → Prop)
    (hV0 : VB e0 = ItrueOver rk SQ (fun _ => False) J0)
    (hrk : ∀ b, rk b < rk (.a (.l (.cx B))) → b = .a (.l (.cx Q))) :
    (∃ c ∈ SQ, c.neg ⊆ {.a (.l (.cx Q))} ∧ c.pos ⊆ {.a (.l (.cx B))}) ↔
      EntailsNom O nom Q B := by
  constructor
  · rintro ⟨c, hc, hn, hp⟩
    exact entailsNom_of_validB (hsound c hc) hn hp
  · intro hE
    have hVB : VB e0 (.a (.l (.cx B))) := by
      by_contra hnb
      exact (posnom_readout hVr hfull hnb).1 hE
    have hVQ : VB e0 (.a (.l (.cx Q))) := (hVr e0 _).1 hfull.2.2.2
    rw [hV0] at hVB hVQ
    exact readout_of_rank rk SQ J0 hrk hVQ hVB

/-- **The two-way readout from a bundled run state, rank form**: no `hB`;
the query element's valuation is the candidate model of the query context
and `B(x)` is the next atom above the query atom in its rank. -/
theorem posRun_entails_iff_rank {E : Type} (hO : ∀ oc ∈ O, RShape oc)
    {R : PosRun F Con Rol Ind E} (h : PosRunOK O nom R) {e0 : E} {Q B : Con}
    (hQ : R.VB e0 (.a (.l (.cx Q))))
    (hsound : ∀ c ∈ R.SE e0, ValidB O nom {.a (.l (.cx Q))} c)
    (rk : XB F Con Rol Ind → ℕ) (J0 : XB F Con Rol Ind → Prop)
    (hV0 : R.VB e0 = ItrueOver rk (R.SE e0) (fun _ => False) J0)
    (hrk : ∀ b, rk b < rk (.a (.l (.cx B))) → b = .a (.l (.cx Q))) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx Q))} ∧ c.pos ⊆ {.a (.l (.cx B))}) ↔
      EntailsNom O nom Q B :=
  posnom_entails_iff_rank h.hVr hsound (posRun_model hO h hQ) rk J0 hV0 hrk

section Src

open ContextCalculus.CBAlg.Front ContextCalculus.CBAlg.FrontPos

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
  (intro : Concept CN RN → Bool) {O : List (Axiom CN RN)} {rs : List RN} {nom : Ind → CN}

/-- **The positive-nominal route, subsumption, rank form**: `km_posnom_entails`
without the readout convention `hB`. -/
theorem km_posnom_entails_rank (hcov : Covers O rs) (hneg : NegCover intro O) {A B : CN}
    {E : Type} {R : PosRun (FSym CN RN) (CSym CN RN) (RSym RN) Ind E}
    (h : PosRunOK (Front.tr intro O rs) (nomC nom) R) {e0 : E}
    (hQ : R.VB e0 (.a (.l (.cx (.inl A)))))
    (hsound : ∀ c ∈ R.SE e0, ValidB (Front.tr intro O rs) (nomC nom) {.a (.l (.cx (.inl A)))} c)
    (rk : XB (FSym CN RN) (CSym CN RN) (RSym RN) Ind → ℕ)
    (J0 : XB (FSym CN RN) (CSym CN RN) (RSym RN) Ind → Prop)
    (hV0 : R.VB e0 = ItrueOver rk (R.SE e0) (fun _ => False) J0)
    (hrk : ∀ b, rk b < rk (.a (.l (.cx (.inl B)))) → b = .a (.l (.cx (.inl A)))) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx (.inl A)))} ∧ c.pos ⊆ {.a (.l (.cx (.inl B)))}) ↔
      SEntailsP nom O A B :=
  (posRun_entails_iff_rank (tr_rshape intro O rs) h hQ hsound rk J0 hV0 hrk).trans
    (pos_entails_iff intro hcov hneg A B).symm

end Src

end ContextCalculus.CBAlg.ReadoutK
