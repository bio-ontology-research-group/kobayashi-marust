import ContextCalculus.CBAlg.GroundRules

/-!
# The root side of ground agreement (plan step R2, item 1)

`GroundAgree.ground_forest` makes every element read the ground atoms `B(o)`
as the root does.  What it leaves open is the root side: the ground context's
own (ground) clauses must hold in the ground model `G` that the root decides,
so that the individuals can carry `G`.

The paper (arXiv:1805.01396, proof-completeness.tex, Lemma 12) copies every
ground clause of the ground context into the query context (r-Pred with
`n = 0`), so the query model satisfies all of them.  KM delivers less
(engine.rs, the r-Pred scan of a ground sender):

* the **announcement guard**: a clause goes to a receiver `u` only if `u`
  announced every individual it mentions (an edge `(u, o)` per individual);
* the **discharge condition**: every body atom of the clause must be in the
  pushed set of one of `u`'s edges, i.e. `u` itself offered the hypothesis.

This module lifts the exchange projection argument
(`Exchange.based_model_correct`, docs/NOMINALS-CB.md section 9) to this
setting.

* `Ann A inds`: the announced interface (ground atoms over announced
  individuals); `ann_down`: under R2 (calc.rs `pred_lteq`: a ground atom lies
  below another only if its individuals are among the other's) it is
  downward closed.
* `KMDeliver`: the guard and the discharge condition as a delivery property.
  `PushOK`: every announced ground atom true in the receiver's model that
  occurs in the body of a ground clause was pushed by the receiver.
* `JoinCl`: closure of the ground clauses under Join cases 1 and 2 (engine.rs
  `join_with_evidence`: a ground body atom resolved against a clause with it
  maximal in the head); `closedMaximal_of_join`.
* **`root_ground_rank`**, **`root_ground`**: under these, the candidate model
  of the ground clauses over the receiver's values on the announced interface
  satisfies every ground clause and agrees with the receiver there.
  `root_ground_paper`: the paper's delivery (no discharge) needs no `PushOK`.
* `rootV`, **`rootV_good`**: the root valuation with its ground atoms replaced
  by `G` satisfies the root's clauses with supports, when those clauses
  mention announced individuals only (the guard's locality).
* **`root_ground_forest`**: with `ground_forest`, every element of a tree with
  one query root reads `G` and `G` satisfies the ground clauses.
* `nv_push_needed`: `PushOK` cannot be dropped: a receiver that makes `C(o)`
  true without pushing it never receives `C(o) → ⊥`, and no model of the
  ground clauses agrees with it.  Whether KM's states meet `PushOK` (the root
  edges carry central labels only, docs/NOMINALS-CB.md section 13.3) is the
  remaining question; see docs/CB-ALGORITHM-PROOF.md section 4.31.

Not covered: ground equalities and the R3 delivery (`ExchangeEquality.lean`
has the propositional form), ground role atoms between individuals (the
extended language `XA` has none), and the individuals' own Hyper instances
(`RealOK.loc` at `ind o`).
-/

namespace ContextCalculus.CBAlg.GroundRoot

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree

set_option linter.unusedSectionVars false

section Gen

variable {α β Ind : Type} [DecidableEq α] [DecidableEq β]

/-- A clause mapped along an atom map. -/
def mapC (emb : α → β) (c : PClause α) : PClause β := ⟨c.neg.image emb, c.pos.image emb⟩

theorem sat_mapC (emb : α → β) (J : β → Prop) (c : PClause α) :
    (mapC emb c).sat J ↔ c.sat (fun a => J (emb a)) := by
  simp only [PClause.sat, mapC, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and]

/-- The announced interface: atoms all of whose individuals are announced. -/
def Ann (A : Ind → Prop) (inds : α → Finset Ind) (a : α) : Prop := ∀ o ∈ inds a, A o

/-- Under R2 the announced interface is downward closed. -/
theorem ann_down {lt : α → α → Prop} {inds : α → Finset Ind} (A : Ind → Prop)
    (hR2 : ∀ a b, lt a b → inds a ⊆ inds b) :
    ∀ a b, lt a b → Ann A inds b → Ann A inds a :=
  fun a b hab hb o ho => hb o (hR2 a b hab ho)

/-- KM's r-Pred delivery to a receiver with announced individuals `A` and
pushed atoms `P`: a ground clause inside the announced interface whose body
atoms were all pushed by the receiver is delivered, up to strengthening. -/
def KMDeliver (A : Ind → Prop) (inds : α → Finset Ind) (P : α → Prop) (emb : α → β)
    (SG : Finset (PClause α)) (SQ : Finset (PClause β)) : Prop :=
  ∀ c ∈ SG, (∀ a ∈ lits c, Ann A inds a) → (∀ a ∈ c.neg, P a) →
    ∃ d ∈ SQ, Strengthens d (mapC emb c)

/-- Every announced atom that the receiver's model makes true and that occurs
in a body of the ground context was pushed by the receiver. -/
def PushOK (A : Ind → Prop) (inds : α → Finset Ind) (P : α → Prop) (emb : α → β)
    (SG : Finset (PClause α)) (J : β → Prop) : Prop :=
  ∀ c ∈ SG, ∀ a ∈ c.neg, Ann A inds a → J (emb a) → P a

/-- Join cases 1 and 2: a ground body atom resolved against a clause with it
maximal in the head (modulo tautology and strengthening). -/
def JoinCl (lt : α → α → Prop) (S : Finset (PClause α)) : Prop :=
  ∀ d ∈ S, ∀ c ∈ S, ∀ a, a ∉ d.neg → MaxA lt d a → a ∈ c.neg →
    Tautological (PropRes.resolvent d c a) ∨
      ∃ r ∈ S, Strengthens r (PropRes.resolvent d c a)

theorem closedMaximal_of_join {lt : α → α → Prop} {S : Finset (PClause α)}
    (h : JoinCl lt S) : ClosedMaximal lt S := by
  intro d hd c hc a hpos hneg hmax hc' _
  exact h d hd c hc a hneg ⟨hpos, fun b hb => hmax.2 b (mem_lits.2 (Or.inr hb))⟩ hc'

/-- The receiver's model satisfies the ground clauses inside its interface. -/
theorem iface_sat {A : Ind → Prop} {inds : α → Finset Ind} {P : α → Prop} {emb : α → β}
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hdel : KMDeliver A inds P emb SG SQ) (hpush : PushOK A inds P emb SG J)
    (hJ : ∀ d ∈ SQ, d.sat J) :
    ∀ c ∈ SG, (∀ a ∈ lits c, Ann A inds a) → c.sat (fun a => J (emb a)) := by
  intro c hc hall hneg
  obtain ⟨d, hd, hstr⟩ := hdel c hc hall (fun a ha =>
    hpush c hc a ha (hall a (mem_lits.2 (Or.inl ha))) (hneg a ha))
  exact (sat_mapC emb J c).1 (sat_of_strengthens J hstr (hJ d hd)) hneg

/-- **The root side, with a rank.** -/
theorem root_ground_rank (rk : α → ℕ) (hinj : Function.Injective rk)
    {A : Ind → Prop} {inds : α → Finset Ind} {P : α → Prop} {emb : α → β}
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hcl : ClosedR rk SG) (hlow : LowerSet rk (Ann A inds))
    (hdel : KMDeliver A inds P emb SG SQ) (hpush : PushOK A inds P emb SG J)
    (hJ : ∀ d ∈ SQ, d.sat J) :
    (∀ c ∈ SG, c.sat (ItrueOver rk SG (Ann A inds) (fun a => J (emb a)))) ∧
      ∀ a, Ann A inds a → (ItrueOver rk SG (Ann A inds) (fun a => J (emb a)) a ↔ J (emb a)) :=
  ⟨based_model_correct rk SG _ _ hinj hcl hlow (iface_sat hdel hpush hJ),
    fun _ ha => ItrueOver_of_V rk SG _ _ ha⟩

/-- **The root side.**  The ground clauses of the ground context are closed
under Join for a strict partial order satisfying R2 (finite atoms); the
receiver gets KM's delivery and meets `PushOK`.  Then some model of the
ground clauses agrees with the receiver's model on the announced interface. -/
theorem root_ground [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {inds : α → Finset Ind} (hR2 : ∀ a b, lt a b → inds a ⊆ inds b)
    {A : Ind → Prop} {P : α → Prop} {emb : α → β}
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hcl : JoinCl lt SG)
    (hdel : KMDeliver A inds P emb SG SQ) (hpush : PushOK A inds P emb SG J)
    (hJ : ∀ d ∈ SQ, d.sat J) :
    ∃ G : α → Prop, (∀ c ∈ SG, c.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ J (emb a)) := by
  classical
  obtain ⟨rk, hinj, hext, hlow⟩ :=
    exists_rank_extending_lower lt hirr htrans (Ann A inds) (ann_down A hR2)
  exact ⟨_, root_ground_rank rk hinj (closedR_of_closedMaximal hext
    (closedMaximal_of_join hcl)) hlow hdel hpush hJ⟩

/-- The paper's r-Pred with `n = 0` delivers every interface clause; then
no push condition is needed. -/
theorem root_ground_paper [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {inds : α → Finset Ind} (hR2 : ∀ a b, lt a b → inds a ⊆ inds b)
    {A : Ind → Prop} {emb : α → β}
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hcl : JoinCl lt SG)
    (hdel : ∀ c ∈ SG, (∀ a ∈ lits c, Ann A inds a) → ∃ d ∈ SQ, Strengthens d (mapC emb c))
    (hJ : ∀ d ∈ SQ, d.sat J) :
    ∃ G : α → Prop, (∀ c ∈ SG, c.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ J (emb a)) :=
  root_ground lt hirr htrans hR2 (P := fun _ => True) hcl
    (fun c hc hall _ => hdel c hc hall) (fun _ _ _ _ _ _ => trivial) hJ

end Gen

/-! ## The root valuation in the extended language -/

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- Ground concept atoms as extended atoms. -/
def embG : Con × Ind → XA F Con Rol Ind := fun p => .g p.1 p.2

/-- The individuals of a ground concept atom. -/
def indsG : Con × Ind → Finset Ind := fun p => {p.2}

/-- The root valuation with its ground atoms read in `G`. -/
def rootV (G : Con × Ind → Prop) (J : XA F Con Rol Ind → Prop) : XA F Con Rol Ind → Prop
  | .g B o => G (B, o)
  | a => J a

/-- **The root valuation stays good.**  If the root's clauses mention only
announced individuals and `G` agrees with `J` there, replacing the ground
atoms by `G` keeps the clauses true and the supports. -/
theorem rootV_good {lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop}
    {SQ : Finset (PClause (XA F Con Rol Ind))} {J : XA F Con Rol Ind → Prop}
    {G : Con × Ind → Prop} {A : Ind → Prop}
    (hJ : GoodX lt SQ J)
    (hloc : ∀ c ∈ SQ, ∀ B o, (XA.g B o : XA F Con Rol Ind) ∈ lits c → A o)
    (hG : ∀ B o, A o → (G (B, o) ↔ J (.g B o))) :
    GoodX lt SQ (rootV G J) := by
  have hag : ∀ c ∈ SQ, ∀ a ∈ lits c, rootV G J a ↔ J a := by
    intro c hc a ha
    cases a with
    | g B o => exact hG B o (hloc c hc B o ha)
    | _ => exact Iff.rfl
  refine ⟨fun c hc hneg => ?_, fun a ha hng => ?_⟩
  · obtain ⟨b, hb, hJb⟩ := hJ.1 c hc (fun b hb =>
      (hag c hc b (mem_lits.2 (Or.inl hb))).1 (hneg b hb))
    exact ⟨b, hb, (hag c hc b (mem_lits.2 (Or.inr hb))).2 hJb⟩
  · have hJa : J a := by
      cases a with
      | g B o => exact absurd trivial hng
      | _ => exact ha
    obtain ⟨c, hc, hmax, hneg, hpos⟩ := hJ.2 a hJa hng
    exact ⟨c, hc, hmax, fun b hb => (hag c hc b (mem_lits.2 (Or.inl hb))).2 (hneg b hb),
      fun b hb hba hV => hpos b hb hba ((hag c hc b (mem_lits.2 (Or.inr hb))).1 hV)⟩

/-- **Ground agreement with the root side discharged.**  A tree with one root
`e0` (the query element) whose valuation is its model `J` with the ground
atoms read in `G`, where `G` agrees with `J` on the announced individuals (as
`root_ground` provides, together with `G` satisfying the ground clauses); the
other elements are the candidate models of `ground_forest`.  Then every
element satisfies its clauses with supports and reads `G`. -/
theorem root_forest {E : Type} (e0 : E) (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (hroot1 : ∀ e, par e = none → e = e0)
    (SE : E → Finset (PClause (XA F Con Rol Ind))) (core : E → Finset (XA F Con Rol Ind))
    (lt : E → XA F Con Rol Ind → XA F Con Rol Ind → Prop) (rk : E → XA F Con Rol Ind → ℕ)
    (V : E → XA F Con Rol Ind → Prop) (J : XA F Con Rol Ind → Prop) (G : Con × Ind → Prop)
    {A : Ind → Prop}
    (hJ : GoodX (lt e0) (SE e0) J)
    (hloc : ∀ c ∈ SE e0, ∀ B o, (XA.g B o : XA F Con Rol Ind) ∈ lits c → A o)
    (hGJ : ∀ B o, A o → (G (B, o) ↔ J (.g B o)))
    (hV0 : V e0 = rootV G J)
    (hirr : ∀ e a, ¬ lt e a a)
    (hV : ∀ e p i, par e = some (p, i) → V e = ItrueOver (rk e) (SE e) IfcX (childVal i (V p)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (hlow : ∀ e p i, par e = some (p, i) → LowerSet (rk e) IfcX)
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, IfcX a)
    (hcl : ∀ e p i, par e = some (p, i) → PredGCl (lt p) i (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, V p (upX i a))
    (hifcSupp : ∀ e p i, par e = some (p, i) → ∀ a, IfcX a → ¬ IsG a → V e a →
      SuppA (lt e) (SE e) (V e) a) :
    ∀ e, GoodX (lt e) (SE e) (V e) ∧ ∀ B o, V e (.g B o) ↔ G (B, o) :=
  ground_forest dep par hdep SE core lt rk V (fun B o => G (B, o)) hirr
    (fun e he => by
      obtain rfl := hroot1 e he
      rw [hV0]
      exact ⟨rootV_good hJ hloc hGJ, fun _ _ => Iff.rfl⟩)
    hV hinj hlow hord hbody hcl hcore hifcSupp

/-- **The root side in the extended language.**  `root_ground` for ground
concept atoms (R2: comparable ground atoms share their individual): a model
`G` of the ground clauses that agrees with the query model `J` on the
announced individuals.  With `root_forest` every element then reads `G`. -/
theorem root_groundX [Fintype Con] [Fintype Ind]
    (ltG : Con × Ind → Con × Ind → Prop) [DecidableRel ltG]
    (hirrG : ∀ a, ¬ ltG a a) (htransG : ∀ a b c, ltG a b → ltG b c → ltG a c)
    (hR2 : ∀ a b, ltG a b → a.2 = b.2)
    {A : Ind → Prop} {P : Con × Ind → Prop} {SG : Finset (PClause (Con × Ind))}
    {SQ : Finset (PClause (XA F Con Rol Ind))} {J : XA F Con Rol Ind → Prop}
    (hclG : JoinCl ltG SG) (hdel : KMDeliver A indsG P embG SG SQ)
    (hpush : PushOK A indsG P embG SG J) (hJ : ∀ d ∈ SQ, d.sat J) :
    ∃ G : Con × Ind → Prop, (∀ c ∈ SG, c.sat G) ∧
      ∀ B o, A o → (G (B, o) ↔ J (.g B o)) := by
  classical
  obtain ⟨G, hGS, hGJ⟩ := root_ground ltG hirrG htransG
    (inds := indsG) (fun a b h => by simp [indsG, hR2 a b h]) hclG hdel hpush hJ
  exact ⟨G, hGS, fun B o hA => hGJ (B, o) (fun o' ho' => by
    simp only [indsG, Finset.mem_singleton] at ho'; exact ho' ▸ hA)⟩

end ContextCalculus.CBAlg.GroundRoot
