import ContextCalculus.CBAlg.EngineLoop

/-!
# Fairness of KM's loop: closure at quiescence (twenty-third session)

The closure conditions of `posnom_model_fullS` speak about the final state;
`EngineLoop` shows that they survive subsumption deletion once each inference
has been performed *at some time*.  This module supplies that "at some time"
from the shape of KM's loop (engine.rs `saturate_inner`, `propagate_inner`,
`apply_pred_payload`, `run_for`).

KM never enumerates inferences globally.  Each inference has a finite set of
**tokens**, the events that make its premises available: a clause worked off
in a context (`saturate_inner` pops it from `todo`), a pool entry scanned by a
receiver (`propagate_inner` from `succ_hwm`, `pred_hwm`, `rsucc_hwm` and the
grown `pushed` sets of `dirty_edges`), a Pred payload arriving
(`apply_pred_payload`, `neighbor_pred_seen`), and the creation of a context.
The engine's obligation (`FiresOnActivation`) is local: **when a token becomes
active, every applicable inference whose tokens are now all active and which
uses that token is performed in the same step** (its conclusion is subsumed in
the next state, counting `todo` and pending messages).  The given-clause loop
meets it by joining the new clause with the worked-off clauses; pool scans by
joining the new entries with the worked-off clauses; a newly worked-off
clause by joining it with the stored arrivals (`neighbor_pred_body_index`,
`max_head_pred`).

* **`fired_before`**: under the obligation, an inference whose tokens are all
  active at time `n` was performed at some `k < n` (induction on `n`: either
  every token was already active at `n - 1`, or one became active in the last
  step and the obligation fires it then).  No global queue discipline is
  needed, and tokens may be deactivated and reactivated (subsumption deletion
  and re-derivation).
* **`subsumed_at`**: with persistence up to subsumption (`Mono`, from
  `EngineLoop.mono_of_steps`) the conclusion is subsumed at time `n`; at
  quiescence (empty `todo`, no pending message, every high-water mark at the
  end of its pool: the state `KMEngine::snapshot` asserts) the state is the
  worked-off set.
* **`hyperCl_of_fair`**: the instance for a local rule — every `HyperCl`
  (and so `LocClB`, `HyperFull`, `RPredCl`, `PredGClG`, which have the same
  `resA` shape) holds on the worked-off set at quiescence.
* **`predArr_of_fair`**: the instance for a rule with a premise from another
  context (Pred / r-Pred): tokens are the arrival and the local premises; the
  two engine paths (arrival joins worked-off premises; a new worked-off premise
  joins stored arrivals) are exactly the two cases of the obligation.

What stays trusted in engine.rs is the obligation itself, rule by rule:
docs/CB-ALGORITHM-PROOF.md section 4.35 lists the functions.
-/

namespace ContextCalculus.CBAlg.Fair

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundRules
  ContextCalculus.CBAlg.EngineLoop

set_option linter.unusedSectionVars false

section Gen

variable {Tok Inf : Type}

/-- The engine's obligation: an applicable inference whose tokens are all
active after step `k`, one of them newly, is performed at step `k`. -/
def FiresOnActivation (act : ℕ → Tok → Prop) (tok : Inf → Finset Tok) (app : Inf → Prop)
    (fire : ℕ → Inf → Prop) : Prop :=
  ∀ k ι, app ι → (∀ t ∈ tok ι, act (k + 1) t) → (∃ t ∈ tok ι, ¬ act k t) → fire k ι

/-- **Every inference enabled at `n` was performed before `n`.** -/
theorem fired_before {act : ℕ → Tok → Prop} {tok : Inf → Finset Tok} {app : Inf → Prop}
    {fire : ℕ → Inf → Prop} (h0 : ∀ t, ¬ act 0 t) (hF : FiresOnActivation act tok app fire) :
    ∀ n ι, app ι → (tok ι).Nonempty → (∀ t ∈ tok ι, act n t) → ∃ k < n, fire k ι := by
  intro n
  induction n with
  | zero =>
    rintro ι - ⟨t, ht⟩ h
    exact absurd (h t ht) (h0 t)
  | succ n ih =>
    intro ι ha hne h
    by_cases hall : ∀ t ∈ tok ι, act n t
    · obtain ⟨k, hk, hf⟩ := ih ι ha hne hall
      exact ⟨k, by omega, hf⟩
    · obtain ⟨t, ht⟩ := Classical.not_forall.1 hall
      obtain ⟨htm, hnt⟩ := Classical.not_imp.1 ht
      exact ⟨n, by omega, hF n ι ha h ⟨t, htm, hnt⟩⟩

variable {α : Type} [DecidableEq α]

/-- **The conclusion is present at `n`** up to subsumption. -/
theorem subsumed_at {act : ℕ → Tok → Prop} {tok : Inf → Finset Tok} {app : Inf → Prop}
    {S : ℕ → Finset (PClause α)} (hm : Mono S) (concl : Inf → PClause α)
    (h0 : ∀ t, ¬ act 0 t)
    (hF : FiresOnActivation act tok app (fun k ι => SubX' (concl ι) (S (k + 1))))
    {n : ℕ} {ι : Inf} (ha : app ι) (hne : (tok ι).Nonempty) (hact : ∀ t ∈ tok ι, act n t) :
    SubX' (concl ι) (S n) := by
  obtain ⟨k, hk, hf⟩ := fired_before h0 hF n ι ha hne hact
  exact subX_mono hm (by omega) hf

end Gen

/-! ## A local rule: the given-clause loop -/

section Local

variable {α : Type} [DecidableEq α]

/-- Tokens of one context: its creation (`none`) and its worked-off clauses. -/
def actW (W : ℕ → Finset (PClause α)) : ℕ → Option (PClause α) → Prop
  | k, none => 0 < k
  | k, some c => c ∈ W k

/-- The tokens of a hyperresolution: the context and the premises of the
resolved body atoms. -/
def tokH (free : α → Prop) [DecidablePred free] (body : Finset α) (prem : α → PClause α) :
    Finset (Option (PClause α)) :=
  insert none ((body.filter (¬ free ·)).image (fun a => some (prem a)))

/-- **Hyper closure at quiescence.**  `W k` is the worked-off set and `S k`
the whole state (worked-off, `todo`, pending messages) after `k` steps, `W`
starts empty and the state persists up to subsumption.  If the loop performs
each Hyper instance when its last premise is worked off (or when the context
is created, for an instance without resolved premises), then at a quiescent
time `n` (`S n = W n`) the worked-off set is Hyper-closed. -/
theorem hyperCl_of_fair (free : α → Prop) [DecidablePred free] (lt : α → α → Prop)
    (body head : Finset α) {W S : ℕ → Finset (PClause α)} (hW0 : W 0 = ∅) (hm : Mono S)
    (hF : FiresOnActivation (actW W) (tokH free body)
      (fun prem => ∀ a ∈ body, ¬ free a → MaxA lt (prem a) a)
      (fun k prem => SubX' (resA free body head prem) (S (k + 1))))
    {n : ℕ} (hn : 0 < n) (hq : S n = W n) : HyperCl free lt (W n) body head := by
  intro prem hp
  have h := subsumed_at (act := actW W) (tok := tokH free body) hm
    (fun prem => resA free body head prem) (by
      rintro (_ | c)
      · simp [actW]
      · simp [actW, hW0]) hF (fun a ha hf => (hp a ha hf).2) ⟨none, Finset.mem_insert_self _ _⟩
    (by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hn
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨ha, hf⟩ := Finset.mem_filter.1 ha
        exact (hp a ha hf).1)
  rwa [hq] at h

end Local

/-! ## A rule with a premise from another context: Pred / r-Pred arrival -/

section Arrival

variable {α : Type} [DecidableEq α]

/-- Tokens of a context that receives payloads: its creation, its worked-off
clauses, and the arrived payloads (`neighbor_pred_seen`). -/
inductive TokA (α : Type) where
  | created : TokA α
  | wo : PClause α → TokA α
  | arr : PClause α → TokA α
deriving DecidableEq

def actA (W A : ℕ → Finset (PClause α)) : ℕ → TokA α → Prop
  | k, .created => 0 < k
  | k, .wo c => c ∈ W k
  | k, .arr d => d ∈ A k

/-- The tokens of the resolution of an arrived payload `d` against local
premises. -/
def tokP (free : α → Prop) [DecidablePred free] (d : PClause α) (prem : α → PClause α) :
    Finset (TokA α) :=
  insert .created (insert (.arr d) ((d.neg.filter (¬ free ·)).image (fun a => .wo (prem a))))

/-- **Pred / r-Pred closure at quiescence.**  `A k` is the set of payloads
that have arrived (the receiver side of `Msg::Pred`).  The obligation covers
both engine paths: the arrival joins the worked-off premises
(`apply_pred_payload` → `pred_from_neighbor`), a newly worked-off premise
joins the stored arrivals (`neighbor_pred_body_index`).  At quiescence every
arrived payload is resolved against every combination of worked-off premises
meeting the side condition `ok` (maximality, (*)). -/
theorem predArr_of_fair (free : α → Prop) [DecidablePred free]
    (ok : PClause α → (α → PClause α) → Prop) {W A S : ℕ → Finset (PClause α)}
    (hW0 : W 0 = ∅) (hA0 : A 0 = ∅) (hm : Mono S)
    (hF : FiresOnActivation (actA W A) (fun p : PClause α × (α → PClause α) => tokP free p.1 p.2)
      (fun p => ok p.1 p.2)
      (fun k p => SubX' (resA free p.1.neg p.1.pos p.2) (S (k + 1))))
    {n : ℕ} (hn : 0 < n) (hq : S n = W n) :
    ∀ d ∈ A n, ∀ prem : α → PClause α, ok d prem → (∀ a ∈ d.neg, ¬ free a → prem a ∈ W n) →
      SubX' (resA free d.neg d.pos prem) (W n) := by
  intro d hd prem hok hp
  have h := subsumed_at (act := actA W A)
    (tok := fun p : PClause α × (α → PClause α) => tokP free p.1 p.2) (ι := (d, prem)) hm
    (fun p => resA free p.1.neg p.1.pos p.2) (by
      rintro (_ | c | c)
      · simp [actA]
      · simp [actA, hW0]
      · simp [actA, hA0]) hF hok ⟨.created, Finset.mem_insert_self _ _⟩ (by
      intro t ht
      simp only [tokP, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at ht
      rcases ht with rfl | rfl | ⟨a, ⟨ha, hf⟩, rfl⟩
      · exact hn
      · exact hd
      · exact hp a ha hf)
  rwa [hq] at h

end Arrival

end ContextCalculus.CBAlg.Fair
