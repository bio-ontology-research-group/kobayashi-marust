import ContextCalculus.CBAlg.GroundProc
import ContextCalculus.CBAlg.FrontABox
import ContextCalculus.CBAlg.Rename

/-!
# The engine's run with the ground context, and ALCHI with an ABox end to end

* `kmG`: the central strategy for the ordinary contexts and for the
  successors of the `f_i(o)`, the engine's literal order (`rustLt`) in the
  ordinary contexts, any strict order in the ground context (the engine's
  term-major order on ground atoms is one; the theorems need only a strict
  partial order), the offer on.
* `km_ground_consistent_iff`, `km_ground_entailsA_iff`: one run gives
  consistency with the ABox and every subsumption with the ABox.
* Renaming of ground facts (`mapGA`) and interning of the symbols of the
  clauses and the facts into finite types (`finT`, `finA`), as KM interns
  them.
* `km_abox_run_consistent`, `km_abox_run_entails`: from an ALCHI ontology
  with an ABox, through KM's encoding, to the published answers of one run.
* Non-vacuity: `nv_ground_bot` (TBox `A ⊑ ∃r.B`, `B ⊑ ⊥` as clauses, ABox
  `A(a)`: the saturated ground context holds the empty clause, found through
  Succ into a successor of `f(a)` and Pred back) and `nv_ground_consistent`
  (the same with an empty ABox: no empty clause).
-/

namespace ContextCalculus.CBAlg.Ground

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

section Instance

/-- The ordinary setup of the engine's default run, offer on. -/
def gCentralSetup (O : List (OClause F Con Rol))
    (ord : CentralCtx F Con Rol true → LA F Con Rol → LA F Con Rol → Prop) :
    Setup F Con Rol (CentralCtx F Con Rol true) :=
  ⟨O, ord, centralCore, fun v => v.isLeft = true, centralStrat, true⟩

theorem gCentralSetup_wf {O : List (OClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (ord : CentralCtx F Con Rol true → LA F Con Rol → LA F Con Rol → Prop) :
    (gCentralSetup O ord).WF := by
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · intro v a ha
    rcases v with (_ | A) | k
    · simp [gCentralSetup, centralCore] at ha
    · simp only [gCentralSetup, centralCore, Finset.mem_singleton] at ha; subst ha; rfl
    · exact (k.2 a ha).1
  · intro v hv a ha
    rcases v with (_ | A) | k
    · simp [gCentralSetup, centralCore] at ha
    · simp only [gCentralSetup, centralCore, Finset.mem_singleton] at ha; subst ha; rfl
    · simp [gCentralSetup] at hv
  · intro u i K T a ha
    exact (Finset.mem_filter.1 ha).1
  · intro u i K T; simp [gCentralSetup, centralStrat]

/-- The central strategy for the successors of `f_i(o)`. -/
def gcentralStrat (_o : Ind) (_i : F) (K T : Finset (LA F Con Rol)) : CentralCtx F Con Rol true :=
  .inr ⟨(K.filter (CoreOK true), T \ K), fun a ha => (Finset.mem_filter.1 ha).2⟩

variable (fr : F → ℕ) (rr : Rol → ℕ) (bwd fwd : Rol → Bool) (ctie : Con → Con → Prop)

/-- The engine's run with the ground context. -/
def kmG (O : List (OClause F Con Rol)) (A : List (GA F Con Rol Ind))
    (ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop) :
    GSetup F Con Rol Ind (CentralCtx F Con Rol true) :=
  ⟨gCentralSetup O (fun _ => rustLt fr rr bwd fwd ctie), A, ordG, gcentralStrat⟩

variable {fr rr bwd fwd ctie}

theorem kmG_wf {O : List (OClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (A : List (GA F Con Rol Ind)) (ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop) :
    (kmG fr rr bwd fwd ctie O A ordG).WF :=
  ⟨gCentralSetup_wf hg _, rfl, fun _ _ _ _ _ ha => (Finset.mem_filter.1 ha).1,
    fun _ _ _ _ => by simp [kmG, gCentralSetup, gcentralStrat]⟩

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

/-- A strict order on the ground atoms has an injective rank extending it. -/
theorem ground_rank (ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop)
    (hirr : ∀ a, ¬ ordG a a) (htr : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    ∃ rkG : GA F Con Rol Ind → ℕ, Function.Injective rkG ∧ ∀ a b, ordG a b → rkG a < rkG b := by
  classical
  obtain ⟨rk, h1, h2, -⟩ := exists_rank_extending_lower ordG hirr htr (fun _ => True)
    (fun _ _ _ h => h)
  exact ⟨rk, h1, h2⟩

/-- **Consistency with an ABox, the engine's run.** -/
theorem km_ground_consistent_iff {O : List (OClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (hc1 : ∀ A, ¬ ctie A A) (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C)
    {A : List (GA F Con Rol Ind)} (hA : ∀ a ∈ A, IndAtom a)
    {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop}
    (hirr : ∀ a, ¬ ordG a a) (htr : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    ConsistentA O A ↔ PClause.bot ∉ (gsaturate (kmG fr rr bwd fwd ctie O A ordG)).1 := by
  obtain ⟨rkG, hinj, hext⟩ := ground_rank ordG hirr htr
  exact gsat_consistent_iff (kmG_wf hg A ordG) (rust_ordSpec _ rfl hc1 hc2) hirr hinj hext hA

/-- **Subsumption with an ABox, the engine's run**: for the query context of
`B`, every `C` with nothing below it in the concept tie. -/
theorem km_ground_entailsA_iff {O : List (OClause F Con Rol)} (hg : ∀ oc ∈ O, oc.Guarded)
    (hc1 : ∀ A, ¬ ctie A A) (hc2 : ∀ A B C, ctie A B → ctie B C → ctie A C)
    {A : List (GA F Con Rol Ind)} (hA : ∀ a ∈ A, IndAtom a)
    {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop}
    (hirr : ∀ a, ¬ ordG a a) (htr : ∀ a b c, ordG a b → ordG b c → ordG a c)
    (B C : Con) (hC : ∀ D, ¬ ctie D C) :
    EntailsA O A B C ↔
      (PClause.bot ∈ (gsaturate (kmG fr rr bwd fwd ctie O A ordG)).1 ∨
        PClause.bot ∈ (gsaturate (kmG fr rr bwd fwd ctie O A ordG)).2 (.inl (some B)) ∨
        unitC (.cx C) ∈ (gsaturate (kmG fr rr bwd fwd ctie O A ordG)).2 (.inl (some B))) := by
  obtain ⟨rkG, hinj, hext⟩ := ground_rank ordG hirr htr
  exact gsat_entailsA_iff (kmG_wf hg A ordG) (rust_ordSpec _ rfl hc1 hc2) hirr hinj hext hA
    (r := .inl (some B)) rfl rfl (fun a ha => rust_readout_min hC a ha)

end Instance

/-! ## Renaming ground facts -/

section Map

variable {F' Con' Rol' : Type}
variable (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')

def mapGT : GT F Ind → GT F' Ind
  | .i o => .i o
  | .f k o => .f (φF k) o

def mapGA : GA F Con Rol Ind → GA F' Con' Rol' Ind
  | .c B t => .c (φC B) (mapGT φF t)
  | .r R s t => .r (φR R) (mapGT φF s) (mapGT φF t)

/-- The symbols of a fact over individuals satisfy the predicates. -/
def GSymOK (PC : Con → Prop) (PR : Rol → Prop) : GA F Con Rol Ind → Prop
  | .c B _ => PC B
  | .r R _ _ => PR R

variable {D : Type}

theorem holdsG_push (J : Interp F' Con' Rol' D) (ind : Ind → D) (a : GA F Con Rol Ind) :
    holdsG (pushI φF φC φR J) ind a ↔ holdsG J ind (mapGA φF φC φR a) := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · cases t <;> rfl
  · cases s <;> cases t <;> rfl

variable {PF : F → Prop} {PC : Con → Prop} {PR : Rol → Prop} {φF φC φR}

theorem holdsG_pull (hC : Set.InjOn φC {c | PC c}) (hR : Set.InjOn φR {r | PR r})
    (J : Interp F Con Rol D) (ind : Ind → D) {a : GA F Con Rol Ind} (hi : IndAtom a)
    (ha : GSymOK PC PR a) :
    holdsG (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) ind (mapGA φF φC φR a) ↔
      holdsG J ind a := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o | ⟨k, o⟩
    · show (∃ c0, PC c0 ∧ φC c0 = φC B ∧ J.conc c0 (ind o)) ↔ J.conc B (ind o)
      constructor
      · rintro ⟨c0, h0, he, hJ⟩; rw [← hC h0 ha he]; exact hJ
      · intro hJ; exact ⟨B, ha, rfl, hJ⟩
    · exact hi.elim
  · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
    · show (∃ r0, PR r0 ∧ φR r0 = φR R ∧ J.role r0 (ind o) (ind o')) ↔ J.role R (ind o) (ind o')
      constructor
      · rintro ⟨r0, h0, he, hJ⟩; rw [← hR h0 ha he]; exact hJ
      · intro hJ; exact ⟨R, ha, rfl, hJ⟩
    · exact hi.elim
    · exact hi.elim
    · exact hi.elim

variable (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
  (hR : Set.InjOn φR {r | PR r}) {O : List (OClause F Con Rol)} {A : List (GA F Con Rol Ind)}
  (hO : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, SymOK PF PC PR a)
  (hA : ∀ a ∈ A, IndAtom a ∧ GSymOK PC PR a)
include hF hC hR hO hA

theorem consistentA_map :
    ConsistentA (O.map (mapOC φF φC φR)) (A.map (mapGA φF φC φR)) ↔ ConsistentA O A := by
  constructor
  · rintro ⟨D, J, ind, hJ⟩
    refine ⟨D, pushI φF φC φR J, ind, model_push φF φC φR hJ.1, fun a ha => ?_⟩
    exact (holdsG_push φF φC φR J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  · rintro ⟨D, J, ind, hJ⟩
    refine ⟨D, _, ind, model_pull hF hC hR hO hJ.1, fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (holdsG_pull hC hR J ind (hA a ha).1 (hA a ha).2).2 (hJ.2 a ha)

theorem entailsA_map {B C : Con} (hB : PC B) (hC' : PC C) :
    EntailsA (O.map (mapOC φF φC φR)) (A.map (mapGA φF φC φR)) (φC B) (φC C) ↔
      EntailsA O A B C := by
  constructor
  · intro h D J ind hJ d hBd
    have hM : ModelA (pullI φF φC φR (PF := PF) (PC := PC) (PR := PR) J) ind
        (O.map (mapOC φF φC φR)) (A.map (mapGA φF φC φR)) := by
      refine ⟨model_pull hF hC hR hO hJ.1, fun a' ha' => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact (holdsG_pull hC hR J ind (hA a ha).1 (hA a ha).2).2 (hJ.2 a ha)
    obtain ⟨c0, h0, he, hJ'⟩ := h D _ ind hM d ⟨B, hB, rfl, hBd⟩
    rw [← hC h0 hC' he]; exact hJ'
  · intro h D J ind hJ d hBd
    refine h D (pushI φF φC φR J) ind ⟨model_push φF φC φR hJ.1, fun a ha => ?_⟩ d hBd
    exact (holdsG_push φF φC φR J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))

end Map

end ContextCalculus.CBAlg.Ground

/-! ## ALCHI with an ABox, end to end -/

namespace ContextCalculus.CBAlg.FrontABox

attribute [local irreducible] ContextCalculus.CBAlg.Ground.gsaturate
  ContextCalculus.CBAlg.Ground.grun

open ContextCalculus.CBAlg ContextCalculus.CBAlg.Front ContextCalculus.CBAlg.Ground
open ContextCalculus.PropRes

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
  [Fintype CN] [Fintype Ind]

local notation "GAt" => GA (FSym CN RN) (CSym CN RN) (RSym RN) Ind

/-- The concept symbol of a fact. -/
def GA.conSym : GAt → Option (CSym CN RN)
  | .c B _ => some B
  | _ => none

def GA.rolSym : GAt → Option (RSym RN)
  | .r R _ _ => some R
  | _ => none

variable (intro : Concept CN RN → Bool) (O : List (Axiom CN RN)) (rs : List RN)
  (Ab : ABox CN RN Ind)

/-- Interned concept symbols: those of the clauses and facts, and every
class name. -/
def symsCA : Finset (CSym CN RN) :=
  symsC (trT intro O rs Ab) ∪ ((trA Ab).filterMap GA.conSym).toFinset ∪
    Finset.univ.image Sum.inl

/-- Interned role symbols: those of the clauses and facts. -/
def symsRA : Finset (RSym RN) :=
  symsR (trT intro O rs Ab) ∪ ((trA Ab).filterMap GA.rolSym).toFinset

/-- Interned Skolem symbols. -/
abbrev symsFA : Finset (FSym CN RN) := symsF (trT intro O rs Ab)

/-- The interned TBox clauses KM saturates. -/
def finT : List (OClause (FinOf (symsFA intro O rs Ab)) (FinOf (symsCA intro O rs Ab))
    (FinOf (symsRA intro O rs Ab))) :=
  (trT intro O rs Ab).map (mapOC (pull _) (pull _) (pull _))

/-- The interned ABox facts. -/
def finA : List (GA (FinOf (symsFA intro O rs Ab)) (FinOf (symsCA intro O rs Ab))
    (FinOf (symsRA intro O rs Ab)) Ind) :=
  (trA Ab).map (mapGA (pull _) (pull _) (pull _))

variable {intro O rs Ab}

theorem symOK_finT : ∀ oc ∈ trT intro O rs Ab, ∀ a ∈ oc.body ++ oc.head,
    SymOK (fun f => f ∈ symsFA intro O rs Ab) (fun c => c ∈ symsCA intro O rs Ab)
      (fun r => r ∈ symsRA intro O rs Ab) a := by
  intro oc hoc a ha
  have h := symOK_of_mem (symsCA intro O rs Ab)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) oc hoc a ha
  have hR : ∀ r, r ∈ symsR (trT intro O rs Ab) → r ∈ symsRA intro O rs Ab :=
    fun r hr => Finset.mem_union_left _ hr
  cases a with
  | cx B => exact h
  | cn B t => exact h
  | out R t => exact ⟨hR R h.1, h.2⟩
  | inn R t => exact ⟨hR R h.1, h.2⟩

theorem symOK_finA : ∀ a ∈ trA (CN := CN) (RN := RN) Ab, IndAtom a ∧
    GSymOK (fun c => c ∈ symsCA intro O rs Ab) (fun r => r ∈ symsRA intro O rs Ab) a := by
  intro a ha
  refine ⟨trA_ind Ab a ha, ?_⟩
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, ha, rfl⟩)))
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, ha, rfl⟩))

theorem mem_symsCA (A : CN) : (Sum.inl A : CSym CN RN) ∈ symsCA intro O rs Ab :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem finT_guarded : ∀ oc ∈ finT intro O rs Ab, oc.Guarded := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  exact guarded_map _ _ _ (trT_guarded O rs Ab oc0 h0)

theorem finA_ind : ∀ a ∈ finA intro O rs Ab, IndAtom a := by
  intro a ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
  have := trA_ind Ab a0 h0
  rcases a0 with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o | ⟨k, o⟩
    · trivial
    · exact this.elim
  · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
    · trivial
    all_goals exact this.elim

variable (fr : FinOf (symsFA intro O rs Ab) → ℕ) (rr : FinOf (symsRA intro O rs Ab) → ℕ)
  (bwd fwd : FinOf (symsRA intro O rs Ab) → Bool)
  (ordG : GA (FinOf (symsFA intro O rs Ab)) (FinOf (symsCA intro O rs Ab))
    (FinOf (symsRA intro O rs Ab)) Ind → GA (FinOf (symsFA intro O rs Ab))
    (FinOf (symsCA intro O rs Ab)) (FinOf (symsRA intro O rs Ab)) Ind → Prop)

/-- The engine's run on KM's encoding of the ontology and the ABox. -/
noncomputable abbrev kmAboxRun := gsaturate (kmG fr rr bwd fwd incomparable
  (finT intro O rs Ab) (finA intro O rs Ab) ordG)

variable {fr rr bwd fwd ordG}

/-- **End to end, consistency with an ABox.**  For an ALCHI ontology with an
ABox (inverted roles bridged, the `∀` introduction for left-hand sides), the
ontology is consistent iff the saturated ground context of the engine's run
on KM's encoding does not hold the empty clause; the ground context may use
any strict order. -/
theorem km_abox_run_consistent (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hirr : ∀ a, ¬ ordG a a)
    (htr : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    DConsistentA O Ab ↔ PClause.bot ∉ (kmAboxRun fr rr bwd fwd ordG).1 := by
  rw [abox_consistent_iff hcov hneg hab, ← consistentA_map (pull_injOn _) (pull_injOn _)
    (pull_injOn _) symOK_finT symOK_finA]
  exact km_ground_consistent_iff finT_guarded (fun _ h => h) (fun _ _ _ h _ => h) finA_ind hirr htr

/-- **End to end, subsumption with an ABox.**  `A ⊑ B` holds in the ontology
with its ABox iff the saturated ground context holds the empty clause, or the
query context of `A` holds the empty clause or `→ B(x)`. -/
theorem km_abox_run_entails (hcov : Covers O rs) (hneg : NegCover intro O)
    (hab : ABoxOK rs Ab) (hirr : ∀ a, ¬ ordG a a)
    (htr : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    DEntailsA O Ab A B ↔
      (PClause.bot ∈ (kmAboxRun fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmAboxRun fr rr bwd fwd ordG).2
          (.inl (some (pull (symsCA intro O rs Ab) (.inl A)))) ∨
        unitC (.cx (pull (symsCA intro O rs Ab) (.inl B))) ∈ (kmAboxRun fr rr bwd fwd ordG).2
          (.inl (some (pull (symsCA intro O rs Ab) (.inl A))))) := by
  rw [abox_entails_iff hcov hneg hab, ← entailsA_map (pull_injOn _) (pull_injOn _)
    (pull_injOn _) symOK_finT symOK_finA (mem_symsCA A) (mem_symsCA B)]
  exact km_ground_entailsA_iff finT_guarded (fun _ h => h) (fun _ _ _ h _ => h) finA_ind hirr htr
    (pull (symsCA intro O rs Ab) (.inl A)) (pull (symsCA intro O rs Ab) (.inl B)) (fun _ h => h)

end ContextCalculus.CBAlg.FrontABox
