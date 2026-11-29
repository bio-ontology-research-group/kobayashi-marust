import ContextCalculus.CBAlg.Cert

/-!
# An executable checker for one run state (docs/CB-RUST-REFINEMENT.md)

The data is a list of contexts, each with its clause list, core and
successor edges, as KM's terminal snapshot (`KM_CB_LIVE_STATE`) records them
after decoding into the atoms of `CBAlg/Basic.lean`.  `check` is a Boolean
function; `check_sound` shows that acceptance gives `Cert.StateOK` for the
state built from the data with KM's order, so the readouts of `CBAlg/Cert.lean`
apply.  The data is a witness: nothing about how it was produced is assumed.
-/

set_option linter.unusedSectionVars false

namespace ContextCalculus.CBAlg.Check

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg
  ContextCalculus.CBAlg.Cert

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-! ## KM's order as a Boolean function -/

section Order

variable (fr : F → ℕ) (rr : Rol → ℕ)

def lex3B (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

theorem lex3B_iff (a b : ℕ × ℕ × ℕ) : lex3B a b = true ↔ lex3 a b := by
  simp [lex3B, lex3]

def tieB (a b : LA F Con Rol) : Bool :=
  match conOf a, conOf b with
  | some _, some _ => false
  | some _, none => true
  | none, some _ => false
  | none, none => lex3B (rkey fr rr a) (rkey fr rr b)

theorem tieB_iff (a b : LA F Con Rol) :
    tieB fr rr a b = true ↔ tie fr rr (incomparable (Con := Con)) a b := by
  unfold tieB tie
  rcases conOf a with _ | A <;> rcases conOf b with _ | B <;>
    simp [incomparable, lex3B_iff]

/-- KM's strict literal order (`Cert.kmOrd`) as a Boolean function. -/
def ltB (a b : LA F Con Rol) : Bool :=
  (pr (fun _ => true) (fun _ => true) a && !pr (fun _ => true) (fun _ => true) b) ||
    (!pr (fun _ => true) (fun _ => true) a && !pr (fun _ => true) (fun _ => true) b &&
      (mt fr a < mt fr b || (mt fr a == mt fr b && tieB fr rr a b)))

theorem ltB_iff (a b : LA F Con Rol) : ltB fr rr a b = true ↔ kmOrd fr rr a b := by
  unfold ltB kmOrd rustLt
  rw [← tieB_iff]
  cases pr (fun _ => true) (fun _ => true) a <;> cases pr (fun _ => true) (fun _ => true) b <;>
    simp

instance kmOrd_dec : DecidableRel (kmOrd (Con := Con) fr rr) :=
  fun a b => decidable_of_iff _ (ltB_iff fr rr a b)

end Order

/-! ## Decidability of the closure predicates -/

instance maxIn_dec {lt : LA F Con Rol → LA F Con Rol → Prop} [DecidableRel lt]
    (c : PClause (LA F Con Rol)) (a : LA F Con Rol) : Decidable (MaxIn lt c a) := by
  unfold MaxIn; infer_instance

instance subsumed_dec (c : PClause (LA F Con Rol)) (S : Finset (PClause (LA F Con Rol))) :
    Decidable (Subsumed c S) := by
  unfold Subsumed; infer_instance

instance succCovers_dec {Ctx : Type} (ord : Ctx → LA F Con Rol → LA F Con Rol → Prop)
    [∀ v, DecidableRel (ord v)] (st : CState F Con Rol Ctx) (u : Ctx) (i : F) (v : Ctx)
    (c : PClause (LA F Con Rol)) (a : LA F Con Rol) (d : PClause (LA F Con Rol)) :
    Decidable (SuccCovers ord st u i v c a d) := by
  unfold SuccCovers; infer_instance

/-! ## The data -/

/-- A clause as two lists (body, head). -/
abbrev LCl (F Con Rol : Type) := List (LA F Con Rol) × List (LA F Con Rol)

def toPC (l : LCl F Con Rol) : PClause (LA F Con Rol) := ⟨l.1.toFinset, l.2.toFinset⟩

/-- One context of the snapshot. -/
structure CtxD (F Con Rol : Type) where
  S : List (LCl F Con Rol)
  core : List (LA F Con Rol)
  succ : List (F × ℕ)
  root : Bool

/-- Predicate symbol and kind of an atom, to skip ontology clauses whose body
cannot be matched. -/
inductive Sym (Con Rol : Type) where
  | cx : Con → Sym Con Rol
  | cn : Con → Sym Con Rol
  | out : Rol → Sym Con Rol
  | inn : Rol → Sym Con Rol
deriving DecidableEq

def lsym : LA F Con Rol → Sym Con Rol
  | .cx B => .cx B
  | .cn B _ => .cn B
  | .out R _ => .out R
  | .inn R _ => .inn R

def osym : OA F Con Rol → Sym Con Rol
  | .cx B => .cx B
  | .cn B _ => .cn B
  | .out R _ => .out R
  | .inn R _ => .inn R

theorem lsym_inst (σ : ℕ → NT F) (a : OA F Con Rol) : lsym (inst σ a) = osym a := by
  cases a <;> rfl

/-- A decoded snapshot.  The last four fields are untrusted lookup data for
speed, each checked before use (`nthOK`, `idxOK`). -/
structure Snap (F Con Rol : Type) where
  Oa : Array (OClause F Con Rol)
  ctxs : Array (CtxD F Con Rol)
  offer : Bool
  /-- concepts `B` with an ontology clause `B(x) → ⊥` -/
  nth : Con → Bool := fun _ => false
  /-- ontology clause indices by the symbol of the first body atom -/
  hidx : Sym Con Rol → Array ℕ := fun _ => #[]
  /-- position of each ontology clause in its bucket -/
  hpos : Array ℕ := #[]
  /-- ontology clauses with empty body -/
  empties : List ℕ := []

namespace Snap

variable (s : Snap F Con Rol)

/-- The ontology clauses. -/
def O : List (OClause F Con Rol) := s.Oa.toList

abbrev Ctx := Fin s.ctxs.size

def ctx (v : s.Ctx) : CtxD F Con Rol := s.ctxs[v]

def target (t : ℕ) : Option s.Ctx := if h : t < s.ctxs.size then some ⟨t, h⟩ else none

/-- The context structure of the snapshot. -/
def st : CState F Con Rol s.Ctx where
  S v := ((s.ctx v).S.map toPC).toFinset
  succ v i := ((s.ctx v).succ.lookup i).bind s.target
  core v := (s.ctx v).core.toFinset

def isRoot (v : s.Ctx) : Prop := (s.ctx v).root = true

end Snap

/-! ## Boolean checks -/

section Checks

variable (fr : F → ℕ) (rr : Rol → ℕ)

/-- `a` is a maximal head atom of the list clause `l`. -/
def maxB (l : LCl F Con Rol) (a : LA F Con Rol) : Bool :=
  l.2.contains a && l.2.all (fun b => !ltB fr rr a b)

theorem maxB_iff (l : LCl F Con Rol) (a : LA F Con Rol) :
    maxB fr rr l a = true ↔ MaxIn (kmOrd fr rr) (toPC l) a := by
  simp only [maxB, MaxIn, toPC, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.not_eq_true', List.mem_toFinset]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hab => ?_⟩
    have := h b hb
    rw [← ltB_iff] at hab
    rw [hab] at this
    exact Bool.noConfusion this
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb => ?_⟩
    have := h b hb
    rw [← ltB_iff] at this
    simpa using this

/-- Subsumption of a clause by a clause of a list. -/
def subB (c : PClause (LA F Con Rol)) (S : List (LCl F Con Rol)) : Bool :=
  S.any (fun d => d.1.all (fun a => decide (a ∈ c.neg)) && d.2.all (fun a => decide (a ∈ c.pos)))

theorem subB_sound {c : PClause (LA F Con Rol)} {S : List (LCl F Con Rol)}
    (h : subB c S = true) : Subsumed c (S.map toPC).toFinset := by
  simp only [subB, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hn, hp⟩ := h
  refine ⟨toPC d, List.mem_toFinset.2 (List.mem_map_of_mem hd), ?_, ?_⟩
  · intro a ha; exact hn a (List.mem_toFinset.1 ha)
  · intro a ha; exact hp a (List.mem_toFinset.1 ha)

end Checks

/-! ## Enumerating functions on a finite list -/

/-- Every function on `l` with values `f a ∈ g a`, extended by `d`. -/
def allFns {α β : Type} [DecidableEq α] (d : β) (g : α → List β) : List α → List (α → β)
  | [] => [fun _ => d]
  | a :: l => (g a).flatMap (fun b => (allFns d g l).map (fun f => fun x => if x = a then b else f x))

theorem allFns_complete {α β : Type} [DecidableEq α] (d : β) (g : α → List β) :
    ∀ (l : List α) (f : α → β), (∀ a ∈ l, f a ∈ g a) →
      ∃ f' ∈ allFns d g l, ∀ a ∈ l, f' a = f a
  | [], _, _ => ⟨fun _ => d, by simp [allFns], by simp⟩
  | a :: l, f, hf => by
    obtain ⟨f', hf', heq⟩ := allFns_complete d g l f (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    refine ⟨fun x => if x = a then f a else f' x, ?_, ?_⟩
    · simp only [allFns, List.mem_flatMap, List.mem_map]
      exact ⟨f a, hf a List.mem_cons_self, f', hf', rfl⟩
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; simp
      · simp only [hxa, if_false]
        exact heq x ((List.mem_cons.1 hx).resolve_left hxa)

/-! ## Hyper -/

/-- The neighbour term of a local atom. -/
def ntOf : LA F Con Rol → Option (NT F)
  | .cx _ => none
  | .cn _ n => some n
  | .out _ n => some n
  | .inn _ n => some n

def termsOf (S : List (LCl F Con Rol)) : List (NT F) :=
  (S.flatMap (fun l => l.2.filterMap ntOf)).dedup

def zOf (a : OA F Con Rol) : Option ℕ :=
  match a.term? with
  | some (.z j) => some j
  | _ => none

def varsOf (oc : OClause F Con Rol) : List ℕ := ((oc.body ++ oc.head).filterMap zOf).dedup

theorem inst_congr {σ σ' : ℕ → NT F} {a : OA F Con Rol}
    (h : ∀ j, zOf a = some j → σ j = σ' j) : inst σ a = inst σ' a := by
  cases a with
  | cx B => rfl
  | cn B t => cases t with
    | z j => simp [inst, instT, h j (by simp [zOf, OA.term?])]
    | f i => rfl
  | out R t => cases t with
    | z j => simp [inst, instT, h j (by simp [zOf, OA.term?])]
    | f i => rfl
  | inn R t => cases t with
    | z j => simp [inst, instT, h j (by simp [zOf, OA.term?])]
    | f i => rfl

section HyperCheck

variable (fr : F → ℕ) (rr : Rol → ℕ)

def maxSyms (S : List (LCl F Con Rol)) : List (Sym Con Rol) :=
  S.flatMap (fun l => (l.2.filter (maxB fr rr l)).map lsym)

def cands (S : List (LCl F Con Rol)) (a : LA F Con Rol) : List (PClause (LA F Con Rol)) :=
  (S.filter (fun l => maxB fr rr l a)).map toPC

def injB {β : Type} [DecidableEq β] (ib : List (LA F Con Rol)) (prem : LA F Con Rol → β) : Bool :=
  ib.all (fun a => ib.all (fun b => !decide (prem a = prem b) || decide (a = b)))

/-- Hyper closure of one context for one ontology clause. -/
def hyperOK (ms : List (Sym Con Rol)) (S : List (LCl F Con Rol)) (oc : OClause F Con Rol) : Bool :=
  oc.body.any (fun b => !(ms.contains (osym b))) ||
  (allFns NT.y (fun _ => termsOf S) (varsOf oc)).all (fun σ =>
    let ib := (oc.body.map (inst σ)).dedup
    (allFns PClause.bot (cands fr rr S) ib).all (fun prem =>
      !(injB ib prem) || subB (hyperRes σ oc prem) S))

theorem mem_S {S : List (LCl F Con Rol)} {c : PClause (LA F Con Rol)} {a : LA F Con Rol}
    (h : c ∈ (S.map toPC).toFinset ∧ MaxIn (kmOrd fr rr) c a) :
    ∃ l ∈ S, toPC l = c ∧ maxB fr rr l a = true := by
  obtain ⟨hc, hm⟩ := h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
  exact ⟨l, hl, rfl, (maxB_iff fr rr l a).2 hm⟩

theorem hyperOK_sound {ms : List (Sym Con Rol)} {S : List (LCl F Con Rol)}
    {oc : OClause F Con Rol} (hg : oc.Guarded)
    (hms : ∀ x ∈ maxSyms fr rr S, x ∈ ms) (h : hyperOK fr rr ms S oc = true) (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hp : ∀ a ∈ instBody σ oc, prem a ∈ (S.map toPC).toFinset ∧ MaxIn (kmOrd fr rr) (prem a) a)
    (hinj : Set.InjOn prem ↑(instBody σ oc)) :
    Subsumed (hyperRes σ oc prem) (S.map toPC).toFinset := by
  have hb : ∀ b ∈ oc.body, inst σ b ∈ instBody σ oc := fun b hb =>
    List.mem_toFinset.2 (List.mem_map_of_mem hb)
  unfold hyperOK at h
  rcases Bool.or_eq_true_iff.1 h with hq | hall
  · exfalso
    obtain ⟨b, hbm, hsym⟩ := List.any_eq_true.1 hq
    obtain ⟨l, hl, -, hmax⟩ := mem_S fr rr (hp _ (hb b hbm))
    have : osym b ∈ ms := by
      apply hms
      rw [← lsym_inst σ b]
      exact List.mem_flatMap.2 ⟨l, hl, List.mem_map_of_mem (List.mem_filter.2
        ⟨(List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hmax).1), hmax⟩)⟩
    simp at hsym
    exact hsym this
  · -- the substitution's values on the clause's variables are terms of `S`
    have hT : ∀ j ∈ varsOf oc, σ j ∈ termsOf S := by
      intro j hj
      obtain ⟨a, ha, hza⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hj)
      have hta : a.term? = some (.z j) := by
        unfold zOf at hza
        rcases ht : a.term? with _ | t
        · rw [ht] at hza; simp at hza
        · rw [ht] at hza
          cases t with
          | z k => simp at hza; rw [hza]
          | f i => simp at hza
      obtain ⟨g, hgm, hgj⟩ := hg.2 a ha j hta
      obtain ⟨l, hl, -, hmax⟩ := mem_S fr rr (hp _ (hb g hgm))
      have hin : inst σ g ∈ l.2 := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hmax).1
      have hnt : ntOf (inst σ g) = some (σ j) := by
        cases g with
        | cx B => exact absurd hgj (by simp [OA.guards])
        | cn B t => exact absurd hgj (by simp [OA.guards])
        | out R t => cases t with
          | z k => simp [OA.guards] at hgj; subst hgj; rfl
          | f i => exact absurd hgj (by simp [OA.guards])
        | inn R t => cases t with
          | z k => simp [OA.guards] at hgj; subst hgj; rfl
          | f i => exact absurd hgj (by simp [OA.guards])
      exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨l, hl, List.mem_filterMap.2 ⟨_, hin, hnt⟩⟩)
    obtain ⟨σ', hσ', hσeq⟩ := allFns_complete NT.y (fun _ => termsOf S) (varsOf oc) σ hT
    have hcongr : ∀ a ∈ oc.body ++ oc.head, inst σ' a = inst σ a := by
      intro a ha
      exact inst_congr (fun j hj => (hσeq j (List.mem_dedup.2 (List.mem_filterMap.2 ⟨a, ha, hj⟩))))
    have hbody : oc.body.map (inst σ') = oc.body.map (inst σ) :=
      List.map_congr_left (fun a ha => hcongr a (List.mem_append_left _ ha))
    have hhead : oc.head.map (inst σ') = oc.head.map (inst σ) :=
      List.map_congr_left (fun a ha => hcongr a (List.mem_append_right _ ha))
    have hIB : instBody σ' oc = instBody σ oc := by simp only [instBody, hbody]
    have hIH : instHead σ' oc = instHead σ oc := by simp only [instHead, hhead]
    let ib := (oc.body.map (inst σ')).dedup
    have hib : ∀ a, a ∈ ib ↔ a ∈ instBody σ oc := by
      intro a; simp only [ib, List.mem_dedup, instBody, hbody, List.mem_toFinset]
    have hc : ∀ a ∈ ib, prem a ∈ cands fr rr S a := by
      intro a ha
      obtain ⟨l, hl, hle, hmax⟩ := mem_S fr rr (hp a ((hib a).1 ha))
      exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, hmax⟩, hle⟩
    obtain ⟨prem', hprem', hpeq⟩ := allFns_complete PClause.bot (cands fr rr S) ib prem hc
    have h1 := (List.all_eq_true.1 hall) σ' hσ'
    have h2 := (List.all_eq_true.1 h1) prem' hprem'
    have hinjB : injB ib prem' = true := by
      unfold injB
      refine List.all_eq_true.2 (fun a ha => List.all_eq_true.2 (fun b hbm => ?_))
      by_cases he : prem' a = prem' b
      · rw [hpeq a ha, hpeq b hbm] at he
        simp [hinj ((hib a).1 ha) ((hib b).1 hbm) he]
      · simp [he]
    rw [hinjB] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    have hres : hyperRes σ' oc prem' = hyperRes σ oc prem := by
      unfold hyperRes
      rw [hIB, hIH]
      congr 1
      · exact Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hib a).2 ha)])
      · congr 1
        exact Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hib a).2 ha)])
    rw [← hres]
    exact subB_sound h2

/-! ## Pred -/

/-- Pred closure of one edge `u --f_i--> v` (clause lists `Su`, `Sv`, the
core of `v`). -/
def predOK (Su : List (LCl F Con Rol)) (i : F) (Sv : List (LCl F Con Rol))
    (corev : List (LA F Con Rol)) : Bool :=
  Sv.all (fun l => !(l.1.all LA.isV && l.2.all LA.isV) ||
    let nb := (l.1 ++ corev).dedup
    (allFns PClause.bot (fun a => cands fr rr Su (up i a)) nb).all (fun prem =>
      !(injB nb prem) || subB (predRes i (toPC l) corev.toFinset prem) Su))

theorem predOK_sound {Su Sv : List (LCl F Con Rol)} {i : F} {corev : List (LA F Con Rol)}
    (h : predOK fr rr Su i Sv corev = true) :
    ∀ c ∈ (Sv.map toPC).toFinset, (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ corev.toFinset, prem a ∈ (Su.map toPC).toFinset ∧
      MaxIn (kmOrd fr rr) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ corev.toFinset) →
    Subsumed (predRes i c corev.toFinset prem) (Su.map toPC).toFinset := by
  intro c hc hneg hpos prem hp hinj
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
  have h1 := (List.all_eq_true.1 h) l hl
  have hV : (l.1.all LA.isV && l.2.all LA.isV) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun a ha => hneg a (List.mem_toFinset.2 ha), fun a ha => hpos a (List.mem_toFinset.2 ha)⟩
  rw [hV] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  let nb := (l.1 ++ corev).dedup
  have hnb : ∀ a, a ∈ nb ↔ a ∈ (toPC l).neg ∪ corev.toFinset := by
    intro a; simp [nb, toPC]
  have hc' : ∀ a ∈ nb, prem a ∈ cands fr rr Su (up i a) := by
    intro a ha
    obtain ⟨m, hm, hme, hmax⟩ := mem_S fr rr (hp a ((hnb a).1 ha))
    exact List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, hmax⟩, hme⟩
  obtain ⟨prem', hprem', hpeq⟩ := allFns_complete PClause.bot
    (fun a => cands fr rr Su (up i a)) nb prem hc'
  have h2 := (List.all_eq_true.1 h1) prem' hprem'
  have hinjB : injB nb prem' = true := by
    unfold injB
    refine List.all_eq_true.2 (fun a ha => List.all_eq_true.2 (fun b hbm => ?_))
    by_cases he : prem' a = prem' b
    · rw [hpeq a ha, hpeq b hbm] at he
      simp [hinj ((hnb a).1 ha) ((hnb b).1 hbm) he]
    · simp [he]
  rw [hinjB] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have hres : predRes i (toPC l) corev.toFinset prem' = predRes i (toPC l) corev.toFinset prem := by
    unfold predRes
    congr 1
    · exact Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hnb a).2 ha)])
    · congr 1
      exact Finset.biUnion_congr rfl (fun a ha => by rw [hpeq a ((hnb a).2 ha)])
  rw [← hres]
  exact subB_sound h2

end HyperCheck

/-! ## The whole check -/

/-- The Skolem index of an atom over `f_i(x)`. -/
def fOf : LA F Con Rol → Option F
  | .cn _ (.f i) => some i
  | .out _ (.f i) => some i
  | .inn _ (.f i) => some i
  | _ => none

theorem fOf_of_isF {a : LA F Con Rol} {i : F} (h : a.isF i = true) : fOf a = some i := by
  cases a with
  | cx _ => simp [LA.isF] at h
  | cn _ n => cases n <;> simp_all [LA.isF, fOf]
  | out _ n => cases n <;> simp_all [LA.isF, fOf]
  | inn _ n => cases n <;> simp_all [LA.isF, fOf]

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have : (a == x) = false := by simpa using hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

def OA.hasFB (a : OA F Con Rol) : Bool := a.hasF

def guardsB (j : ℕ) : OA F Con Rol → Bool
  | .out _ (.z k) => k == j
  | .inn _ (.z k) => k == j
  | _ => false

theorem guardsB_iff (j : ℕ) (g : OA F Con Rol) : guardsB j g = true ↔ g.guards j := by
  cases g with
  | cx _ => simp [guardsB, OA.guards]
  | cn _ t => cases t <;> simp [guardsB, OA.guards]
  | out _ t => cases t <;> simp [guardsB, OA.guards]
  | inn _ t => cases t <;> simp [guardsB, OA.guards]

def guardedB (oc : OClause F Con Rol) : Bool :=
  oc.body.all (fun a => !a.hasF) &&
    (oc.body ++ oc.head).all (fun a => match zOf a with
      | none => true
      | some j => oc.body.any (guardsB j))

theorem guardedB_sound {oc : OClause F Con Rol} (h : guardedB oc = true) : oc.Guarded := by
  simp only [guardedB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun a ha j hj => ?_⟩
  have h2 := h.2 a ha
  have hz : zOf a = some j := by simp [zOf, hj]
  rw [hz] at h2
  obtain ⟨g, hg, hgj⟩ := List.any_eq_true.1 h2
  exact ⟨g, hg, (guardsB_iff j g).1 hgj⟩

def oaInn : OA F Con Rol → Bool
  | .inn _ _ => true
  | _ => false

theorem noInn_of {oc : OClause F Con Rol} (h : (oc.body ++ oc.head).all (fun a => !oaInn a) = true) :
    oc.NoInn := by
  intro a ha R t hat
  have := (List.all_eq_true.1 h) a ha
  subst hat
  simp [oaInn] at this

namespace Snap

variable (s : Snap F Con Rol) (fr : F → ℕ) (rr : Rol → ℕ)

/-- Every successor edge, with its decoded target. -/
def edges (c : CtxD F Con Rol) : List (F × s.Ctx) :=
  c.succ.filterMap (fun p => (s.target p.2).map (fun v => (p.1, v)))

theorem edge_of_succ {u : s.Ctx} {i : F} {v : s.Ctx} (h : s.st.succ u i = some v) :
    (i, v) ∈ s.edges (s.ctx u) := by
  simp only [st, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hv⟩ := h
  exact List.mem_filterMap.2 ⟨(i, t), mem_of_lookup ht, by simp [hv]⟩

def coreOK (c : CtxD F Con Rol) : Bool := c.core.all (fun a => subB (unitC a) c.S)

def coreFactOK (c : CtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => (s.ctx e.2).core.all (fun a => subB (unitC (up e.1 a)) c.S))

/-- The ontology index covers every clause: an empty body is listed in
`empties`, any other clause sits at `hpos[k]` of the bucket of its first
body symbol. -/
def idxOK : Bool :=
  (List.range s.Oa.size).all (fun k => match s.Oa[k]? with
    | none => true
    | some oc => match oc.body with
      | [] => s.empties.contains k
      | b :: _ => match s.hpos[k]? with
        | some j => (s.hidx (osym b))[j]? == some k
        | none => false)

theorem idx_cover (h : s.idxOK = true) {k : ℕ} {oc : OClause F Con Rol}
    (hk : s.Oa[k]? = some oc) :
    (oc.body = [] → k ∈ s.empties) ∧ ∀ b rest, oc.body = b :: rest → k ∈ (s.hidx (osym b)).toList := by
  have hks : k < s.Oa.size := by
    rcases Nat.lt_or_ge k s.Oa.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at hk; exact absurd hk (by simp)
  have h1 := (List.all_eq_true.1 h) k (List.mem_range.2 hks)
  rw [hk] at h1
  refine ⟨fun hb => ?_, fun b rest hb => ?_⟩
  · simp only [hb] at h1; exact List.contains_iff_mem.1 h1
  · simp only [hb] at h1
    rcases hj : s.hpos[k]? with _ | j <;> rw [hj] at h1
    · exact absurd h1 (by simp)
    · simp only [beq_iff_eq] at h1
      exact Array.mem_toList_iff.2 (Array.mem_of_getElem? h1)

/-- Candidate ontology clauses for a context with maximal symbols `ms`. -/
def candsO (ms : List (Sym Con Rol)) : List ℕ := s.empties ++ ms.flatMap (fun x => (s.hidx x).toList)

def hyperAll (c : CtxD F Con Rol) : Bool :=
  let ms := (maxSyms fr rr c.S).dedup
  (s.candsO ms).all (fun k => match s.Oa[k]? with
    | some oc => hyperOK fr rr ms c.S oc
    | none => true)

theorem sym_in_max {S : List (LCl F Con Rol)} {σ : ℕ → NT F}
    {prem : LA F Con Rol → PClause (LA F Con Rol)} {oc : OClause F Con Rol}
    (hp : ∀ a ∈ instBody σ oc, prem a ∈ (S.map toPC).toFinset ∧ MaxIn (kmOrd fr rr) (prem a) a)
    {b : OA F Con Rol} (hb : b ∈ oc.body) : osym b ∈ maxSyms fr rr S := by
  obtain ⟨l, hl, -, hmax⟩ := mem_S fr rr (hp _ (List.mem_toFinset.2 (List.mem_map_of_mem hb)))
  rw [← lsym_inst σ b]
  exact List.mem_flatMap.2 ⟨l, hl, List.mem_map_of_mem (List.mem_filter.2
    ⟨(List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hmax).1), hmax⟩)⟩

theorem hyperAll_sound (hidx : s.idxOK = true) {c : CtxD F Con Rol}
    (h : s.hyperAll fr rr c = true) {oc : OClause F Con Rol} (hoc : oc ∈ s.O) (hg : oc.Guarded)
    (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hp : ∀ a ∈ instBody σ oc, prem a ∈ (c.S.map toPC).toFinset ∧ MaxIn (kmOrd fr rr) (prem a) a)
    (hinj : Set.InjOn prem ↑(instBody σ oc)) :
    Subsumed (hyperRes σ oc prem) (c.S.map toPC).toFinset := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hoc
  have hk' : s.Oa[k]? = some oc := by rw [← Array.getElem?_toList]; exact hk
  have hc := s.idx_cover hidx hk'
  have hkc : k ∈ s.candsO (maxSyms fr rr c.S).dedup := by
    unfold candsO
    rcases hb : oc.body with _ | ⟨b, rest⟩
    · exact List.mem_append_left _ (hc.1 hb)
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨osym b, ?_, hc.2 b rest hb⟩)
      exact List.mem_dedup.2 (sym_in_max fr rr hp (by rw [hb]; exact List.mem_cons_self))
  have h1 := (List.all_eq_true.1 h) k hkc
  rw [hk'] at h1
  exact hyperOK_sound fr rr hg (fun x hx => List.mem_dedup.2 hx) h1 σ prem hp hinj

def predAll (c : CtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => predOK fr rr c.S e.1 (s.ctx e.2).S (s.ctx e.2).core)

def rsuccAll (c : CtxD F Con Rol) : Bool :=
  c.S.all (fun l => l.2.all (fun a => match a with
    | .cx B => !(maxB fr rr l a) ||
        (s.edges c).all (fun e => subB (hyp (.cn B .y)) (s.ctx e.2).S)
    | _ => true))

def noOfferShapeB (c : CtxD F Con Rol) : Bool :=
  c.S.all (fun l => l.2.all (fun a => !isInnF a && !isOutY a))

/-- Succ closure modulo covering clauses for one context. -/
def succAll (u : s.Ctx) : Bool :=
  (s.ctx u).S.all (fun l => l.2.all (fun a => !(maxB fr rr l a) ||
    match fOf a with
    | none => true
    | some i => match s.st.succ u i with
      | none => false
      | some v => decide (Subsumed (hyp (down a)) (s.st.S v)) ||
          decide (∃ d ∈ s.st.S v,
            SuccCovers (fun _ => kmOrd fr rr) s.st u i v (toPC l) a d)))

def shapeOK (c : CtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => !(s.ctx e.2).root) &&
  c.core.all LA.isV &&
  (if c.root then c.S.all (fun l => l.1.isEmpty && l.2.all (fun a => !a.isY))
   else c.S.all (fun l => l.1.all LA.isV))

/-- **The checker.** -/
def check : Bool :=
  s.O.all guardedB && s.idxOK &&
  (List.finRange s.ctxs.size).all (fun u =>
    let c := s.ctx u
    coreOK c && s.coreFactOK c && s.hyperAll fr rr c && s.predAll fr rr c &&
      s.succAll fr rr u && s.shapeOK c) &&
  ((List.finRange s.ctxs.size).all (fun u => s.rsuccAll fr rr (s.ctx u)) ||
    (s.O.all (fun oc => (oc.body ++ oc.head).all (fun a => !oaInn a)) &&
      (List.finRange s.ctxs.size).all (fun u => noOfferShapeB (s.ctx u))))

theorem mem_st_S {u : s.Ctx} {c : PClause (LA F Con Rol)} (h : c ∈ s.st.S u) :
    ∃ l ∈ (s.ctx u).S, toPC l = c := List.mem_map.1 (List.mem_toFinset.1 h)

variable [Fintype F] [Fintype Con] [Fintype Rol]

/-- **Soundness of the checker**: an accepted snapshot meets `Cert.StateOK`
with KM's order. -/
theorem check_sound (h : s.check fr rr = true) :
    StateOK s.O s.st (fun _ => kmOrd fr rr) s.isRoot := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, hidx⟩, hall⟩, hoff⟩ := h
  have hgd : ∀ oc ∈ s.O, oc.Guarded := fun oc hoc => guardedB_sound (hg oc hoc)
  have hu : ∀ u : s.Ctx, coreOK (s.ctx u) = true ∧ s.coreFactOK (s.ctx u) = true ∧
      s.hyperAll fr rr (s.ctx u) = true ∧ s.predAll fr rr (s.ctx u) = true ∧
      s.succAll fr rr u = true ∧ s.shapeOK (s.ctx u) = true := by
    intro u
    have := hall u (List.mem_finRange u)
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hshape : ∀ u : s.Ctx, ((s.edges (s.ctx u)).all (fun e => !(s.ctx e.2).root) = true) ∧
      (s.ctx u).core.all LA.isV = true ∧
      (if (s.ctx u).root then (s.ctx u).S.all (fun l => l.1.isEmpty && l.2.all (fun a => !a.isY))
        else (s.ctx u).S.all (fun l => l.1.all LA.isV)) = true := by
    intro u
    have := (hu u).2.2.2.2.2
    simp only [shapeOK, Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- the closure fields shared by both variants
  have hcore : ∀ v, ∀ a ∈ s.st.core v, Subsumed (unitC a) (s.st.S v) := by
    intro v a ha
    have := (hu v).1
    simp only [coreOK, List.all_eq_true] at this
    exact subB_sound (this a (List.mem_toFinset.1 ha))
  have hhyper : ∀ v, ∀ oc ∈ s.O, ∀ (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol)),
      (∀ a ∈ instBody σ oc, prem a ∈ s.st.S v ∧ MaxIn (kmOrd fr rr) (prem a) a) →
      Set.InjOn prem ↑(instBody σ oc) → Subsumed (hyperRes σ oc prem) (s.st.S v) := by
    intro v oc hoc σ prem hp hinj
    exact s.hyperAll_sound fr rr hidx (hu v).2.2.1 hoc (hgd oc hoc) σ prem hp hinj
  have hpred : ∀ u i v, s.st.succ u i = some v → ∀ c ∈ s.st.S v,
      (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
      ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
      (∀ a ∈ c.neg ∪ s.st.core v, prem a ∈ s.st.S u ∧ MaxIn (kmOrd fr rr) (prem a) (up i a)) →
      Set.InjOn prem ↑(c.neg ∪ s.st.core v) →
      Subsumed (predRes i c (s.st.core v) prem) (s.st.S u) := by
    intro u i v hs c hc hn hpos prem hp hinj
    have := (hu u).2.2.2.1
    simp only [predAll, List.all_eq_true] at this
    exact predOK_sound fr rr (this (i, v) (s.edge_of_succ hs)) c hc hn hpos prem hp hinj
  have hcf : ∀ u i v, s.st.succ u i = some v → ∀ a ∈ s.st.core v,
      Subsumed (unitC (up i a)) (s.st.S u) := by
    intro u i v hs a ha
    have := (hu u).2.1
    simp only [coreFactOK, List.all_eq_true] at this
    exact subB_sound (this (i, v) (s.edge_of_succ hs) a (List.mem_toFinset.1 ha))
  have hsucc : SuccCov s.st (fun _ => kmOrd fr rr) := by
    intro u c hc i a ha hmax
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hu u).2.2.2.2.1
    simp only [succAll, List.all_eq_true] at this
    have h1 := this l hl a (List.mem_toFinset.1 hmax.1)
    rw [(maxB_iff fr rr l a).2 hmax, fOf_of_isF ha] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    rcases hv : s.st.succ u i with _ | v
    · rw [hv] at h1; exact absurd h1 (by simp)
    · rw [hv] at h1
      refine ⟨v, rfl, ?_⟩
      rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
      · exact covers_of_hyp hc ha hmax (of_decide_eq_true h2)
      · exact of_decide_eq_true h2
  refine ⟨fun _ a => kmOrd_irrefl fr rr a, fun _ a b c h1 h2 => kmOrd_trans fr rr h1 h2,
    fun _ a b hab hb => kmOrd_down fr rr hab hb, ?_, hgd, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hoff with hrs | ⟨hni, hno⟩
    · left
      refine ⟨hcore, hhyper, hsucc, ?_, hpred, hcf⟩
      intro u c hc B hmax i v hs
      obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
      have := hrs u (List.mem_finRange u)
      simp only [rsuccAll, List.all_eq_true] at this
      have h1 := this l hl (.cx B) (List.mem_toFinset.1 hmax.1)
      simp only [(maxB_iff fr rr l (.cx B)).2 hmax, Bool.not_true, Bool.false_or,
        List.all_eq_true] at h1
      exact subB_sound (h1 (i, v) (s.edge_of_succ hs))
    · right
      refine ⟨⟨hcore, hhyper, hsucc, hpred, hcf⟩, ⟨?_, ?_⟩, fun oc hoc => noInn_of (List.all_eq_true.2 (hni oc hoc))⟩
      · intro v c hc a ha
        obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
        have := hno v (List.mem_finRange v)
        simp only [noOfferShapeB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact (this l hl a (List.mem_toFinset.1 ha)).1
      · intro v c hc a ha
        obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
        have := hno v (List.mem_finRange v)
        simp only [noOfferShapeB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact (this l hl a (List.mem_toFinset.1 ha)).2
  · intro q hq u i hs
    have := (hshape u).1
    simp only [List.all_eq_true, Bool.not_eq_true'] at this
    have h1 := this (i, q) (s.edge_of_succ hs)
    simp only [isRoot] at hq
    rw [hq] at h1
    exact Bool.noConfusion h1
  · intro q hq c hc
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hshape q).2.2
    simp only [isRoot] at hq
    simp only [hq, if_true, List.all_eq_true, Bool.and_eq_true] at this
    have h1 := (this l hl).1
    simp only [List.isEmpty_iff] at h1
    simp [toPC, h1]
  · intro q hq c hc a ha
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hshape q).2.2
    simp only [isRoot] at hq
    simp only [hq, if_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact (this l hl).2 a (List.mem_toFinset.1 ha)
  · intro v hv c hc a ha
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hshape v).2.2
    simp only [isRoot] at hv
    simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.false_eq_true, if_false, List.all_eq_true] at this
    exact this l hl a (List.mem_toFinset.1 ha)
  · intro v a ha
    have := (hshape v).2.1
    simp only [List.all_eq_true] at this
    exact this a (List.mem_toFinset.1 ha)

end Snap

end ContextCalculus.CBAlg.Check

/-! ## Readouts of an accepted snapshot -/

namespace ContextCalculus.CBAlg.Check.Snap

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.CBAlg.Cert

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [Fintype F] [Fintype Con] [Fintype Rol] (s : Snap F Con Rol) (fr : F → ℕ) (rr : Rol → ℕ)

/-- **No entailed subsumption is missing.**  In an accepted snapshot, if the
ontology entails `A ⊑ B` then every root context whose core holds `A(x)`
holds the empty clause or the unit `→ B(x)`. -/
theorem check_entails (h : s.check fr rr = true) {q : s.Ctx} (hq : (s.ctx q).root = true)
    {A : Con} (hA : LA.cx A ∈ (s.ctx q).core) {B : Con} (hE : Entails s.O A B) :
    PClause.bot ∈ s.st.S q ∨ unitC (.cx B) ∈ s.st.S q := by
  by_contra hno
  push_neg at hno
  exact cert_not_entails (s.check_sound fr rr h) hq hno.1 (List.mem_toFinset.2 hA)
    (fun a ha => kmOrd_min fr rr B a ha) hno.2 hE

/-- **No unsatisfiable class is missing.** -/
theorem check_unsat (h : s.check fr rr = true) {q : s.Ctx} (hq : (s.ctx q).root = true)
    {A : Con} (hA : LA.cx A ∈ (s.ctx q).core) (hU : Unsat s.O A) :
    PClause.bot ∈ s.st.S q := by
  by_contra hbot
  exact cert_sat (s.check_sound fr rr h) hq hbot (List.mem_toFinset.2 hA) hU

/-- **Consistency.**  A root without the empty clause makes the ontology
consistent. -/
theorem check_consistent (h : s.check fr rr = true) {q : s.Ctx} (hq : (s.ctx q).root = true)
    (hbot : PClause.bot ∉ s.st.S q) : Consistent s.O :=
  cert_consistent (s.check_sound fr rr h) hq hbot

end ContextCalculus.CBAlg.Check.Snap
