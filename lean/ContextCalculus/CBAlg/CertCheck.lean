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

variable (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool)

def lex3B (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

theorem lex3B_iff (a b : ℕ × ℕ × ℕ) : lex3B a b = true ↔ lex3 a b := by
  simp [lex3B, lex3]

def tieB (a b : LA F Con Rol) : Bool :=
  match conOf a, conOf b with
  | some A, some B => ct A B
  | some _, none => true
  | none, some _ => false
  | none, none => lex3B (rkey fr rr a) (rkey fr rr b)

theorem tieB_iff (a b : LA F Con Rol) :
    tieB fr rr ct a b = true ↔ tie fr rr (fun A B => ct A B = true) a b := by
  unfold tieB tie
  rcases conOf a with _ | A <;> rcases conOf b with _ | B <;>
    simp [incomparable, lex3B_iff]

/-- KM's strict literal order (`Cert.kmOrd`) as a Boolean function. -/
def ltB (a b : LA F Con Rol) : Bool :=
  (pr (fun _ => true) (fun _ => true) a && !pr (fun _ => true) (fun _ => true) b) ||
    (!pr (fun _ => true) (fun _ => true) a && !pr (fun _ => true) (fun _ => true) b &&
      (mt fr a < mt fr b || (mt fr a == mt fr b && tieB fr rr ct a b)))

theorem ltB_iff (a b : LA F Con Rol) : ltB fr rr ct a b = true ↔ kmOrdT fr rr ct a b := by
  unfold ltB kmOrdT rustLt
  rw [← tieB_iff]
  cases pr (fun _ => true) (fun _ => true) a <;> cases pr (fun _ => true) (fun _ => true) b <;>
    simp

instance kmOrd_dec : DecidableRel (kmOrdT fr rr ct) :=
  fun a b => decidable_of_iff _ (ltB_iff fr rr ct a b)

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

variable (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool)

/-- `a` is a maximal head atom of the list clause `l`. -/
def maxB (l : LCl F Con Rol) (a : LA F Con Rol) : Bool :=
  l.2.contains a && l.2.all (fun b => !ltB fr rr ct a b)

theorem maxB_iff (l : LCl F Con Rol) (a : LA F Con Rol) :
    maxB fr rr ct l a = true ↔ MaxIn (kmOrdT fr rr ct) (toPC l) a := by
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

/-! ## Premise choices by depth-first search with subsumption pruning

Hyper and Pred ask that the resolvent of *every* choice of premises be
subsumed.  The resolvent grows with every premise added, so once the part
built so far is subsumed, every completion is: the search stops there. -/

def unionC (c d : PClause (LA F Con Rol)) : PClause (LA F Con Rol) := ⟨c.neg ∪ d.neg, c.pos ∪ d.pos⟩

/-- `k a p` is the contribution of premise `p` for atom `a`; every atom comes
with its candidate premises. -/
def dfsOK (sub : PClause (LA F Con Rol) → Bool)
    (k : LA F Con Rol → PClause (LA F Con Rol) → PClause (LA F Con Rol)) :
    List (LA F Con Rol × List (PClause (LA F Con Rol))) → PClause (LA F Con Rol) → Bool
  | [], acc => sub acc
  | x :: l, acc => sub acc || x.2.all (fun p => dfsOK sub k l (unionC acc (k x.1 p)))

theorem subsumed_mono {S : Finset (PClause (LA F Con Rol))} {c c' : PClause (LA F Con Rol)}
    (h : Subsumed c S) (hn : c.neg ⊆ c'.neg) (hp : c.pos ⊆ c'.pos) : Subsumed c' S := by
  obtain ⟨d, hd, h1, h2⟩ := h
  exact ⟨d, hd, h1.trans hn, h2.trans hp⟩

theorem dfsOK_sound {sub : PClause (LA F Con Rol) → Bool} {T : Finset (PClause (LA F Con Rol))}
    (hsub : ∀ c, sub c = true → Subsumed c T)
    {k : LA F Con Rol → PClause (LA F Con Rol) → PClause (LA F Con Rol)} :
    ∀ (l : List (LA F Con Rol × List (PClause (LA F Con Rol)))) (acc : PClause (LA F Con Rol)),
    dfsOK sub k l acc = true → ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ x ∈ l, prem x.1 ∈ x.2) → ∀ c' : PClause (LA F Con Rol), acc.neg ⊆ c'.neg → acc.pos ⊆ c'.pos →
    (∀ x ∈ l, (k x.1 (prem x.1)).neg ⊆ c'.neg ∧ (k x.1 (prem x.1)).pos ⊆ c'.pos) →
    Subsumed c' T
  | [], acc, h, _, _, c', hn, hp, _ => subsumed_mono (hsub _ h) hn hp
  | x :: l, acc, h, prem, hprem, c', hn, hp, hk => by
    rcases Bool.or_eq_true_iff.1 h with h1 | h1
    · exact subsumed_mono (hsub _ h1) hn hp
    · have h2 := (List.all_eq_true.1 h1) (prem x.1) (hprem x List.mem_cons_self)
      have hkx := hk x List.mem_cons_self
      exact dfsOK_sound hsub l _ h2 prem (fun y hy => hprem y (List.mem_cons_of_mem _ hy)) c'
        (Finset.union_subset hn hkx.1) (Finset.union_subset hp hkx.2)
        (fun y hy => hk y (List.mem_cons_of_mem _ hy))

/-! ### A subsumption index: clauses by their first head atom -/

/-- Finset inclusion, decided by running through the first set. -/
def inclB {α : Type} [DecidableEq α] (s t : Finset α) : Bool :=
  @decide (∀ a ∈ s, a ∈ t) Finset.decidableDforallFinset

theorem inclB_iff {α : Type} [DecidableEq α] {s t : Finset α} : inclB s t = true ↔ s ⊆ t := by
  unfold inclB; rw [decide_eq_true_iff]; exact Iff.rfl

section SubIdx

variable [Hashable (LA F Con Rol)]

abbrev STab (F Con Rol : Type) :=
  Std.HashMap ℕ (List (LA F Con Rol × PClause (LA F Con Rol))) × List (PClause (LA F Con Rol))

def hkeyS (a : LA F Con Rol) : ℕ := (hash a).toNat

def mkSubH (S : List (LCl F Con Rol)) : STab F Con Rol :=
  S.foldl (fun t l => match l.2 with
    | [] => (t.1, toPC l :: t.2)
    | a :: _ => (t.1.insert (hkeyS a) ((a, toPC l) :: t.1.getD (hkeyS a) []), t.2)) (∅, [])

def subH (t : STab F Con Rol) (c : PClause (LA F Con Rol)) : Bool :=
  t.2.any (fun d => inclB d.neg c.neg && inclB d.pos c.pos) ||
  @decide (∃ a ∈ c.pos, ∃ d ∈ t.1.getD (hkeyS a) [], inclB d.2.neg c.neg = true ∧ inclB d.2.pos c.pos = true)
    Finset.decidableExistsAndFinset

/-- Every entry of the index is a clause of `S`. -/
def STabIn (S : List (LCl F Con Rol)) (t : STab F Con Rol) : Prop :=
  (∀ d ∈ t.2, d ∈ (S.map toPC).toFinset) ∧ ∀ k, ∀ x ∈ t.1.getD k [], x.2 ∈ (S.map toPC).toFinset

theorem mkSubH_in_aux (S : List (LCl F Con Rol)) :
    ∀ (R : List (LCl F Con Rol)) (t : STab F Con Rol), (∀ l ∈ R, l ∈ S) → STabIn S t →
      STabIn S (R.foldl (fun t l => match l.2 with
        | [] => (t.1, toPC l :: t.2)
        | a :: _ => (t.1.insert (hkeyS a) ((a, toPC l) :: t.1.getD (hkeyS a) []), t.2)) t)
  | [], _, _, h => h
  | l :: R, t, hR, h => by
    simp only [List.foldl_cons]
    apply mkSubH_in_aux S R _ (fun m hm => hR m (List.mem_cons_of_mem _ hm))
    have hl : toPC l ∈ (S.map toPC).toFinset :=
      List.mem_toFinset.2 (List.mem_map_of_mem (hR l List.mem_cons_self))
    rcases hh : l.2 with _ | ⟨a, rest⟩
    · exact ⟨fun d hd => by
        rcases List.mem_cons.1 hd with rfl | hd'
        · exact hl
        · exact h.1 d hd', h.2⟩
    · refine ⟨h.1, fun k x hx => ?_⟩
      simp only at hx
      rw [Std.HashMap.getD_insert] at hx
      split_ifs at hx with hk
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact hl
        · exact h.2 _ x hx'
      · exact h.2 k x hx

theorem mkSubH_in (S : List (LCl F Con Rol)) : STabIn S (mkSubH S) :=
  mkSubH_in_aux S S (∅, []) (fun _ h => h) ⟨by simp, fun k x hx => by simp at hx⟩

theorem subH_sound {S : List (LCl F Con Rol)} {t : STab F Con Rol} (ht : STabIn S t)
    {c : PClause (LA F Con Rol)} (h : subH t c = true) : Subsumed c (S.map toPC).toFinset := by
  unfold subH at h
  rcases Bool.or_eq_true_iff.1 h with h1 | h1
  · obtain ⟨d, hd, hdc⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, inclB_iff] at hdc
    exact ⟨d, ht.1 d hd, hdc.1, hdc.2⟩
  · obtain ⟨a, -, d, hd, h2, h3⟩ := @of_decide_eq_true _ Finset.decidableExistsAndFinset h1
    exact ⟨d.2, ht.2 _ d hd, inclB_iff.1 h2, inclB_iff.1 h3⟩

end SubIdx

section HyperCheck

variable (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool)

def maxSyms (S : List (LCl F Con Rol)) : List (Sym Con Rol) :=
  S.flatMap (fun l => (l.2.filter (maxB fr rr ct l)).map lsym)

def cands (S : List (LCl F Con Rol)) (a : LA F Con Rol) : List (PClause (LA F Con Rol)) :=
  (S.filter (fun l => maxB fr rr ct l a)).map toPC

/-! ### A table of candidate premises: clauses grouped by maximal head atom -/

def insT (a : LA F Con Rol) (p : PClause (LA F Con Rol)) :
    List (LA F Con Rol × List (PClause (LA F Con Rol))) → List (LA F Con Rol × List (PClause (LA F Con Rol)))
  | [] => [(a, [p])]
  | (b, ps) :: t => if a = b then (b, p :: ps) :: t else (b, ps) :: insT a p t

def getT (a : LA F Con Rol) :
    List (LA F Con Rol × List (PClause (LA F Con Rol))) → List (PClause (LA F Con Rol))
  | [] => []
  | (b, ps) :: t => if a = b then ps else getT a t

theorem getT_insT (a b : LA F Con Rol) (p : PClause (LA F Con Rol)) :
    ∀ T, getT b (insT a p T) = if b = a then p :: getT b T else getT b T
  | [] => by by_cases h : b = a <;> simp [insT, getT, h]
  | (c, ps) :: t => by
    by_cases hac : a = c
    · subst hac
      by_cases h : b = a <;> simp [insT, getT, h]
    · by_cases hbc : b = c
      · subst hbc
        have : ¬ b = a := fun h => hac h.symm
        simp [insT, getT, hac, this]
      · simp only [insT, hac, if_false, getT, hbc]
        exact getT_insT a b p t

/-- Insert `p` under each atom of `as`. -/
def insAll (p : PClause (LA F Con Rol)) (as : List (LA F Con Rol))
    (T : List (LA F Con Rol × List (PClause (LA F Con Rol)))) :
    List (LA F Con Rol × List (PClause (LA F Con Rol))) :=
  as.foldl (fun T a => insT a p T) T

theorem getT_insAll_mono (p : PClause (LA F Con Rol)) (b : LA F Con Rol) :
    ∀ (as : List (LA F Con Rol)) T, ∀ x ∈ getT b T, x ∈ getT b (insAll p as T)
  | [], _, x, hx => hx
  | a :: as, T, x, hx => by
    unfold insAll at *
    simp only [List.foldl_cons]
    apply getT_insAll_mono p b as
    rw [getT_insT]
    split_ifs <;> simp [hx]

theorem getT_insAll_mem (p : PClause (LA F Con Rol)) (b : LA F Con Rol) :
    ∀ (as : List (LA F Con Rol)) T, b ∈ as → p ∈ getT b (insAll p as T)
  | [], _, h => absurd h (by simp)
  | a :: as, T, h => by
    unfold insAll
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · apply getT_insAll_mono p b as
      rw [getT_insT]; simp
    · exact getT_insAll_mem p b as _ h'

/-- The candidate table of a clause list. -/
def mkTab (S : List (LCl F Con Rol)) : List (LA F Con Rol × List (PClause (LA F Con Rol))) :=
  S.foldl (fun T l => insAll (toPC l) (l.2.filter (maxB fr rr ct l)) T) []

theorem mkTab_mono_aux (b : LA F Con Rol) :
    ∀ (S : List (LCl F Con Rol)) T, ∀ x ∈ getT b T,
      x ∈ getT b (S.foldl (fun T l => insAll (toPC l) (l.2.filter (maxB fr rr ct l)) T) T)
  | [], _, _, hx => hx
  | l :: S, T, x, hx => by
    simp only [List.foldl_cons]
    exact mkTab_mono_aux b S _ x (getT_insAll_mono _ b _ T x hx)

theorem mem_mkTab_aux (a : LA F Con Rol) :
    ∀ (S : List (LCl F Con Rol)) T, ∀ l ∈ S, maxB fr rr ct l a = true →
      toPC l ∈ getT a (S.foldl (fun T l => insAll (toPC l) (l.2.filter (maxB fr rr ct l)) T) T)
  | [], _, _, h, _ => absurd h (by simp)
  | m :: S, T, l, hl, hm => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hl with rfl | hl'
    · apply mkTab_mono_aux
      apply getT_insAll_mem
      exact List.mem_filter.2 ⟨List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hm).1, hm⟩
    · exact mem_mkTab_aux a S _ l hl' hm

theorem mem_mkTab {S : List (LCl F Con Rol)} {l : LCl F Con Rol} {a : LA F Con Rol} (hl : l ∈ S)
    (hm : maxB fr rr ct l a = true) : toPC l ∈ getT a (mkTab fr rr ct S) :=
  mem_mkTab_aux fr rr ct a S [] l hl hm

/-! ### The same table in a hash map (keyed by the atom's hash, exact by the
atom stored with each clause) -/

section Hash

variable [Hashable (LA F Con Rol)]

abbrev HTab (F Con Rol : Type) := Std.HashMap ℕ (List (LA F Con Rol × PClause (LA F Con Rol)))

def hkey (a : LA F Con Rol) : ℕ := (hash a).toNat

def insH (m : HTab F Con Rol) (a : LA F Con Rol) (p : PClause (LA F Con Rol)) : HTab F Con Rol :=
  m.insert (hkey a) ((a, p) :: m.getD (hkey a) [])

def getH (m : HTab F Con Rol) (a : LA F Con Rol) : List (PClause (LA F Con Rol)) :=
  ((m.getD (hkey a) []).filter (fun x => decide (x.1 = a))).map (·.2)

theorem insH_mono (m : HTab F Con Rol) (a : LA F Con Rol) (p : PClause (LA F Con Rol)) (k : ℕ)
    {x : LA F Con Rol × PClause (LA F Con Rol)} (hx : x ∈ m.getD k []) : x ∈ (insH m a p).getD k [] := by
  unfold insH
  rw [Std.HashMap.getD_insert]
  split_ifs with h
  · have : hkey a = k := by simpa using h
    subst this; exact List.mem_cons_of_mem _ hx
  · exact hx

theorem insH_mem (m : HTab F Con Rol) (a : LA F Con Rol) (p : PClause (LA F Con Rol)) :
    (a, p) ∈ (insH m a p).getD (hkey a) [] := by
  unfold insH
  rw [Std.HashMap.getD_insert]
  simp

def mkTabH (S : List (LCl F Con Rol)) : HTab F Con Rol :=
  S.foldl (fun m l => (l.2.filter (maxB fr rr ct l)).foldl (fun m a => insH m a (toPC l)) m) ∅

theorem foldl_insH_mono (p : PClause (LA F Con Rol)) (k : ℕ) {x : LA F Con Rol × PClause (LA F Con Rol)} :
    ∀ (as : List (LA F Con Rol)) (m : HTab F Con Rol), x ∈ m.getD k [] →
      x ∈ (as.foldl (fun m a => insH m a p) m).getD k []
  | [], _, h => h
  | a :: as, m, h => by
    simp only [List.foldl_cons]
    exact foldl_insH_mono p k as _ (insH_mono m a p k h)

theorem foldl_insH_mem (p : PClause (LA F Con Rol)) (b : LA F Con Rol) :
    ∀ (as : List (LA F Con Rol)) (m : HTab F Con Rol), b ∈ as →
      (b, p) ∈ (as.foldl (fun m a => insH m a p) m).getD (hkey b) []
  | [], _, h => absurd h (by simp)
  | a :: as, m, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact foldl_insH_mono p _ as _ (insH_mem m b p)
    · exact foldl_insH_mem p b as _ h'

theorem mkTabH_aux (a : LA F Con Rol) :
    ∀ (S : List (LCl F Con Rol)) (m : HTab F Con Rol), ∀ k, ∀ x, x ∈ m.getD k [] →
      x ∈ (S.foldl (fun m l => (l.2.filter (maxB fr rr ct l)).foldl (fun m a => insH m a (toPC l)) m) m).getD k []
  | [], _, _, _, h => h
  | l :: S, m, k, x, h => by
    simp only [List.foldl_cons]
    exact mkTabH_aux a S _ k x (foldl_insH_mono _ k _ m h)

theorem mem_mkTabH_aux (a : LA F Con Rol) :
    ∀ (S : List (LCl F Con Rol)) (m : HTab F Con Rol), ∀ l ∈ S, maxB fr rr ct l a = true →
      (a, toPC l) ∈ (S.foldl (fun m l => (l.2.filter (maxB fr rr ct l)).foldl
        (fun m a => insH m a (toPC l)) m) m).getD (hkey a) []
  | [], _, _, h, _ => absurd h (by simp)
  | n :: S, m, l, hl, hm => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hl with rfl | hl'
    · apply mkTabH_aux fr rr ct a
      exact foldl_insH_mem _ a _ m
        (List.mem_filter.2 ⟨List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hm).1, hm⟩)
    · exact mem_mkTabH_aux a S _ l hl' hm

theorem mem_mkTabH {S : List (LCl F Con Rol)} {l : LCl F Con Rol} {a : LA F Con Rol} (hl : l ∈ S)
    (hm : maxB fr rr ct l a = true) : toPC l ∈ getH (mkTabH fr rr ct S) a := by
  unfold getH
  exact List.mem_map.2 ⟨(a, toPC l), List.mem_filter.2 ⟨mem_mkTabH_aux fr rr ct a S ∅ l hl hm,
    by simp⟩, rfl⟩

end Hash

def injB {β : Type} [DecidableEq β] (ib : List (LA F Con Rol)) (prem : LA F Con Rol → β) : Bool :=
  ib.all (fun a => ib.all (fun b => !decide (prem a = prem b) || decide (a = b)))

/-- Hyper closure of one context for one ontology clause. -/
def hyperOK (ms : List (Sym Con Rol)) (S : List (LCl F Con Rol))
    (look : LA F Con Rol → List (PClause (LA F Con Rol))) (sub : PClause (LA F Con Rol) → Bool)
    (oc : OClause F Con Rol) : Bool :=
  oc.body.any (fun b => !(ms.contains (osym b))) ||
  (allFns NT.y (fun _ => termsOf S) (varsOf oc)).all (fun σ =>
    let ib := (oc.body.map (inst σ)).dedup
    dfsOK sub (fun a p => ⟨p.neg, p.pos.erase a⟩) (ib.map (fun a => (a, look a)))
      ⟨∅, instHead σ oc⟩)

theorem mem_S {S : List (LCl F Con Rol)} {c : PClause (LA F Con Rol)} {a : LA F Con Rol}
    (h : c ∈ (S.map toPC).toFinset ∧ MaxIn (kmOrdT fr rr ct) c a) :
    ∃ l ∈ S, toPC l = c ∧ maxB fr rr ct l a = true := by
  obtain ⟨hc, hm⟩ := h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
  exact ⟨l, hl, rfl, (maxB_iff fr rr ct l a).2 hm⟩

theorem hyperOK_sound {ms : List (Sym Con Rol)} {S : List (LCl F Con Rol)}
    {oc : OClause F Con Rol} (hg : oc.Guarded)
    (hms : ∀ x ∈ maxSyms fr rr ct S, x ∈ ms) {look : LA F Con Rol → List (PClause (LA F Con Rol))}
    (htab : ∀ l ∈ S, ∀ a, maxB fr rr ct l a = true → toPC l ∈ look a)
    {sub : PClause (LA F Con Rol) → Bool} (hsub : ∀ c, sub c = true → Subsumed c (S.map toPC).toFinset)
    (h : hyperOK ms S look sub oc = true) (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hp : ∀ a ∈ instBody σ oc, prem a ∈ (S.map toPC).toFinset ∧ MaxIn (kmOrdT fr rr ct) (prem a) a)
    (hinj : Set.InjOn prem ↑(instBody σ oc)) :
    Subsumed (hyperRes σ oc prem) (S.map toPC).toFinset := by
  have hb : ∀ b ∈ oc.body, inst σ b ∈ instBody σ oc := fun b hb =>
    List.mem_toFinset.2 (List.mem_map_of_mem hb)
  unfold hyperOK at h
  rcases Bool.or_eq_true_iff.1 h with hq | hall
  · exfalso
    obtain ⟨b, hbm, hsym⟩ := List.any_eq_true.1 hq
    obtain ⟨l, hl, -, hmax⟩ := mem_S fr rr ct (hp _ (hb b hbm))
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
      obtain ⟨l, hl, -, hmax⟩ := mem_S fr rr ct (hp _ (hb g hgm))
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
    have hc : ∀ a ∈ ib, prem a ∈ look a := by
      intro a ha
      obtain ⟨l, hl, hle, hmax⟩ := mem_S fr rr ct (hp a ((hib a).1 ha))
      rw [← hle]; exact htab l hl a hmax
    have h1 := (List.all_eq_true.1 hall) σ' hσ'
    refine dfsOK_sound hsub _ _ h1 prem (fun x hx => ?_) _ (by simp) ?_ (fun x hx => ?_)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact hc a ha
    · show instHead σ' oc ⊆ _
      rw [hIH]; exact Finset.subset_union_right
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have ha' := (hib a).1 ha
      exact ⟨Finset.subset_biUnion_of_mem (fun a => (prem a).neg) ha',
        (Finset.subset_biUnion_of_mem (fun a => (prem a).pos.erase a) ha').trans Finset.subset_union_left⟩

/-! ## Pred -/

/-- Pred closure for one function-free clause `l` of the successor (`cd`
the successor's core, deduplicated). -/
def predCl (look : LA F Con Rol → List (PClause (LA F Con Rol)))
    (sub : PClause (LA F Con Rol) → Bool) (i : F) (cd : List (LA F Con Rol)) (l : LCl F Con Rol) : Bool :=
  let nb := l.1.dedup.filter (fun a => !cd.contains a) ++ cd
  dfsOK sub (fun a p => ⟨p.neg, p.pos.erase (up i a)⟩)
    (nb.map (fun a => (a, look (up i a)))) ⟨∅, (toPC l).pos.image (up i)⟩

/-- Pred closure of one edge `u --f_i--> v` (clause lists `Su`, `Sv`, the
core of `v`). -/
def predOK (Su : List (LCl F Con Rol)) (look : LA F Con Rol → List (PClause (LA F Con Rol)))
    (sub : PClause (LA F Con Rol) → Bool)
    (i : F) (Sv : List (LCl F Con Rol)) (corev : List (LA F Con Rol)) : Bool :=
  let cd := corev.dedup
  Sv.all (fun l => !(l.1.all LA.isV && l.2.all LA.isV) || predCl look sub i cd l)

theorem predCl_sound {Su : List (LCl F Con Rol)} {i : F} {corev : List (LA F Con Rol)}
    {look : LA F Con Rol → List (PClause (LA F Con Rol))}
    (htab : ∀ l ∈ Su, ∀ a, maxB fr rr ct l a = true → toPC l ∈ look a)
    {sub : PClause (LA F Con Rol) → Bool} (hsub : ∀ c, sub c = true → Subsumed c (Su.map toPC).toFinset)
    {l : LCl F Con Rol} (h1 : predCl look sub i corev.dedup l = true)
    (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hp : ∀ a ∈ (toPC l).neg ∪ corev.toFinset, prem a ∈ (Su.map toPC).toFinset ∧
      MaxIn (kmOrdT fr rr ct) (prem a) (up i a)) :
    Subsumed (predRes i (toPC l) corev.toFinset prem) (Su.map toPC).toFinset := by
  unfold predCl at h1
  let nb := l.1.dedup.filter (fun a => !corev.dedup.contains a) ++ corev.dedup
  have hnb : ∀ a, a ∈ nb ↔ a ∈ (toPC l).neg ∪ corev.toFinset := by
    intro a; constructor
    · intro ha
      rcases List.mem_append.1 ha with h | h
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_dedup.1 (List.mem_filter.1 h).1))
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_dedup.1 h))
    · intro ha
      by_cases hc : a ∈ corev
      · exact List.mem_append_right _ (List.mem_dedup.2 hc)
      · rcases Finset.mem_union.1 ha with h | h
        · refine List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_dedup.2 (List.mem_toFinset.1 h), ?_⟩)
          simp [List.mem_dedup, hc]
        · exact absurd (List.mem_toFinset.1 h) hc
  have hc' : ∀ a ∈ nb, prem a ∈ look (up i a) := by
    intro a ha
    obtain ⟨m, hm, hme, hmax⟩ := mem_S fr rr ct (hp a ((hnb a).1 ha))
    rw [← hme]; exact htab m hm _ hmax
  refine dfsOK_sound hsub _ _ h1 prem (fun x hx => ?_) _ (by simp) ?_ (fun x hx => ?_)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hc' a ha
  · exact Finset.subset_union_right
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have ha' := (hnb a).1 ha
    exact ⟨Finset.subset_biUnion_of_mem (fun a => (prem a).neg) ha',
      (Finset.subset_biUnion_of_mem (fun a => (prem a).pos.erase (up i a)) ha').trans
        Finset.subset_union_left⟩

theorem predOK_sound {Su Sv : List (LCl F Con Rol)} {i : F} {corev : List (LA F Con Rol)}
    {look : LA F Con Rol → List (PClause (LA F Con Rol))}
    (htab : ∀ l ∈ Su, ∀ a, maxB fr rr ct l a = true → toPC l ∈ look a)
    {sub : PClause (LA F Con Rol) → Bool} (hsub : ∀ c, sub c = true → Subsumed c (Su.map toPC).toFinset)
    (h : predOK Su look sub i Sv corev = true) :
    ∀ c ∈ (Sv.map toPC).toFinset, (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ corev.toFinset, prem a ∈ (Su.map toPC).toFinset ∧
      MaxIn (kmOrdT fr rr ct) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ corev.toFinset) →
    Subsumed (predRes i c corev.toFinset prem) (Su.map toPC).toFinset := by
  intro c hc hneg hpos prem hp _
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
  have h1 := (List.all_eq_true.1 h) l hl
  have hV : (l.1.all LA.isV && l.2.all LA.isV) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun a ha => hneg a (List.mem_toFinset.2 ha), fun a ha => hpos a (List.mem_toFinset.2 ha)⟩
  rw [hV] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact predCl_sound fr rr ct htab hsub h1 prem hp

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

/-! ## Pred index: successor clauses by a body atom outside the core

For an edge `u --f_i--> v`, a function-free clause `l` of `v` needs a Pred
check only when every body atom `b` of `l` has a premise in `u` maximal at
`up i b`.  The successor's clauses are bucketed once by their first body atom
outside the core (`pkey`); per edge only the buckets of the atoms `b` with
`up i b` maximal somewhere in `u` are visited, plus the clauses whose body
lies in the core.  A skipped clause has a key without a premise, so its Pred
condition holds vacuously. -/

section PredIdx

variable [Hashable (LA F Con Rol)]

/-- Duplicate removal through a hash map (exact by the stored element). -/
def dedupH {α : Type} [DecidableEq α] (key : α → ℕ) (l : List α) : List α :=
  (l.foldl (fun (t : Std.HashMap ℕ (List α) × List α) x =>
    if (t.1.getD (key x) []).contains x then t else (t.1.insert (key x) (x :: t.1.getD (key x) []), x :: t.2))
    (∅, [])).2

theorem dedupH_aux {α : Type} [DecidableEq α] (key : α → ℕ) :
    ∀ (l : List α) (t : Std.HashMap ℕ (List α) × List α),
    (∀ k, ∀ y ∈ t.1.getD k [], y ∈ t.2) →
    (∀ y ∈ l, y ∈ (l.foldl (fun (t : Std.HashMap ℕ (List α) × List α) x =>
      if (t.1.getD (key x) []).contains x then t else (t.1.insert (key x) (x :: t.1.getD (key x) []), x :: t.2)) t).2) ∧
    (∀ k, ∀ y ∈ t.1.getD k [], y ∈ (l.foldl (fun (t : Std.HashMap ℕ (List α) × List α) x =>
      if (t.1.getD (key x) []).contains x then t else (t.1.insert (key x) (x :: t.1.getD (key x) []), x :: t.2)) t).2)
  | [], t, h => ⟨fun _ hy => absurd hy (by simp), h⟩
  | x :: l, t, h => by
    simp only [List.foldl_cons]
    by_cases hx : (t.1.getD (key x) []).contains x = true
    · rw [if_pos hx]
      obtain ⟨ih1, ih2⟩ := dedupH_aux key l t h
      exact ⟨fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact ih2 (key y) y (List.contains_iff_mem.1 hx)
        · exact ih1 y hy', ih2⟩
    · rw [if_neg hx]
      have h' : ∀ k', ∀ y ∈ (t.1.insert (key x) (x :: t.1.getD (key x) [])).getD k' [], y ∈ x :: t.2 := by
        intro k' y hy
        rw [Std.HashMap.getD_insert] at hy
        split_ifs at hy with hk
        · have hkk : key x = k' := by simpa using hk
          subst hkk
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h _ y hy')
        · exact List.mem_cons_of_mem _ (h k' y hy)
      obtain ⟨ih1, ih2⟩ := dedupH_aux key l (t.1.insert (key x) (x :: t.1.getD (key x) []), x :: t.2) h'
      refine ⟨fun y hy => ?_, fun k' y hy => ih2 k' y ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · apply ih2 (key y)
          rw [Std.HashMap.getD_insert]; simp
        · exact ih1 y hy'
      · rw [Std.HashMap.getD_insert]
        split_ifs with hk
        · have hkk : key x = k' := by simpa using hk
          subst hkk; exact List.mem_cons_of_mem _ hy
        · exact hy

theorem mem_dedupH {α : Type} [DecidableEq α] (key : α → ℕ) {l : List α} {x : α} (h : x ∈ l) :
    x ∈ dedupH key l :=
  (dedupH_aux key l (∅, []) (fun k y hy => by simp at hy)).1 x h

abbrev LTab (F Con Rol : Type) := Std.HashMap ℕ (List (LA F Con Rol × LCl F Con Rol))

def insL (m : LTab F Con Rol) (a : LA F Con Rol) (l : LCl F Con Rol) : LTab F Con Rol :=
  m.insert (hkey a) ((a, l) :: m.getD (hkey a) [])

def getL (m : LTab F Con Rol) (a : LA F Con Rol) : List (LCl F Con Rol) :=
  ((m.getD (hkey a) []).filter (fun x => decide (x.1 = a))).map (·.2)

/-- The first body atom outside the core. -/
def pkey (cd : List (LA F Con Rol)) (l : LCl F Con Rol) : Option (LA F Con Rol) :=
  l.1.find? (fun a => !cd.contains a)

def pstep (cd : List (LA F Con Rol)) (t : LTab F Con Rol × List (LCl F Con Rol)) (l : LCl F Con Rol) :
    LTab F Con Rol × List (LCl F Con Rol) :=
  if l.1.all LA.isV && l.2.all LA.isV then
    match pkey cd l with
    | none => (t.1, l :: t.2)
    | some k => (insL t.1 k l, t.2)
  else t

/-- The Pred index of one context: buckets by `pkey`, and the clauses
without a key. -/
def mkPIdx (cd : List (LA F Con Rol)) (S : List (LCl F Con Rol)) : LTab F Con Rol × List (LCl F Con Rol) :=
  S.foldl (pstep cd) (∅, [])

theorem pstep_mono (cd : List (LA F Con Rol)) (t : LTab F Con Rol × List (LCl F Con Rol)) (l : LCl F Con Rol) :
    (∀ k x, x ∈ t.1.getD k [] → x ∈ (pstep cd t l).1.getD k []) ∧ (∀ y, y ∈ t.2 → y ∈ (pstep cd t l).2) := by
  unfold pstep
  split_ifs
  · rcases pkey cd l with _ | a
    · exact ⟨fun k x h => h, fun y h => List.mem_cons_of_mem _ h⟩
    · refine ⟨fun k x h => ?_, fun y h => h⟩
      show x ∈ (insL t.1 a l).getD k []
      unfold insL
      rw [Std.HashMap.getD_insert]
      split_ifs with hk
      · have : hkey a = k := by simpa using hk
        subst this; exact List.mem_cons_of_mem _ h
      · exact h
  · exact ⟨fun k x h => h, fun y h => h⟩

theorem foldl_pstep_mono (cd : List (LA F Con Rol)) :
    ∀ (S : List (LCl F Con Rol)) (t : LTab F Con Rol × List (LCl F Con Rol)),
    (∀ k x, x ∈ t.1.getD k [] → x ∈ (S.foldl (pstep cd) t).1.getD k []) ∧
    (∀ y, y ∈ t.2 → y ∈ (S.foldl (pstep cd) t).2)
  | [], _ => ⟨fun _ _ h => h, fun _ h => h⟩
  | l :: S, t => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := pstep_mono cd t l
    obtain ⟨i1, i2⟩ := foldl_pstep_mono cd S (pstep cd t l)
    exact ⟨fun k x h => i1 k x (h1 k x h), fun y h => i2 y (h2 y h)⟩

theorem mem_mkPIdx_aux (cd : List (LA F Con Rol)) {l : LCl F Con Rol}
    (hV : (l.1.all LA.isV && l.2.all LA.isV) = true) :
    ∀ (S : List (LCl F Con Rol)) (t : LTab F Con Rol × List (LCl F Con Rol)), l ∈ S →
    (pkey cd l = none → l ∈ (S.foldl (pstep cd) t).2) ∧
    (∀ k, pkey cd l = some k → l ∈ getL (S.foldl (pstep cd) t).1 k)
  | [], _, h => absurd h (by simp)
  | n :: S, t, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · obtain ⟨m1, m2⟩ := foldl_pstep_mono cd S (pstep cd t l)
      refine ⟨fun hk => m2 _ ?_, fun k hk => ?_⟩
      · unfold pstep; rw [if_pos hV, hk]; exact List.mem_cons_self
      · unfold getL
        refine List.mem_map.2 ⟨(k, l), List.mem_filter.2 ⟨m1 _ _ ?_, by simp⟩, rfl⟩
        unfold pstep; rw [if_pos hV, hk]
        show (k, l) ∈ (insL t.1 k l).getD (hkey k) []
        unfold insL; rw [Std.HashMap.getD_insert]; simp
    · exact mem_mkPIdx_aux cd hV S _ h'

theorem mem_mkPIdx (cd : List (LA F Con Rol)) {S : List (LCl F Con Rol)} {l : LCl F Con Rol} (hl : l ∈ S)
    (hV : (l.1.all LA.isV && l.2.all LA.isV) = true) :
    (pkey cd l = none → l ∈ (mkPIdx cd S).2) ∧ (∀ k, pkey cd l = some k → l ∈ getL (mkPIdx cd S).1 k) :=
  mem_mkPIdx_aux cd hV S _ hl

/-- The successor atom `b` back from the predecessor's atom `up i b`. -/
def pback (i : F) : LA F Con Rol → Option (LA F Con Rol)
  | .cx B => some (.cn B .y)
  | .cn B (.f j) => if j = i then some (.cx B) else none
  | .out R (.f j) => if j = i then some (.inn R .y) else none
  | .inn R (.f j) => if j = i then some (.out R .y) else none
  | _ => none

theorem pback_up (i : F) {b : LA F Con Rol} (hb : b.isV = true) : pback i (up i b) = some b := by
  cases b with
  | cx B => simp [up, pback]
  | cn B n => cases n <;> simp_all [up, pback, LA.isV]
  | out R n => cases n <;> simp_all [up, pback, LA.isV]
  | inn R n => cases n <;> simp_all [up, pback, LA.isV]

variable (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool)

/-- The maximal head atoms of a context, without duplicates. -/
def maxAt (S : List (LCl F Con Rol)) : List (LA F Con Rol) :=
  dedupH hkey (S.flatMap (fun l => l.2.filter (maxB fr rr ct l)))

/-- Pred closure of one edge through the successor's index `ix`. -/
def predOKI (look : LA F Con Rol → List (PClause (LA F Con Rol))) (sub : PClause (LA F Con Rol) → Bool)
    (mx : List (LA F Con Rol)) (i : F) (ix : LTab F Con Rol × List (LCl F Con Rol))
    (cd : List (LA F Con Rol)) : Bool :=
  (ix.2 ++ (mx.filterMap (pback i)).flatMap (getL ix.1)).all (predCl look sub i cd)

theorem predOKI_sound {Su Sv : List (LCl F Con Rol)} {i : F} {corev : List (LA F Con Rol)}
    {look : LA F Con Rol → List (PClause (LA F Con Rol))}
    (htab : ∀ l ∈ Su, ∀ a, maxB fr rr ct l a = true → toPC l ∈ look a)
    {sub : PClause (LA F Con Rol) → Bool} (hsub : ∀ c, sub c = true → Subsumed c (Su.map toPC).toFinset)
    (h : predOKI look sub (maxAt fr rr ct Su) i (mkPIdx corev.dedup Sv) corev.dedup = true) :
    ∀ c ∈ (Sv.map toPC).toFinset, (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
    ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
    (∀ a ∈ c.neg ∪ corev.toFinset, prem a ∈ (Su.map toPC).toFinset ∧
      MaxIn (kmOrdT fr rr ct) (prem a) (up i a)) →
    Set.InjOn prem ↑(c.neg ∪ corev.toFinset) →
    Subsumed (predRes i c corev.toFinset prem) (Su.map toPC).toFinset := by
  intro c hc hneg hpos prem hp _
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
  have hV : (l.1.all LA.isV && l.2.all LA.isV) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun a ha => hneg a (List.mem_toFinset.2 ha), fun a ha => hpos a (List.mem_toFinset.2 ha)⟩
  obtain ⟨hn, hs⟩ := mem_mkPIdx corev.dedup hl hV
  have hvis : l ∈ (mkPIdx corev.dedup Sv).2 ++
      ((maxAt fr rr ct Su).filterMap (pback i)).flatMap (getL (mkPIdx corev.dedup Sv).1) := by
    rcases hk : pkey corev.dedup l with _ | k
    · exact List.mem_append_left _ (hn hk)
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, ?_, hs k hk⟩)
      have hkl : k ∈ l.1 := List.mem_of_find?_eq_some hk
      have hkV : k.isV = true := hneg k (List.mem_toFinset.2 hkl)
      obtain ⟨m, hm, -, hmax⟩ := mem_S fr rr ct
        (hp k (Finset.mem_union_left _ (List.mem_toFinset.2 hkl)))
      refine List.mem_filterMap.2 ⟨up i k, mem_dedupH _ (List.mem_flatMap.2 ⟨m, hm, ?_⟩), pback_up i hkV⟩
      exact List.mem_filter.2 ⟨List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hmax).1, hmax⟩
  exact predCl_sound fr rr ct htab hsub ((List.all_eq_true.1 h) l hvis) prem hp

end PredIdx

namespace Snap

variable (s : Snap F Con Rol) (fr : F → ℕ) (rr : Rol → ℕ) (ct : Con → Con → Bool)
  (ct : Con → Con → Bool)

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

/-- A representative atom of a symbol, to hash symbols. -/
def symRep : Sym Con Rol → LA F Con Rol
  | .cx B => .cx B
  | .cn B => .cn B .y
  | .out R => .out R .y
  | .inn R => .inn R .y

/-- Duplicate removal through a hash map (exact by the stored symbol). -/
def dedupS [Hashable (LA F Con Rol)] (l : List (Sym Con Rol)) : List (Sym Con Rol) :=
  (l.foldl (fun (t : Std.HashMap ℕ (List (Sym Con Rol)) × List (Sym Con Rol)) x =>
    let k := (hash (symRep (F := F) x)).toNat
    if (t.1.getD k []).contains x then t else (t.1.insert k (x :: t.1.getD k []), x :: t.2))
    (∅, [])).2

theorem dedupS_aux [Hashable (LA F Con Rol)] :
    ∀ (l : List (Sym Con Rol)) (t : Std.HashMap ℕ (List (Sym Con Rol)) × List (Sym Con Rol)),
    (∀ k, ∀ y ∈ t.1.getD k [], y ∈ t.2) →
    (∀ y ∈ l, y ∈ (l.foldl (fun (t : Std.HashMap ℕ (List (Sym Con Rol)) × List (Sym Con Rol)) x =>
      let k := (hash (symRep (F := F) x)).toNat
      if (t.1.getD k []).contains x then t else (t.1.insert k (x :: t.1.getD k []), x :: t.2)) t).2) ∧
    (∀ k, ∀ y ∈ t.1.getD k [], y ∈ (l.foldl (fun (t : Std.HashMap ℕ (List (Sym Con Rol)) × List (Sym Con Rol)) x =>
      let k := (hash (symRep (F := F) x)).toNat
      if (t.1.getD k []).contains x then t else (t.1.insert k (x :: t.1.getD k []), x :: t.2)) t).2)
  | [], t, h => ⟨fun _ hy => absurd hy (by simp), h⟩
  | x :: l, t, h => by
    simp only [List.foldl_cons]
    set k := (hash (symRep (F := F) x)).toNat
    by_cases hx : (t.1.getD k []).contains x = true
    · rw [if_pos hx]
      obtain ⟨ih1, ih2⟩ := dedupS_aux l t h
      exact ⟨fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact ih2 k y (List.contains_iff_mem.1 hx)
        · exact ih1 y hy', ih2⟩
    · rw [if_neg hx]
      have h' : ∀ k', ∀ y ∈ (t.1.insert k (x :: t.1.getD k [])).getD k' [], y ∈ x :: t.2 := by
        intro k' y hy
        rw [Std.HashMap.getD_insert] at hy
        split_ifs at hy with hk
        · have hkk : k = k' := by simpa using hk
          subst hkk
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h k y hy')
        · exact List.mem_cons_of_mem _ (h k' y hy)
      obtain ⟨ih1, ih2⟩ := dedupS_aux l (t.1.insert k (x :: t.1.getD k []), x :: t.2) h'
      refine ⟨fun y hy => ?_, fun k' y hy => ih2 k' y ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · apply ih2 k
          rw [Std.HashMap.getD_insert]; simp
        · exact ih1 y hy'
      · rw [Std.HashMap.getD_insert]
        split_ifs with hk
        · have hkk : k = k' := by simpa using hk
          subst hkk; exact List.mem_cons_of_mem _ hy
        · exact hy

theorem mem_dedupS [Hashable (LA F Con Rol)] {l : List (Sym Con Rol)} {x : Sym Con Rol} (h : x ∈ l) :
    x ∈ dedupS (F := F) l :=
  (dedupS_aux (F := F) l (∅, []) (fun k y hy => by simp at hy)).1 x h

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

def hyperAll [Hashable (LA F Con Rol)] (c : CtxD F Con Rol) : Bool :=
  let ms := dedupS (F := F) (maxSyms fr rr ct c.S)
  let tab := mkTabH fr rr ct c.S
  let si := mkSubH c.S
  (s.candsO ms).all (fun k => match s.Oa[k]? with
    | some oc => hyperOK ms c.S (getH tab) (subH si) oc
    | none => true)

theorem sym_in_max {S : List (LCl F Con Rol)} {σ : ℕ → NT F}
    {prem : LA F Con Rol → PClause (LA F Con Rol)} {oc : OClause F Con Rol}
    (hp : ∀ a ∈ instBody σ oc, prem a ∈ (S.map toPC).toFinset ∧ MaxIn (kmOrdT fr rr ct) (prem a) a)
    {b : OA F Con Rol} (hb : b ∈ oc.body) : osym b ∈ maxSyms fr rr ct S := by
  obtain ⟨l, hl, -, hmax⟩ := mem_S fr rr ct (hp _ (List.mem_toFinset.2 (List.mem_map_of_mem hb)))
  rw [← lsym_inst σ b]
  exact List.mem_flatMap.2 ⟨l, hl, List.mem_map_of_mem (List.mem_filter.2
    ⟨(List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hmax).1), hmax⟩)⟩

theorem hyperAll_sound [Hashable (LA F Con Rol)] (hidx : s.idxOK = true) {c : CtxD F Con Rol}
    (h : s.hyperAll fr rr ct c = true) {oc : OClause F Con Rol} (hoc : oc ∈ s.O) (hg : oc.Guarded)
    (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (LA F Con Rol))
    (hp : ∀ a ∈ instBody σ oc, prem a ∈ (c.S.map toPC).toFinset ∧ MaxIn (kmOrdT fr rr ct) (prem a) a)
    (hinj : Set.InjOn prem ↑(instBody σ oc)) :
    Subsumed (hyperRes σ oc prem) (c.S.map toPC).toFinset := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hoc
  have hk' : s.Oa[k]? = some oc := by rw [← Array.getElem?_toList]; exact hk
  have hc := s.idx_cover hidx hk'
  have hkc : k ∈ s.candsO (dedupS (F := F) (maxSyms fr rr ct c.S)) := by
    unfold candsO
    rcases hb : oc.body with _ | ⟨b, rest⟩
    · exact List.mem_append_left _ (hc.1 hb)
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨osym b, ?_, hc.2 b rest hb⟩)
      exact mem_dedupS (sym_in_max fr rr ct hp (by rw [hb]; exact List.mem_cons_self))
  have h1 := (List.all_eq_true.1 h) k hkc
  rw [hk'] at h1
  exact hyperOK_sound fr rr ct hg (fun x hx => mem_dedupS hx)
    (fun l hl a hm => mem_mkTabH fr rr ct hl hm) (fun c hc => subH_sound (mkSubH_in _) hc) h1 σ prem hp hinj

/-- The Pred index of every context. -/
def pix [Hashable (LA F Con Rol)] : Array (LTab F Con Rol × List (LCl F Con Rol)) :=
  s.ctxs.map (fun c => mkPIdx c.core.dedup c.S)

theorem pix_get [Hashable (LA F Con Rol)] {v : s.Ctx} {ix : LTab F Con Rol × List (LCl F Con Rol)}
    (h : s.pix[v.1]? = some ix) : ix = mkPIdx (s.ctx v).core.dedup (s.ctx v).S := by
  unfold pix at h
  rw [Array.getElem?_map, Array.getElem?_eq_getElem v.2] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact h.symm

/-- Pred closure of every edge out of `c`; `px` is `s.pix` (computed once). -/
def predAll [Hashable (LA F Con Rol)] (px : Array (LTab F Con Rol × List (LCl F Con Rol)))
    (c : CtxD F Con Rol) : Bool :=
  let tab := mkTabH fr rr ct c.S
  let si := mkSubH c.S
  let mx := maxAt fr rr ct c.S
  (s.edges c).all (fun e => match px[e.2.1]? with
    | some ix => predOKI (getH tab) (subH si) mx e.1 ix (s.ctx e.2).core.dedup
    | none => predOK c.S (getH tab) (subH si) e.1 (s.ctx e.2).S (s.ctx e.2).core)

def rsuccAll (c : CtxD F Con Rol) : Bool :=
  c.S.all (fun l => l.2.all (fun a => match a with
    | .cx B => !(maxB fr rr ct l a) ||
        (s.edges c).all (fun e => subB (hyp (.cn B .y)) (s.ctx e.2).S)
    | _ => true))

def noOfferShapeB (c : CtxD F Con Rol) : Bool :=
  c.S.all (fun l => l.2.all (fun a => !isInnF a && !isOutY a))

/-- `d` covers the Succ obligation of the maximal head atom `a` of `l`
along `f_i` (`SuccCovers`), decided on the clause lists. -/
def coverLB (Su : List (LCl F Con Rol)) (i : F) (l : LCl F Con Rol) (a : LA F Con Rol)
    (d : LCl F Con Rol) : Bool :=
  d.1.all (fun b => b.isV && Su.any (fun e => maxB fr rr ct e (up i b) &&
    e.1.all (fun x => l.1.contains x) &&
    e.2.all (fun x => decide (x = up i b) || (decide (x ≠ a) && l.2.contains x)))) &&
  d.2.all (fun b => decide (b = down a) || (b.isV && decide (up i b ≠ a) && l.2.contains (up i b))) &&
  d.2.all (fun b => decide (b = down a) || !ltB fr rr ct (down a) b)

theorem coverLB_sound {u v : s.Ctx} {i : F} {l d : LCl F Con Rol} {a : LA F Con Rol}
    (h : coverLB fr rr ct (s.ctx u).S i l a d = true) :
    SuccCovers (fun _ => kmOrdT fr rr ct) s.st u i v (toPC l) a (toPC d) := by
  simp only [coverLB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true'] at h
  obtain ⟨⟨hn, hp⟩, hm⟩ := h
  refine ⟨fun b hb => ?_, fun b hb hne => ?_, fun b hb hne hlt => ?_⟩
  · obtain ⟨hV, e, he, ⟨hmax, hen⟩, hep⟩ := hn b (List.mem_toFinset.1 hb)
    refine ⟨hV, toPC e, List.mem_toFinset.2 (List.mem_map_of_mem he), (maxB_iff fr rr ct e _).1 hmax,
      fun x hx => List.mem_toFinset.2 (hen x (List.mem_toFinset.1 hx)), fun x hx => ?_⟩
    obtain ⟨hxb, hxe⟩ := Finset.mem_erase.1 hx
    rcases hep x (List.mem_toFinset.1 hxe) with h1 | ⟨h1, h2⟩
    · exact absurd h1 hxb
    · exact Finset.mem_erase.2 ⟨h1, List.mem_toFinset.2 h2⟩
  · rcases hp b (List.mem_toFinset.1 hb) with h1 | ⟨⟨hV, hua⟩, hup⟩
    · exact absurd h1 hne
    · exact ⟨hV, Finset.mem_erase.2 ⟨hua, List.mem_toFinset.2 hup⟩⟩
  · rcases hm b (List.mem_toFinset.1 hb) with h1 | h1
    · exact hne h1
    · have hlt' := (ltB_iff fr rr ct _ _).2 hlt; rw [hlt'] at h1; exact Bool.noConfusion h1

/-- Succ closure modulo covering clauses for one context. -/
def succAll (u : s.Ctx) : Bool :=
  (s.ctx u).S.all (fun l => l.2.all (fun a => !(maxB fr rr ct l a) ||
    match fOf a with
    | none => true
    | some i => match s.st.succ u i with
      | none => false
      | some v => subB (hyp (down a)) (s.ctx v).S ||
          (s.ctx v).S.any (coverLB fr rr ct (s.ctx u).S i l a)))

def shapeOK (c : CtxD F Con Rol) : Bool :=
  (s.edges c).all (fun e => !(s.ctx e.2).root) &&
  c.core.all LA.isV &&
  (if c.root then c.S.all (fun l => l.1.isEmpty && l.2.all (fun a => !a.isY))
   else c.S.all (fun l => l.1.all LA.isV))

/-- **The checker.** -/
def check [Hashable (LA F Con Rol)] : Bool :=
  s.O.all guardedB && s.idxOK &&
  (let px := s.pix
  (List.finRange s.ctxs.size).all (fun u =>
    let c := s.ctx u
    coreOK c && s.coreFactOK c && s.hyperAll fr rr ct c && s.predAll fr rr ct px c &&
      s.succAll fr rr ct u && s.shapeOK c)) &&
  ((List.finRange s.ctxs.size).all (fun u => s.rsuccAll fr rr ct (s.ctx u)) ||
    (s.O.all (fun oc => (oc.body ++ oc.head).all (fun a => !oaInn a)) &&
      (List.finRange s.ctxs.size).all (fun u => noOfferShapeB (s.ctx u))))

theorem mem_st_S {u : s.Ctx} {c : PClause (LA F Con Rol)} (h : c ∈ s.st.S u) :
    ∃ l ∈ (s.ctx u).S, toPC l = c := List.mem_map.1 (List.mem_toFinset.1 h)

variable [Fintype F] [Fintype Con] [Fintype Rol]

/-- **Soundness of the checker**: an accepted snapshot meets `Cert.StateOK`
with KM's order. -/
theorem check_sound [Hashable (LA F Con Rol)] (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (h : s.check fr rr ct = true) :
    StateOK s.O s.st (fun _ => kmOrdT fr rr ct) s.isRoot := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, hidx⟩, hall⟩, hoff⟩ := h
  have hgd : ∀ oc ∈ s.O, oc.Guarded := fun oc hoc => guardedB_sound (hg oc hoc)
  have hu : ∀ u : s.Ctx, coreOK (s.ctx u) = true ∧ s.coreFactOK (s.ctx u) = true ∧
      s.hyperAll fr rr ct (s.ctx u) = true ∧ s.predAll fr rr ct s.pix (s.ctx u) = true ∧
      s.succAll fr rr ct u = true ∧ s.shapeOK (s.ctx u) = true := by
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
      (∀ a ∈ instBody σ oc, prem a ∈ s.st.S v ∧ MaxIn (kmOrdT fr rr ct) (prem a) a) →
      Set.InjOn prem ↑(instBody σ oc) → Subsumed (hyperRes σ oc prem) (s.st.S v) := by
    intro v oc hoc σ prem hp hinj
    exact s.hyperAll_sound fr rr ct hidx (hu v).2.2.1 hoc (hgd oc hoc) σ prem hp hinj
  have hpred : ∀ u i v, s.st.succ u i = some v → ∀ c ∈ s.st.S v,
      (∀ a ∈ c.neg, a.isV = true) → (∀ a ∈ c.pos, a.isV = true) →
      ∀ prem : LA F Con Rol → PClause (LA F Con Rol),
      (∀ a ∈ c.neg ∪ s.st.core v, prem a ∈ s.st.S u ∧ MaxIn (kmOrdT fr rr ct) (prem a) (up i a)) →
      Set.InjOn prem ↑(c.neg ∪ s.st.core v) →
      Subsumed (predRes i c (s.st.core v) prem) (s.st.S u) := by
    intro u i v hs c hc hn hpos prem hp hinj
    have := (hu u).2.2.2.1
    simp only [predAll, List.all_eq_true] at this
    have he := this (i, v) (s.edge_of_succ hs)
    rcases hx : s.pix[v.1]? with _ | ix
    · rw [hx] at he
      exact predOK_sound fr rr ct (fun l hl a hm => mem_mkTabH fr rr ct hl hm)
        (fun c hc => subH_sound (mkSubH_in _) hc) he c hc hn hpos prem hp hinj
    · rw [hx, s.pix_get hx] at he
      exact predOKI_sound fr rr ct (fun l hl a hm => mem_mkTabH fr rr ct hl hm)
        (fun c hc => subH_sound (mkSubH_in _) hc) he c hc hn hpos prem hp hinj
  have hcf : ∀ u i v, s.st.succ u i = some v → ∀ a ∈ s.st.core v,
      Subsumed (unitC (up i a)) (s.st.S u) := by
    intro u i v hs a ha
    have := (hu u).2.1
    simp only [coreFactOK, List.all_eq_true] at this
    exact subB_sound (this (i, v) (s.edge_of_succ hs) a (List.mem_toFinset.1 ha))
  have hsucc : SuccCov s.st (fun _ => kmOrdT fr rr ct) := by
    intro u c hc i a ha hmax
    obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
    have := (hu u).2.2.2.2.1
    simp only [succAll, List.all_eq_true] at this
    have h1 := this l hl a (List.mem_toFinset.1 hmax.1)
    rw [(maxB_iff fr rr ct l a).2 hmax, fOf_of_isF ha] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    rcases hv : s.st.succ u i with _ | v
    · rw [hv] at h1; exact absurd h1 (by simp)
    · rw [hv] at h1
      refine ⟨v, rfl, ?_⟩
      rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
      · exact covers_of_hyp hc ha hmax (subB_sound h2)
      · obtain ⟨d, hd, hcov⟩ := List.any_eq_true.1 h2
        exact ⟨toPC d, List.mem_toFinset.2 (List.mem_map_of_mem hd), s.coverLB_sound fr rr ct hcov⟩
  refine ⟨fun _ a => kmOrdT_irrefl fr rr ct hirr a, fun _ a b c h1 h2 => kmOrdT_trans fr rr ct htr h1 h2,
    fun _ a b hab hb => kmOrdT_down fr rr ct hab hb, ?_, hgd, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hoff with hrs | ⟨hni, hno⟩
    · left
      refine ⟨hcore, hhyper, hsucc, ?_, hpred, hcf⟩
      intro u c hc B hmax i v hs
      obtain ⟨l, hl, rfl⟩ := s.mem_st_S hc
      have := hrs u (List.mem_finRange u)
      simp only [rsuccAll, List.all_eq_true] at this
      have h1 := this l hl (.cx B) (List.mem_toFinset.1 hmax.1)
      simp only [(maxB_iff fr rr ct l (.cx B)).2 hmax, Bool.not_true, Bool.false_or,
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
  (ct : Con → Con → Bool) [Hashable (LA F Con Rol)]

/-- **No entailed subsumption is missing.**  In an accepted snapshot, if the
ontology entails `A ⊑ B` then every root context whose core holds `A(x)`
holds the empty clause or the unit `→ B(x)`. -/
theorem check_entails (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true)
    (h : s.check fr rr ct = true) {q : s.Ctx} (hq : (s.ctx q).root = true)
    {A : Con} (hA : LA.cx A ∈ (s.ctx q).core) {B : Con} (hB : ∀ A, ct A B = false)
    (hE : Entails s.O A B) :
    PClause.bot ∈ s.st.S q ∨ unitC (.cx B) ∈ s.st.S q := by
  by_contra hno
  push_neg at hno
  exact cert_not_entails (s.check_sound fr rr ct hirr htr h) hq hno.1 (List.mem_toFinset.2 hA)
    (fun a ha => kmOrdT_min fr rr ct hB a ha) hno.2 hE

/-- **No unsatisfiable class is missing.** -/
theorem check_unsat (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (h : s.check fr rr ct = true) {q : s.Ctx} (hq : (s.ctx q).root = true)
    {A : Con} (hA : LA.cx A ∈ (s.ctx q).core) (hU : Unsat s.O A) :
    PClause.bot ∈ s.st.S q := by
  by_contra hbot
  exact cert_sat (s.check_sound fr rr ct hirr htr h) hq hbot (List.mem_toFinset.2 hA) hU

/-- **Consistency.**  A root without the empty clause makes the ontology
consistent. -/
theorem check_consistent (hirr : ∀ A, ct A A = false)
    (htr : ∀ A B C, ct A B = true → ct B C = true → ct A C = true) (h : s.check fr rr ct = true) {q : s.Ctx} (hq : (s.ctx q).root = true)
    (hbot : PClause.bot ∉ s.st.S q) : Consistent s.O :=
  cert_consistent (s.check_sound fr rr ct hirr htr h) hq hbot

end ContextCalculus.CBAlg.Check.Snap
