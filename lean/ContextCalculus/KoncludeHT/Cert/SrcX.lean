import ContextCalculus.KoncludeHT.XOWLLink

/-!
# From the parsed OWL source to the object language of the Lean model

For the graph certificates (`Cert/NFCheck.lean`) the source ontology has to
be an `XTBox` plus `XABox` over natural-number names.  `trOnt` translates the
parsed source (`OWL.Ontology`) axiom by axiom; it fails (`none`) on data
axioms, keys, role chains of length > 1, disjoint or asymmetric roles,
anonymous individuals and `owl:topObjectProperty`.  The names are positions
in three signature lists (`Sig`); `Sig.cn`, `Sig.rn`, `Sig.inm` extend them to
injective maps `Nat → IRI` by padding names longer than every source name.

`trOnt_model`: every OWL interpretation that is a model of the translation
`O.toOWL cn rn inm A` is a model of the source.  So everything the
translation does not entail, the source does not entail either
(`not_entailsSub_of_tr`).  Nothing about the translation is trusted.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.OWL
open ContextCalculus.KoncludeHT

/-! ## Names -/

def maxLen (l : List IRI) : Nat := l.foldr (fun s m => max s.length m) 0

theorem le_maxLen {l : List IRI} {s : IRI} (h : s ∈ l) : s.length ≤ maxLen l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [maxLen, List.foldr_cons] at ih ⊢
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A name longer than every name of `l`, different for every `a`. -/
def padName (l : List IRI) (a : Nat) : IRI := String.ofList (List.replicate (maxLen l + a + 1) '#')

theorem padName_length (l : List IRI) (a : Nat) : (padName l a).length = maxLen l + a + 1 := by
  simp [padName]

/-- Position `a` of `l`, or a padded name past the end. -/
def nameAt (l : List IRI) (a : Nat) : IRI := if h : a < l.length then l[a] else padName l a

theorem nameAt_inj {l : List IRI} (hl : l.Nodup) : Function.Injective (nameAt l) := by
  intro a b h
  simp only [nameAt] at h
  split at h <;> split at h
  · exact (List.Nodup.getElem_inj_iff hl).1 h
  · rename_i ha _
    have h1 := le_maxLen (List.getElem_mem ha)
    have h2 := padName_length l b
    rw [h] at h1; omega
  · rename_i _ hb
    have h1 := le_maxLen (List.getElem_mem hb)
    have h2 := padName_length l a
    rw [← h] at h1; omega
  · have := congrArg String.length h
    rw [padName_length, padName_length] at this; omega

def idxIn (l : List IRI) (s : IRI) : Option Nat :=
  if l.idxOf s < l.length then some (l.idxOf s) else none

theorem nameAt_idxIn {l : List IRI} {s : IRI} {a : Nat} (h : idxIn l s = some a) :
    nameAt l a = s := by
  simp only [idxIn] at h
  split at h
  · rename_i hlt
    cases h
    simp [nameAt, hlt]
  · cases h

/-- The signature: class, role and individual names in order. -/
structure Sig where
  cls : List IRI
  roles : List IRI
  inds : List IRI

namespace Sig

variable (σ : Sig)

def cn : Nat → IRI := nameAt σ.cls
def rn : Nat → IRI := nameAt σ.roles
def inm : Nat → IRI := nameAt σ.inds

def ok : Bool := σ.cls.Nodup && σ.roles.Nodup && σ.inds.Nodup

theorem cn_inj (h : σ.ok = true) : Function.Injective σ.cn := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact nameAt_inj h.1.1
theorem rn_inj (h : σ.ok = true) : Function.Injective σ.rn := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact nameAt_inj h.1.2
theorem inm_inj (h : σ.ok = true) : Function.Injective σ.inm := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact nameAt_inj h.2

/-! ## Translation -/

def trR : ObjProp → Option Role
  | .named r => (idxIn σ.roles r).map fun n => ⟨n, false⟩
  | .inv r => (idxIn σ.roles r).map fun n => ⟨n, true⟩
  | _ => none

def trI : Individual → Option Nat
  | .named a => idxIn σ.inds a
  | .anon _ => none

def omap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => match f a, omap f l with
    | some b, some l' => some (b :: l')
    | _, _ => none

mutual
def trC : ClassExpr → Option XC
  | .cls a => (idxIn σ.cls a).map XC.atom
  | .thing => some .top
  | .nothing => some .bottom
  | .and cs => (trCs cs).map fun l => l.foldr XC.and .top
  | .or cs => (trCs cs).map fun l => l.foldr XC.or .bottom
  | .not c => (trC c).map XC.not
  | .some r c => match σ.trR r, trC c with
    | some r, some c => some (.some r c)
    | _, _ => none
  | .all r c => match σ.trR r, trC c with
    | some r, some c => some (.all r c)
    | _, _ => none
  | .oneOf as => (omap σ.trI as).map fun l => l.foldr (fun i e => XC.or (.nom i) e) .bottom
  | .hasValue r a => match σ.trR r, σ.trI a with
    | some r, some i => some (.some r (.nom i))
    | _, _ => none
  | .hasSelf r => (σ.trR r).map XC.self
  | .min n r c => match σ.trR r, trC c with
    | some r, some c => some (.atLeast n r c)
    | _, _ => none
  | .max n r c => match σ.trR r, trC c with
    | some r, some c => some (.atMost n r c)
    | _, _ => none
  | .exact n r c => match σ.trR r, trC c with
    | some r, some c => some (.and (.atLeast n r c) (.atMost n r c))
    | _, _ => none
  | .dataSome (.named _) _ => some .bottom
  | .dataAll (.named _) _ => some .top
  | .dataHasValue (.named _) _ => some .bottom
  | .dataMin n (.named _) _ => some (if n = 0 then .top else .bottom)
  | .dataMax _ (.named _) _ => some .top
  | .dataExact n (.named _) _ => some (if n = 0 then .top else .bottom)
  | _ => none
def trCs : List ClassExpr → Option (List XC)
  | [] => some []
  | c :: cs => match trC c, trCs cs with
    | some x, some l => some (x :: l)
    | _, _ => none
end

end Sig

/-- What one source axiom becomes. -/
structure Piece where
  gcis : List XGCI := []
  rias : List RIA := []
  trans : List Nat := []
  types : List (Nat × XC) := []
  roles : List (Role × Nat × Nat) := []
  diff : List (Nat × Nat) := []

/-- All pairs at distinct positions, first before second. -/
def pairsL {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairsL l

def allPairs {α : Type} (l : List α) : List (α × α) := l.flatMap fun a => l.map fun b => (a, b)

namespace Sig

variable (σ : Sig)

def gci2 (c d : ClassExpr) : Option XGCI := match σ.trC c, σ.trC d with
  | some x, some y => some ⟨x, y⟩
  | _, _ => none

def ria2 (r s : ObjProp) : Option RIA := match σ.trR r, σ.trR s with
  | some x, some y => some ⟨x, y⟩
  | _, _ => none

def ind2 (a b : Individual) : Option (Nat × Nat) := match σ.trI a, σ.trI b with
  | some x, some y => some (x, y)
  | _, _ => none

def trAx : Axiom → Option Piece
  | .subClassOf c d => (σ.gci2 c d).map fun g => { gcis := [g] }
  | .equivalentClasses cs =>
      (omap (fun p => σ.gci2 p.1 p.2) (allPairs cs)).map fun gs => { gcis := gs }
  | .disjointClasses cs =>
      (omap (fun p => σ.gci2 (.and [p.1, p.2]) .nothing) (pairsL cs)).map fun gs => { gcis := gs }
  | .domain r c => (σ.gci2 (.some r .thing) c).map fun g => { gcis := [g] }
  | .range r c => (σ.gci2 .thing (.all r c)).map fun g => { gcis := [g] }
  | .subObjectPropertyOf [r] s => (σ.ria2 r s).map fun a => { rias := [a] }
  | .equivalentObjectProperties rs =>
      (omap (fun p => σ.ria2 p.1 p.2) (allPairs rs)).map fun as => { rias := as }
  | .inverseObjectProperties r s => match σ.trR r, σ.trR s with
    | some x, some y => some { rias := [⟨x, y.inverse⟩, ⟨y.inverse, x⟩] }
    | _, _ => none
  | .transitive r => (σ.trR r).map fun x => { trans := [x.name] }
  | .symmetric r => (σ.trR r).map fun x => { rias := [⟨x, x.inverse⟩] }
  | .declareClass _ | .declareObjectProperty _ | .declareDataProperty _
  | .declareNamedIndividual _ | .declareDatatype _ | .declareAnnotationProperty _ => some {}
  | .disjointUnion a cs =>
      match σ.gci2 (.cls a) (.or cs), σ.gci2 (.or cs) (.cls a),
        omap (fun p => σ.gci2 (.and [p.1, p.2]) .nothing) (pairsL cs) with
      | some g₁, some g₂, some gs => some { gcis := g₁ :: g₂ :: gs }
      | _, _, _ => none
  | .functional r => (σ.gci2 .thing (.max 1 r .thing)).map fun g => { gcis := [g] }
  | .inverseFunctional r => match r with
    | .named n => (σ.gci2 .thing (.max 1 (.inv n) .thing)).map fun g => { gcis := [g] }
    | .inv n => (σ.gci2 .thing (.max 1 (.named n) .thing)).map fun g => { gcis := [g] }
    | _ => none
  | .reflexive r => (σ.gci2 .thing (.hasSelf r)).map fun g => { gcis := [g] }
  | .irreflexive r => (σ.gci2 .thing (.not (.hasSelf r))).map fun g => { gcis := [g] }
  | .sameIndividual as =>
      (omap (fun p => match σ.trI p.1, σ.trI p.2 with
        | some i, some j => some (i, XC.nom j)
        | _, _ => none) (allPairs as)).map fun ts => { types := ts }
  | .differentIndividuals as =>
      (omap (fun p => σ.ind2 p.1 p.2) (pairsL as)).map fun ds => { diff := ds }
  | .classAssertion c a => match σ.trC c, σ.trI a with
    | some x, some i => some { types := [(i, x)] }
    | _, _ => none
  | .objectPropertyAssertion r a b => match σ.trR r, σ.trI a, σ.trI b with
    | some x, some i, some j => some { roles := [(x, i, j)] }
    | _, _, _ => none
  | .negativeObjectPropertyAssertion r a b => match σ.trR r, σ.trI a, σ.trI b with
    | some x, some i, some j => some { types := [(i, .not (.some x (.nom j)))] }
    | _, _, _ => none
  | .subDataPropertyOf (.named _) _ | .dataDomain (.named _) _ | .dataRange (.named _) _
  | .functionalData (.named _) | .negativeDataPropertyAssertion (.named _) _ _ => some {}
  | .equivalentDataProperties ps | .disjointDataProperties ps =>
      if ps.all (fun p => match p with | .named _ => true | _ => false) then some {} else none
  | .hasKey _ _ ps =>
      if ps.any (fun p => match p with | .named _ => true | _ => false) then some {} else none
  | _ => none

/-- The translation of the whole source. -/
def trOnt (O : Ontology) : Option (XTBox × XABox) :=
  (omap σ.trAx O.axioms).map fun ps =>
    (⟨ps.flatMap Piece.gcis, ps.flatMap Piece.rias, ps.flatMap Piece.trans, []⟩,
     ⟨ps.flatMap Piece.types, ps.flatMap Piece.roles, ps.flatMap Piece.diff⟩)

end Sig

/-! ## Soundness -/

theorem omap_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, Sig.omap f l = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => by simp at ha
  | a :: l, l', h, x, hx => by
      simp only [Sig.omap] at h
      split at h
      · rename_i b l'' hb hl
        cases h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨b, List.mem_cons_self .., hb⟩
        · obtain ⟨c, hc, hfc⟩ := omap_mem hl x hx
          exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩
      · cases h

theorem mem_allPairs {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    (a, b) ∈ allPairs l := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

theorem pairwise_of_pairsL {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ p ∈ pairsL l, R p.1 p.2) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
      simp only [pairsL, List.mem_append, List.mem_map] at h
      refine List.Pairwise.cons (fun b hb => h (a, b) (Or.inl ⟨b, hb, rfl⟩)) ?_
      exact pairwise_of_pairsL fun p hp => h p (Or.inr hp)

namespace Sig

variable (σ : Sig)
variable {Dm : DatatypeMap} {Dom : Type} (J : OWL.Interp Dm Dom)

/-- The object-language reading of an OWL interpretation. -/
abbrev XJ : XInterp Dom := xofOWL (cn := σ.cn) (rn := σ.rn) (inm := σ.inm) J

theorem trR_rel {p : ObjProp} {r : Role} (h : σ.trR p = some r) (x y : Dom) :
    (σ.XJ J).rel r x y ↔ J.prop p x y := by
  rw [xofOWL_rel]
  cases p with
  | named a =>
      simp only [trR, Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      simp [Role.toOWL, rn, nameAt_idxIn hn]
  | inv a =>
      simp only [trR, Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      simp [Role.toOWL, rn, nameAt_idxIn hn]
  | top => simp [trR] at h
  | bot => simp [trR] at h

theorem trI_ind {a : Individual} {i : Nat} (h : σ.trI a = some i) :
    (σ.XJ J).ind i = J.ind a := by
  cases a with
  | named a => simp only [trI] at h; simp [xofOWL, inm, nameAt_idxIn h]
  | anon _ => simp [trI] at h

theorem foldr_and_sat (l : List XC) (x : Dom) :
    (σ.XJ J).sat (l.foldr XC.and .top) x ↔ ∀ c ∈ l, (σ.XJ J).sat c x := by
  induction l with
  | nil => simp [XInterp.sat]
  | cons c l ih => simp [XInterp.sat, ih]

theorem foldr_or_sat (l : List XC) (x : Dom) :
    (σ.XJ J).sat (l.foldr XC.or .bottom) x ↔ ∃ c ∈ l, (σ.XJ J).sat c x := by
  induction l with
  | nil => simp [XInterp.sat]
  | cons c l ih => simp [XInterp.sat, ih]

theorem oneOf_sat : ∀ {as : List Individual} {l : List Nat}, omap σ.trI as = some l → ∀ x : Dom,
    ((σ.XJ J).sat (l.foldr (fun i e => XC.or (.nom i) e) .bottom) x ↔ ∃ a ∈ as, x = J.ind a)
  | [], l, h, x => by simp [omap] at h; subst h; simp [XInterp.sat]
  | a :: as, l, h, x => by
      simp only [omap] at h
      split at h
      · rename_i i l' hi hl
        cases h
        simp only [List.foldr_cons, XInterp.sat, oneOf_sat hl x, σ.trI_ind J hi,
          List.mem_cons, exists_eq_or_imp]
      · cases h

theorem atLeast_iff {r : Role} {p : ObjProp} (hr : σ.trR p = some r) {c : XC} {d : ClassExpr}
    (hc : ∀ y, (σ.XJ J).sat c y ↔ J.ext d y) (n : Nat) (x : Dom) :
    (σ.XJ J).sat (.atLeast n r c) x ↔ AtLeast n fun y => J.prop p x y ∧ J.ext d y := by
  simp only [XInterp.sat, AtLeast, σ.trR_rel J hr, hc]

theorem atMost_iff {r : Role} {p : ObjProp} (hr : σ.trR p = some r) {c : XC} {d : ClassExpr}
    (hc : ∀ y, (σ.XJ J).sat c y ↔ J.ext d y) (n : Nat) (x : Dom) :
    (σ.XJ J).sat (.atMost n r c) x ↔ AtMost n fun y => J.prop p x y ∧ J.ext d y := by
  simp only [XInterp.sat, AtMost, σ.trR_rel J hr, hc]

mutual
theorem trC_sat (hnd : ∀ (p : IRI) (x : Dom) (v : Dm.Val), ¬ J.dprop p x v) : ∀ {c : ClassExpr} {x : XC}, σ.trC c = some x → ∀ y : Dom,
    ((σ.XJ J).sat x y ↔ J.ext c y)
  | .cls a, x, h, y => by
      simp only [trC, Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      simp [XInterp.sat, xofOWL, cn, nameAt_idxIn hn, OWL.Interp.ext]
  | .thing, x, h, y => by simp [trC] at h; subst h; simp [XInterp.sat, OWL.Interp.ext]
  | .nothing, x, h, y => by simp [trC] at h; subst h; simp [XInterp.sat, OWL.Interp.ext]
  | .and cs, x, h, y => by
      simp only [trC, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      rw [foldr_and_sat]
      simp only [OWL.Interp.ext]
      exact (trCs_all hnd hl y).1
  | .or cs, x, h, y => by
      simp only [trC, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      rw [foldr_or_sat]
      simp only [OWL.Interp.ext]
      exact (trCs_all hnd hl y).2
  | .not c, x, h, y => by
      simp only [trC, Option.map_eq_some_iff] at h
      obtain ⟨d, hd, rfl⟩ := h
      simp only [XInterp.sat, OWL.Interp.ext, trC_sat hnd hd y]
  | .some p c, x, h, y => by
      simp only [trC] at h
      split at h
      · rename_i r d hr hd
        cases h
        simp only [XInterp.sat, OWL.Interp.ext, σ.trR_rel J hr, trC_sat hnd hd]
      · cases h
  | .all p c, x, h, y => by
      simp only [trC] at h
      split at h
      · rename_i r d hr hd
        cases h
        simp only [XInterp.sat, OWL.Interp.ext, σ.trR_rel J hr, trC_sat hnd hd]
      · cases h
  | .oneOf as, x, h, y => by
      simp only [trC, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      rw [σ.oneOf_sat J hl y]; simp [OWL.Interp.ext]
  | .hasValue p a, x, h, y => by
      simp only [trC] at h
      split at h
      · rename_i r i hr hi
        cases h
        simp only [XInterp.sat, OWL.Interp.ext, σ.trR_rel J hr, σ.trI_ind J hi, exists_eq_right]
      · cases h
  | .hasSelf p, x, h, y => by
      simp only [trC, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      simp only [XInterp.sat, OWL.Interp.ext, σ.trR_rel J hr]
  | .min n p c, x, h, y => by
      simp only [trC] at h
      split at h
      · rename_i r d hr hd
        cases h
        rw [σ.atLeast_iff J hr (trC_sat hnd hd)]; simp only [OWL.Interp.ext]
      · cases h
  | .max n p c, x, h, y => by
      simp only [trC] at h
      split at h
      · rename_i r d hr hd
        cases h
        rw [σ.atMost_iff J hr (trC_sat hnd hd)]; simp only [OWL.Interp.ext]
      · cases h
  | .exact n p c, x, h, y => by
      simp only [trC] at h
      split at h
      · rename_i r d hr hd
        cases h
        simp only [XInterp.sat.eq_6]
        rw [σ.atLeast_iff J hr (trC_sat hnd hd), σ.atMost_iff J hr (trC_sat hnd hd)]; simp only [OWL.Interp.ext]
      · cases h
  | .dataSome dp r, x, h, y => by
      cases dp <;> simp [trC] at h
      subst h; simp [XInterp.sat, OWL.Interp.ext, OWL.Interp.dp, hnd]
  | .dataAll dp r, x, h, y => by
      cases dp <;> simp [trC] at h
      subst h; simp [XInterp.sat, OWL.Interp.ext, OWL.Interp.dp, hnd]
  | .dataHasValue dp l, x, h, y => by
      cases dp <;> simp [trC] at h
      subst h; simp [XInterp.sat, OWL.Interp.ext, OWL.Interp.dp, hnd]
  | .dataMin n dp r, x, h, y => by
      cases dp <;> simp [trC] at h
      subst h
      simp only [OWL.Interp.ext, OWL.Interp.dp, AtLeast]
      by_cases hn : n = 0
      · subst hn; simp [XInterp.sat]
      · simp only [hn, if_false, XInterp.sat, false_iff, not_exists, not_and]
        intro l _ hl hall
        cases l with
        | nil => simp at hl; exact hn hl.symm
        | cons v _ => exact hnd _ _ _ (hall v (by simp)).1
  | .dataMax n dp r, x, h, y => by
      cases dp <;> simp [trC] at h
      subst h
      simp only [OWL.Interp.ext, OWL.Interp.dp, AtMost, XInterp.sat, true_iff]
      intro l _ hall
      cases l with
      | nil => simp
      | cons v _ => exact absurd (hall v (by simp)).1 (hnd _ _ _)
  | .dataExact n dp r, x, h, y => by
      cases dp <;> simp [trC] at h
      subst h
      rename_i q
      simp only [OWL.Interp.ext, OWL.Interp.dp, AtLeast, AtMost]
      have hmax : ∀ l : List Dm.Val, l.Nodup → (∀ v ∈ l, J.dprop q y v ∧ J.drExt r v) → l.length ≤ n :=
        fun l _ hall => by
          cases l with
          | nil => simp
          | cons v _ => exact absurd (hall v (by simp)).1 (hnd _ _ _)
      constructor
      · intro hs
        by_cases hn : n = 0
        · subst hn; exact ⟨⟨[], by simp⟩, hmax⟩
        · simp [hn, XInterp.sat] at hs
      · rintro ⟨⟨l, -, hl, hall⟩, -⟩
        cases l with
        | nil => simp at hl; subst hl; simp [XInterp.sat]
        | cons v _ => exact absurd (hall v (by simp)).1 (hnd _ _ _)
theorem trCs_all (hnd : ∀ (p : IRI) (x : Dom) (v : Dm.Val), ¬ J.dprop p x v) : ∀ {cs : List ClassExpr} {l : List XC}, σ.trCs cs = some l → ∀ y : Dom,
    ((∀ c ∈ l, (σ.XJ J).sat c y) ↔ ∀ c, c ∈ cs → J.ext c y) ∧
    ((∃ c ∈ l, (σ.XJ J).sat c y) ↔ ∃ c, ∃ _ : c ∈ cs, J.ext c y)
  | [], l, h, y => by simp [trCs] at h; subst h; simp
  | c :: cs, l, h, y => by
      simp only [trCs] at h
      split at h
      · rename_i x l' hx hl
        cases h
        have ih := trCs_all hnd hl y
        have hc := trC_sat hnd hx y
        simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, exists_prop] at ih ⊢
        rw [hc, ih.1, ih.2]
        exact ⟨Iff.rfl, by simp⟩
      · cases h
end

end Sig


namespace Sig

variable (σ : Sig)
variable {Dm : DatatypeMap} {Dom : Type} (J : OWL.Interp Dm Dom)

/-- What a piece says about an interpretation (read in the object language). -/
def Holds (p : Piece) : Prop :=
  (∀ g ∈ p.gcis, ∀ x, (σ.XJ J).sat g.lhs x → (σ.XJ J).sat g.rhs x) ∧
  (∀ a ∈ p.rias, (σ.XJ J).modelsRIA a) ∧ (∀ n ∈ p.trans, (σ.XJ J).TransRole n) ∧
  (∀ t ∈ p.types, (σ.XJ J).sat t.2 ((σ.XJ J).ind t.1)) ∧
  (∀ t ∈ p.roles, (σ.XJ J).rel t.1 ((σ.XJ J).ind t.2.1) ((σ.XJ J).ind t.2.2)) ∧
  (∀ d ∈ p.diff, (σ.XJ J).ind d.1 ≠ (σ.XJ J).ind d.2)

theorem gci2_sound (hnd : ∀ (p : IRI) (x : Dom) (v : Dm.Val), ¬ J.dprop p x v) {c d : ClassExpr} {g : XGCI} (h : σ.gci2 c d = some g)
    (hg : ∀ x, (σ.XJ J).sat g.lhs x → (σ.XJ J).sat g.rhs x) : ∀ x, J.ext c x → J.ext d x := by
  simp only [gci2] at h
  split at h
  · rename_i x y hx hy
    cases h
    intro z hz
    rw [← σ.trC_sat J hnd hy]; rw [← σ.trC_sat J hnd hx] at hz; exact hg z hz
  · cases h

theorem ria2_sound {r s : ObjProp} {a : RIA} (h : σ.ria2 r s = some a)
    (ha : (σ.XJ J).modelsRIA a) : ∀ x y, J.prop r x y → J.prop s x y := by
  simp only [ria2] at h
  split at h
  · rename_i x y hx hy
    cases h
    intro u v huv
    rw [← σ.trR_rel J hy]; rw [← σ.trR_rel J hx] at huv; exact ha u v huv
  · cases h

theorem ind2_sound {a b : Individual} {d : Nat × Nat} (h : σ.ind2 a b = some d)
    (hd : (σ.XJ J).ind d.1 ≠ (σ.XJ J).ind d.2) : J.ind a ≠ J.ind b := by
  simp only [ind2] at h
  split at h
  · rename_i x y hx hy
    cases h
    rwa [σ.trI_ind J hx, σ.trI_ind J hy] at hd
  · cases h

theorem pw_of_mem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.Pairwise.cons (fun b hb => h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb))
      (pw_of_mem fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

theorem atMost1 {P : Dom → Prop} (h : ∀ l : List Dom, l.Nodup → (∀ y ∈ l, P y) → l.length ≤ 1)
    {y z : Dom} (hy : P y) (hz : P z) : y = z := by
  by_contra hne
  have := h [y, z] (by simp [hne]) (by simp [hy, hz])
  simp at this

theorem trAx_sound (hnd : ∀ (p : IRI) (x : Dom) (v : Dm.Val), ¬ J.dprop p x v) {ax : Axiom} {p : Piece} (h : σ.trAx ax = some p) (hp : σ.Holds J p)
    (N : List IRI) : J.sat N ax := by
  obtain ⟨hg, hr, ht, hty, hro, hdi⟩ := hp
  cases ax with
  | subClassOf c d =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨g, hg', rfl⟩ := h
      exact σ.gci2_sound J hnd hg' (hg g (by simp))
  | equivalentClasses cs =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨gs, hgs, rfl⟩ := h
      intro c hc d hd
      obtain ⟨g, hgm, hg'⟩ := omap_mem hgs _ (mem_allPairs hc hd)
      exact σ.gci2_sound J hnd hg' (hg g hgm)
  | disjointClasses cs =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨gs, hgs, rfl⟩ := h
      refine pairwise_of_pairsL fun q hq x hx => ?_
      obtain ⟨g, hgm, hg'⟩ := omap_mem hgs _ hq
      have := σ.gci2_sound J hnd hg' (hg g hgm) x
      simp [OWL.Interp.ext] at this
      exact this hx.1 hx.2
  | domain r c =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨g, hg', rfl⟩ := h
      intro x y hxy
      exact σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp only [OWL.Interp.ext]; exact ⟨y, hxy, trivial⟩)
  | range r c =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨g, hg', rfl⟩ := h
      intro x y hxy
      have := σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp [OWL.Interp.ext])
      simp only [OWL.Interp.ext] at this
      exact this y hxy
  | subObjectPropertyOf rs s =>
      match rs, h with
      | [r], h =>
        simp only [trAx, Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        rintro x y ⟨z, hxz, hz⟩
        simp only [OWL.Interp.chain] at hz; subst hz
        exact σ.ria2_sound J ha (hr a (by simp)) x z hxz
      | [], h => simp [trAx] at h
      | _ :: _ :: _, h => simp [trAx] at h
  | equivalentObjectProperties rs =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨as, has, rfl⟩ := h
      intro r hr' s hs
      obtain ⟨a, ham, ha⟩ := omap_mem has _ (mem_allPairs hr' hs)
      exact σ.ria2_sound J ha (hr a ham)
  | inverseObjectProperties r s =>
      simp only [trAx] at h
      split at h
      · rename_i x y hx hy
        cases h
        intro u v
        rw [← σ.trR_rel J hx, ← σ.trR_rel J hy]
        constructor
        · intro h1
          have := hr ⟨x, y.inverse⟩ (by simp) u v h1
          rwa [XInterp.rel_inverse] at this
        · intro h1
          apply hr ⟨y.inverse, x⟩ (by simp) u v
          rwa [XInterp.rel_inverse]
      · cases h
  | transitive r =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      intro u v w h1 h2
      rw [← σ.trR_rel J hx] at h1 h2 ⊢
      exact XInterp.rel_trans _ (ht x.name (by simp)) h1 h2
  | symmetric r =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      intro u v huv
      rw [← σ.trR_rel J hx] at huv ⊢
      have := hr ⟨x, x.inverse⟩ (by simp) u v huv
      rwa [XInterp.rel_inverse] at this
  | declareClass _ | declareObjectProperty _ | declareDataProperty _
  | declareNamedIndividual _ | declareDatatype _ | declareAnnotationProperty _ => trivial
  | disjointUnion a cs =>
      simp only [trAx] at h
      split at h
      · rename_i g₁ g₂ gs h1 h2 h3
        cases h
        refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, pairwise_of_pairsL fun q hq x hx => ?_⟩
        · have := σ.gci2_sound J hnd h1 (hg g₁ (by simp)) x (by simpa [OWL.Interp.ext] using hx)
          simpa [OWL.Interp.ext] using this
        · have := σ.gci2_sound J hnd h2 (hg g₂ (by simp)) x (by simpa [OWL.Interp.ext] using hx)
          simpa [OWL.Interp.ext] using this
        · obtain ⟨g, hgm, hg'⟩ := omap_mem h3 _ hq
          have := σ.gci2_sound J hnd hg' (hg g (by simp [hgm])) x
          simp [OWL.Interp.ext] at this
          exact this hx.1 hx.2
      · cases h
  | functional r =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨g, hg', rfl⟩ := h
      intro x y z hy hz
      have := σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp [OWL.Interp.ext])
      simp only [OWL.Interp.ext, AtMost] at this
      exact atMost1 this ⟨hy, trivial⟩ ⟨hz, trivial⟩
  | inverseFunctional r =>
      cases r with
      | named n =>
        simp only [trAx, Option.map_eq_some_iff] at h
        obtain ⟨g, hg', rfl⟩ := h
        intro x y z hy hz
        have := σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp [OWL.Interp.ext])
        simp only [OWL.Interp.ext, AtMost, OWL.Interp.prop] at this
        exact atMost1 this ⟨hy, trivial⟩ ⟨hz, trivial⟩
      | inv n =>
        simp only [trAx, Option.map_eq_some_iff] at h
        obtain ⟨g, hg', rfl⟩ := h
        intro x y z hy hz
        have := σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp [OWL.Interp.ext])
        simp only [OWL.Interp.ext, AtMost, OWL.Interp.prop] at this hy hz
        exact atMost1 this ⟨hy, trivial⟩ ⟨hz, trivial⟩
      | top => simp [trAx] at h
      | bot => simp [trAx] at h
  | reflexive r =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨g, hg', rfl⟩ := h
      intro x
      have := σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp [OWL.Interp.ext])
      simpa [OWL.Interp.ext] using this
  | irreflexive r =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨g, hg', rfl⟩ := h
      intro x
      have := σ.gci2_sound J hnd hg' (hg g (by simp)) x (by simp [OWL.Interp.ext])
      simpa [OWL.Interp.ext] using this
  | sameIndividual as =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨ts, hts, rfl⟩ := h
      intro a ha b hb
      obtain ⟨t, htm, ht'⟩ := omap_mem hts _ (mem_allPairs ha hb)
      simp only at ht'
      split at ht'
      · rename_i i j hi hj
        cases ht'
        have := hty _ htm
        simp only [XInterp.sat] at this
        rwa [σ.trI_ind J hi, σ.trI_ind J hj] at this
      · cases ht'
  | differentIndividuals as =>
      simp only [trAx, Option.map_eq_some_iff] at h
      obtain ⟨ds, hds, rfl⟩ := h
      refine pairwise_of_pairsL fun q hq => ?_
      obtain ⟨d, hdm, hd⟩ := omap_mem hds _ hq
      exact σ.ind2_sound J hd (hdi d hdm)
  | classAssertion c a =>
      simp only [trAx] at h
      split at h
      · rename_i x i hx hi
        cases h
        have := hty (i, x) (by simp)
        simp only at this
        rwa [σ.trC_sat J hnd hx, σ.trI_ind J hi] at this
      · cases h
  | objectPropertyAssertion r a b =>
      simp only [trAx] at h
      split at h
      · rename_i x i j hx hi hj
        cases h
        have := hro (x, i, j) (by simp)
        simp only at this
        rwa [σ.trR_rel J hx, σ.trI_ind J hi, σ.trI_ind J hj] at this
      · cases h
  | negativeObjectPropertyAssertion r a b =>
      simp only [trAx] at h
      split at h
      · rename_i x i j hx hi hj
        cases h
        have := hty (i, .not (.some x (.nom j))) (by simp)
        simp only [XInterp.sat, σ.trR_rel J hx, σ.trI_ind J hi, σ.trI_ind J hj,
          exists_eq_right] at this
        exact this
      · cases h
  | subDataPropertyOf dp q =>
      cases dp <;> simp [trAx] at h
      intro x v hv; exact absurd hv (hnd _ _ _)
  | dataDomain dp c =>
      cases dp <;> simp [trAx] at h
      intro x v hv; exact absurd hv (hnd _ _ _)
  | dataRange dp r =>
      cases dp <;> simp [trAx] at h
      intro x v hv; exact absurd hv (hnd _ _ _)
  | functionalData dp =>
      cases dp <;> simp [trAx] at h
      intro x v w hv; exact absurd hv (hnd _ _ _)
  | negativeDataPropertyAssertion dp a l =>
      cases dp <;> simp [trAx] at h
      rintro ⟨v, -, hv⟩; exact hnd _ _ _ hv
  | equivalentDataProperties ps =>
      simp only [trAx] at h
      split at h
      · rename_i hall
        intro q hq q' _ x v hv
        have := List.all_eq_true.1 hall q hq
        cases q with
        | named n => exact absurd hv (hnd _ _ _)
        | _ => simp at this
      · cases h
  | disjointDataProperties ps =>
      simp only [trAx] at h
      split at h
      · rename_i hall
        refine pw_of_mem fun q hq q' _ x v hv => ?_
        have := List.all_eq_true.1 hall q hq
        cases q with
        | named n => exact hnd _ _ _ hv.1
        | _ => simp at this
      · cases h
  | hasKey c rs ps =>
      simp only [trAx] at h
      split at h
      · rename_i hany
        obtain ⟨q, hq, hqn⟩ := List.any_eq_true.1 hany
        intro x y _ _ _ _ _ hp
        obtain ⟨v, hv, -⟩ := hp q hq
        cases q with
        | named n => exact absurd hv (hnd _ _ _)
        | _ => simp at hqn
      · cases h
  | _ => simp [trAx] at h

/-- **Every model of the translation is a model of the source.** -/
theorem trOnt_model (hnd : ∀ (p : IRI) (x : Dom) (v : Dm.Val), ¬ J.dprop p x v) {O : Ontology} {X : XTBox} {A : XABox} (h : σ.trOnt O = some (X, A))
    (hm : OWL.Model (X.toOWL σ.cn σ.rn σ.inm A) J) : OWL.Model O J := by
  simp only [trOnt, Option.map_eq_some_iff] at h
  obtain ⟨ps, hps, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨⟨hg, hr, ht, -⟩, hty, hro, hdi⟩ := xofOWL_models J hm
  intro ax hax
  obtain ⟨p, hp, hpa⟩ := omap_mem hps ax hax
  refine σ.trAx_sound J hnd hpa ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ _
  · exact fun g hgm => hg g (List.mem_flatMap.2 ⟨p, hp, hgm⟩)
  · exact fun a ham => hr a (List.mem_flatMap.2 ⟨p, hp, ham⟩)
  · exact fun n hn => ht n (List.mem_flatMap.2 ⟨p, hp, hn⟩)
  · exact fun t htm => hty t (List.mem_flatMap.2 ⟨p, hp, htm⟩)
  · exact fun t htm => hro t (List.mem_flatMap.2 ⟨p, hp, htm⟩)
  · exact fun d hdm => hdi d (List.mem_flatMap.2 ⟨p, hp, hdm⟩)

end Sig

end ContextCalculus.KoncludeHT.Cert
