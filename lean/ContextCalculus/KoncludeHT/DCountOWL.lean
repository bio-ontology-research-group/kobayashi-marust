import ContextCalculus.KoncludeHT.DCount

/-!
# The datatype fragment against the OWL 2 direct semantics

The two-sorted semantics of `DType`/`DCount` is linked to `OWL.Interp`:
data roles become data properties (`dprop`), data atoms become data ranges
(`drExt`), object concepts with data quantifiers become `DataSomeValuesFrom`,
`DataAllValuesFrom`, `DataMinCardinality` and `DataMaxCardinality`
(`XC.toOWLD`), data role inclusions become `SubDataPropertyOf`.  The
datatype map `Dm` is fixed: OWL's own `Inconsistent` and `EntailsSub`
quantify over every datatype map (so they never see that `xsd:boolean` has
two values), so the statements here are relative to `Dm`
(`DInconsistent`, `DEntailsSub`).  The hypothesis `hext` says that the
range of every data atom has the extension `ext` whatever the
interpretation of datatypes outside the map (true for datatypes of the map,
facet restrictions of them, `DataOneOf` literals and Boolean combinations).

`hasD_iff_owl`, `dentails_iff_owl`: the two-sorted semantics and OWL over
`Dm` agree.  `ddataC_owl_exact`, `ddataC_owl_subsumption`: the restricted
search on the translated input decides OWL consistency and subsumption over
`Dm` for the datatype fragment with value counts (finite ranges, literals).
Literals: `DataHasValue(p l)` and the data assertion `p(a, l)` are
`DataSomeValuesFrom(p DataOneOf(l))` (`owl_dataHasValue`,
`owl_dataAssertion`), a literal atom has the extension `{l}` (`lit_ext`) and
the count axiom `(L, 1)` is valid (`lit_count`).
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

open ContextCalculus.OWL (IRI)

/-- Names of the OWL entities: classes, object properties, individuals, data
properties, and the data range of each data atom. -/
structure DNames where
  cn : Nat → IRI
  rn : Nat → IRI
  inm : Nat → IRI
  dpn : Nat → IRI
  drg : Nat → OWL.DataRange

def DNames.Inj (N : DNames) : Prop :=
  Function.Injective N.cn ∧ Function.Injective N.rn ∧ Function.Injective N.inm ∧
    Function.Injective N.dpn

/-- Data concepts as data ranges. -/
def XC.toDR (drg : Nat → OWL.DataRange) : XC → OWL.DataRange
  | .top => .datatype OWL.rdfsLiteral
  | .bottom => .not (.datatype OWL.rdfsLiteral)
  | .atom a => drg a
  | .not c => .not (c.toDR drg)
  | .and c d => .and [c.toDR drg, d.toDR drg]
  | .or c d => .or [c.toDR drg, d.toDR drg]
  | _ => .datatype OWL.rdfsLiteral

/-- Object concepts of the datatype fragment as OWL class expressions. -/
def XC.toOWLD (N : DNames) (S : DSig) : XC → OWL.ClassExpr
  | .top => .thing
  | .bottom => .nothing
  | .atom a => .cls (N.cn a)
  | .nom i => .oneOf [.named (N.inm i)]
  | .not c => .not (c.toOWLD N S)
  | .and c d => .and [c.toOWLD N S, d.toOWLD N S]
  | .or c d => .or [c.toOWLD N S, d.toOWLD N S]
  | .some r c => if r.name ∈ S.dr then .dataSome (.named (N.dpn r.name)) (c.toDR N.drg)
      else .some (r.toOWL N.rn) (c.toOWLD N S)
  | .all r c => if r.name ∈ S.dr then .dataAll (.named (N.dpn r.name)) (c.toDR N.drg)
      else .all (r.toOWL N.rn) (c.toOWLD N S)
  | .atLeast n r c => if r.name ∈ S.dr then .dataMin n (.named (N.dpn r.name)) (c.toDR N.drg)
      else .min n (r.toOWL N.rn) (c.toOWLD N S)
  | .atMost n r c => if r.name ∈ S.dr then .dataMax n (.named (N.dpn r.name)) (c.toDR N.drg)
      else .max n (r.toOWL N.rn) (c.toOWLD N S)
  | .self r => .hasSelf (r.toOWL N.rn)
  | .allw _ _ => .thing

def RIA.toOWLD (N : DNames) (S : DSig) (a : RIA) : OWL.Axiom :=
  if a.sub.name ∈ S.dr then .subDataPropertyOf (.named (N.dpn a.sub.name)) (.named (N.dpn a.sup.name))
  else .subObjectPropertyOf [a.sub.toOWL N.rn] (a.sup.toOWL N.rn)

/-- The OWL ontology of a datatype-fragment TBox and ABox. -/
def XTBox.toOWLD (N : DNames) (S : DSig) (O : XTBox) (A : XABox) : OWL.Ontology where
  axioms :=
    O.gcis.map (fun g => .subClassOf (g.lhs.toOWLD N S) (g.rhs.toOWLD N S)) ++
    O.rias.map (RIA.toOWLD N S) ++
    O.trans.map (fun n => .transitive (.named (N.rn n))) ++
    A.types.map (fun p => .classAssertion (p.2.toOWLD N S) (.named (N.inm p.1))) ++
    A.roles.map (fun p => .objectPropertyAssertion (p.1.toOWL N.rn) (.named (N.inm p.2.1))
      (.named (N.inm p.2.2))) ++
    A.diff.map (fun p => .differentIndividuals [.named (N.inm p.1), .named (N.inm p.2)])

/-- OWL inconsistency over the datatype map `Dm`. -/
def DInconsistent (Dm : OWL.DatatypeMap) (Ont : OWL.Ontology) : Prop :=
  ∀ (Domain : Type) [Nonempty Domain] (J : OWL.Interp Dm Domain), ¬ OWL.Model Ont J

/-- OWL subsumption between class IRIs over the datatype map `Dm`. -/
def DEntailsSub (Dm : OWL.DatatypeMap) (Ont : OWL.Ontology) (A B : IRI) : Prop :=
  ∀ (Domain : Type) [Nonempty Domain] (J : OWL.Interp Dm Domain), OWL.Model Ont J →
    ∀ x, J.cls A x → J.cls B x

/-! ## Lists through an injective map -/

theorem exists_map_pre {α β : Type} (f : α → β) : ∀ {l : List β}, (∀ y ∈ l, ∃ x, y = f x) →
    ∃ l' : List α, l = l'.map f
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
      obtain ⟨x, rfl⟩ := h y (by simp)
      obtain ⟨l', hl'⟩ := exists_map_pre f (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact ⟨x :: l', by rw [hl']; rfl⟩

theorem cnt_map {α β : Type} {f : α → β} (hf : Function.Injective f) {P : β → Prop} {Q : α → Prop}
    (hPQ : ∀ y, P y ↔ ∃ x, y = f x ∧ Q x) (n : Nat) :
    ((∃ l : List β, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, P y) ↔
      (∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, Q y)) ∧
    ((∀ l : List β, l.Nodup → (∀ y ∈ l, P y) → l.length ≤ n) ↔
      (∀ l : List α, l.Nodup → (∀ y ∈ l, Q y) → l.length ≤ n)) := by
  have back : ∀ l : List β, (∀ y ∈ l, P y) → ∃ l' : List α, l = l'.map f ∧ ∀ x ∈ l', Q x := by
    intro l hl
    obtain ⟨l', rfl⟩ := exists_map_pre f (fun y hy => ((hPQ y).1 (hl y hy)).imp fun _ h => h.1)
    refine ⟨l', rfl, fun x hx => ?_⟩
    obtain ⟨x', h1, h2⟩ := (hPQ _).1 (hl _ (List.mem_map.2 ⟨x, hx, rfl⟩))
    rw [hf h1]; exact h2
  have fwd : ∀ l' : List α, (∀ x ∈ l', Q x) → ∀ y ∈ l'.map f, P y := by
    intro l' hl' y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (hPQ _).2 ⟨x, rfl, hl' x hx⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨l, hnd, hlen, hl⟩
    obtain ⟨l', rfl, hq⟩ := back l hl
    exact ⟨l', hnd.of_map f, by simpa using hlen, hq⟩
  · rintro ⟨l', hnd, hlen, hl'⟩
    exact ⟨l'.map f, hnd.map hf, by simpa using hlen, fwd l' hl'⟩
  · intro h l' hnd hl'
    simpa using h (l'.map f) (hnd.map hf) (fwd l' hl')
  · intro h l hnd hl
    obtain ⟨l', rfl, hq⟩ := back l hl
    simpa using h l' (hnd.of_map f) hq

/-! ## From OWL interpretations to two-sorted ones -/

section OfOWL

variable (N : DNames) (S : DSig) {Dm : OWL.DatatypeMap} (ext : Nat → Dm.Val → Prop)
  {Domain : Type} (J : OWL.Interp Dm Domain)

/-- The two-sorted interpretation of an OWL interpretation. -/
def dofOWL : XInterp (Domain ⊕ Dm.Val) where
  atom a y := match y with
    | .inl x => J.cls (N.cn a) x
    | .inr v => ext a v
  role n y z := match y, z with
    | .inl x, .inl x' => n ∉ S.dr ∧ J.role (N.rn n) x x'
    | .inl x, .inr v => n ∈ S.dr ∧ J.dprop (N.dpn n) x v
    | _, _ => False
  ind i := .inl (J.ind (.named (N.inm i)))

variable {N S ext J}

theorem dofOWL_relO {r : Role} (hr : ORole S r) (x : Domain) (y : Domain ⊕ Dm.Val) :
    (dofOWL N S ext J).rel r (.inl x) y ↔ ∃ x', y = .inl x' ∧ J.prop (r.toOWL N.rn) x x' := by
  rcases r with ⟨n, b⟩
  have hn := hr.2
  cases b <;> rcases y with x' | v <;>
    simp [XInterp.rel, XInterp.toInterp, Interp.rel, dofOWL, Role.toOWL, OWL.Interp.prop, hn]

theorem dofOWL_relD {n : Nat} (hn : n ∈ S.dr) (x : Domain) (y : Domain ⊕ Dm.Val) :
    (dofOWL N S ext J).rel ⟨n, false⟩ (.inl x) y ↔ ∃ v, y = .inr v ∧ J.dprop (N.dpn n) x v := by
  rw [rel_pos]
  rcases y with x' | v <;> simp [dofOWL, hn]

theorem dofOWL_data (hext : ∀ a ∈ S.da, ∀ v, ext a v ↔ J.drExt (N.drg a) v) :
    ∀ c : XC, c.DataC S.da → ∀ v, ((dofOWL N S ext J).sat c (.inr v) ↔ J.drExt (c.toDR N.drg) v) := by
  intro c
  induction c with
  | top => intros; simp [XInterp.sat, XC.toDR, OWL.Interp.drExt, OWL.DataRange.ext, OWL.DatatypeMap.dtExt]
  | bottom => intros; simp [XInterp.sat, XC.toDR, OWL.Interp.drExt, OWL.DataRange.ext, OWL.DatatypeMap.dtExt]
  | atom a => intro hc v; exact hext a hc v
  | not c ih => intro hc v; simp only [XInterp.sat, XC.toDR, OWL.Interp.drExt, OWL.DataRange.ext] at ih ⊢; rw [ih hc v]
  | and c d ihc ihd =>
      intro hc v
      simp only [XInterp.sat, XC.toDR, OWL.Interp.drExt] at ihc ihd ⊢
      rw [OWL.DataRange.ext]
      simp [ihc hc.1 v, ihd hc.2 v]
  | or c d ihc ihd =>
      intro hc v
      simp only [XInterp.sat, XC.toDR, OWL.Interp.drExt] at ihc ihd ⊢
      rw [OWL.DataRange.ext]
      simp [ihc hc.1 v, ihd hc.2 v]
  | _ => intro hc; exact absurd hc id

theorem dofOWL_obj (hext : ∀ a ∈ S.da, ∀ v, ext a v ↔ J.drExt (N.drg a) v) :
    ∀ c : XC, c.ObjC S → ∀ x, ((dofOWL N S ext J).sat c (.inl x) ↔ J.ext (c.toOWLD N S) x) := by
  have hD := dofOWL_data (N := N) (S := S) (ext := ext) (J := J) hext
  -- the successor characterisations
  have chO : ∀ (r : Role), ORole S r → ∀ (c : XC) (P : Domain → Prop),
      (∀ x, (dofOWL N S ext J).sat c (.inl x) ↔ P x) → ∀ x (y : Domain ⊕ Dm.Val),
      ((dofOWL N S ext J).rel r (.inl x) y ∧ (dofOWL N S ext J).sat c y) ↔
        ∃ x', y = .inl x' ∧ (J.prop (r.toOWL N.rn) x x' ∧ P x') := by
    intro r hr c P hP x y
    rw [dofOWL_relO hr]
    constructor
    · rintro ⟨⟨x', rfl, h⟩, hs⟩; exact ⟨x', rfl, h, (hP x').1 hs⟩
    · rintro ⟨x', rfl, h, hs⟩; exact ⟨⟨x', rfl, h⟩, (hP x').2 hs⟩
  have chD : ∀ (n : Nat), n ∈ S.dr → ∀ (c : XC), c.DataC S.da → ∀ x (y : Domain ⊕ Dm.Val),
      ((dofOWL N S ext J).rel ⟨n, false⟩ (.inl x) y ∧ (dofOWL N S ext J).sat c y) ↔
        ∃ v, y = .inr v ∧ (J.dp (.named (N.dpn n)) x v ∧ J.drExt (c.toDR N.drg) v) := by
    intro n hn c hc x y
    rw [dofOWL_relD hn]
    constructor
    · rintro ⟨⟨v, rfl, h⟩, hs⟩; exact ⟨v, rfl, h, (hD c hc v).1 hs⟩
    · rintro ⟨v, rfl, h, hs⟩; exact ⟨⟨v, rfl, h⟩, (hD c hc v).2 hs⟩
  intro c
  induction c with
  | top => intros; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext]
  | bottom => intros; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext]
  | atom a => intros; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext, dofOWL]
  | nom i => intros; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext, dofOWL]
  | not c ih => intro hc x; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext, ih hc x]
  | and c d ihc ihd => intro hc x; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext, ihc hc.1 x, ihd hc.2 x]
  | or c d ihc ihd => intro hc x; simp [XInterp.sat, XC.toOWLD, OWL.Interp.ext, ihc hc.1 x, ihd hc.2 x]
  | self r =>
      intro hc x
      simp only [XInterp.sat, XC.toOWLD, OWL.Interp.ext, dofOWL_relO hc, Sum.inl.injEq]
      exact ⟨fun ⟨x', h1, h2⟩ => h1 ▸ h2, fun h => ⟨x, rfl, h⟩⟩
  | allw w c _ => intro hc; exact absurd hc id
  | some r c ih =>
      intro hc x
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · have h := chO r hr c _ (ih hc) x
        simp only [XInterp.sat, XC.toOWLD, if_neg hr.2, OWL.Interp.ext]
        constructor
        · rintro ⟨y, hy⟩; obtain ⟨x', -, h1, h2⟩ := (h y).1 hy; exact ⟨x', h1, h2⟩
        · rintro ⟨x', h1, h2⟩; exact ⟨_, (h _).2 ⟨x', rfl, h1, h2⟩⟩
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        have h := chD n hn c hc x
        simp only [XInterp.sat, XC.toOWLD, if_pos hn, OWL.Interp.ext]
        constructor
        · rintro ⟨y, hy⟩; obtain ⟨v, -, h1, h2⟩ := (h y).1 hy; exact ⟨v, h1, h2⟩
        · rintro ⟨v, h1, h2⟩; exact ⟨_, (h _).2 ⟨v, rfl, h1, h2⟩⟩
  | all r c ih =>
      intro hc x
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · simp only [XInterp.sat, XC.toOWLD, if_neg hr.2, OWL.Interp.ext]
        constructor
        · intro h x' hx'
          exact (ih hc x').1 (h _ ((dofOWL_relO hr x _).2 ⟨x', rfl, hx'⟩))
        · intro h y hy
          obtain ⟨x', rfl, h1⟩ := (dofOWL_relO hr x y).1 hy
          exact (ih hc x').2 (h x' h1)
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        simp only [XInterp.sat, XC.toOWLD, if_pos hn, OWL.Interp.ext]
        constructor
        · intro h v hv
          exact (hD c hc v).1 (h _ ((dofOWL_relD hn x _).2 ⟨v, rfl, hv⟩))
        · intro h y hy
          obtain ⟨v, rfl, h1⟩ := (dofOWL_relD hn x y).1 hy
          exact (hD c hc v).2 (h v h1)
  | atLeast m r c ih =>
      intro hc x
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · simp only [XInterp.sat, XC.toOWLD, if_neg hr.2, OWL.Interp.ext, OWL.AtLeast]
        exact (cnt_map Sum.inl_injective (chO r hr c _ (ih hc) x) m).1
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        simp only [XInterp.sat, XC.toOWLD, if_pos hn, OWL.Interp.ext, OWL.AtLeast]
        exact (cnt_map Sum.inr_injective (chD n hn c hc x) m).1
  | atMost m r c ih =>
      intro hc x
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · simp only [XInterp.sat, XC.toOWLD, if_neg hr.2, OWL.Interp.ext, OWL.AtMost]
        exact (cnt_map Sum.inl_injective (chO r hr c _ (ih hc) x) m).2
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        simp only [XInterp.sat, XC.toOWLD, if_pos hn, OWL.Interp.ext, OWL.AtMost]
        exact (cnt_map Sum.inr_injective (chD n hn c hc x) m).2

/-- **An OWL model over `Dm` gives a two-sorted model.** -/
theorem dofOWL_model {O : XTBox} {A : XABox} {axD : List XGCI} (hF : DFrag S axD O A)
    (hext : ∀ a ∈ S.da, ∀ v, ext a v ↔ J.drExt (N.drg a) v)
    (hJ : OWL.Model (O.toOWLD N S A) J) : IsDModel S ext O A (dofOWL N S ext J) := by
  have mem : ∀ ax, ax ∈ (O.toOWLD N S A).axioms → J.sat (O.toOWLD N S A).namedIndividuals ax :=
    fun ax hax => hJ ax hax
  simp only [XTBox.toOWLD, List.mem_append, List.mem_map] at mem
  have hobj := dofOWL_obj (N := N) (S := S) (ext := ext) (J := J) hext
  refine ⟨?_, ?_, fun _ _ _ => Iff.rfl, fun i => ⟨_, rfl⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dofOWL] at h
    · exact absurd hn h.1
    · exact ⟨o, v', rfl, rfl⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dofOWL] at h
    · exact ⟨o, o', rfl, rfl⟩
    · exact absurd h.1 hn
  · intro g hg o hl
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨g, hg, rfl⟩)))))
    simp only [OWL.Interp.sat] at this
    rw [hobj _ (hF.gcis g hg).1] at hl
    rw [hobj _ (hF.gcis g hg).2]
    exact this o hl
  · intro a ha x y h
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))))
    rcases hF.rias a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [RIA.toOWLD, if_neg h1.2, OWL.Interp.sat] at this
      rcases x with x | v
      · obtain ⟨x', rfl, hx⟩ := (dofOWL_relO h1 x _).1 h
        exact (dofOWL_relO h2 x _).2 ⟨x', rfl, this x x' ⟨x', hx, by simp [OWL.Interp.chain]⟩⟩
      · exfalso
        rcases a with ⟨⟨n, b⟩, sup⟩
        cases b <;> rcases y with y | w <;>
          simp [XInterp.rel, XInterp.toInterp, Interp.rel, dofOWL] at h
        exact h1.2 h.1
    · rcases a with ⟨⟨n₁, b₁⟩, ⟨n₂, b₂⟩⟩
      obtain ⟨hb₁, hn₁⟩ := h1
      obtain ⟨hb₂, hn₂⟩ := h2
      simp only at hb₁ hb₂ hn₁ hn₂; subst hb₁; subst hb₂
      simp only [RIA.toOWLD, if_pos hn₁, OWL.Interp.sat, OWL.Interp.dp] at this
      rcases x with x | v
      · obtain ⟨v, rfl, hv⟩ := (dofOWL_relD hn₁ x _).1 h
        exact (dofOWL_relD hn₂ x _).2 ⟨v, rfl, this x v hv⟩
      · rw [rel_pos] at h; rcases y with y | w <;> simp [dofOWL] at h
  · intro n hn x y z h1 h2
    have := mem _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨n, hn, rfl⟩))))
    simp only [OWL.Interp.sat, OWL.Interp.prop] at this
    have hnd := hF.trans n hn
    rcases x with x | v <;> rcases y with y | w <;> rcases z with z | u <;>
      simp [dofOWL, hnd] at h1 h2 ⊢
    exact this x y z h1 h2
  · intro p hp
    have := mem _ (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
    simp only [OWL.Interp.sat] at this
    show (dofOWL N S ext J).sat p.2 (.inl _)
    rw [hobj _ (hF.types p hp).2]; exact this
  · intro p hp
    have := mem _ (Or.inl (Or.inr ⟨p, hp, rfl⟩))
    simp only [OWL.Interp.sat] at this
    show (dofOWL N S ext J).rel p.1 (.inl _) (.inl _)
    exact (dofOWL_relO (hF.roles p hp).1 _ _).2 ⟨_, rfl, this⟩
  · intro p hp
    have := mem _ (Or.inr ⟨p, hp, rfl⟩)
    simp [OWL.Interp.sat] at this
    show Sum.inl _ ≠ Sum.inl _
    simpa using this

end OfOWL

/-! ## From two-sorted interpretations to OWL ones -/

section ToOWL

variable (N : DNames) {Dm : OWL.DatatypeMap} {Ob : Type}

/-- The OWL interpretation of a two-sorted one. -/
def dtoOWL (I : XInterp (Ob ⊕ Dm.Val)) (x₀ : Ob) : OWL.Interp Dm Ob where
  cls s x := ∃ a, N.cn a = s ∧ I.atom a (.inl x)
  role s x y := ∃ n, N.rn n = s ∧ I.role n (.inl x) (.inl y)
  ind
    | .named s => if h : ∃ i, N.inm i = s then Sum.elim id (fun _ => x₀) (I.ind h.choose) else x₀
    | .anon _ => x₀
  dprop s x v := ∃ n, N.dpn n = s ∧ I.role n (.inl x) (.inr v)
  dtype _ _ := False

variable {N}

theorem rel_congr {D : Type} {I I' : XInterp D} (h : ∀ n x y, I'.role n x y ↔ I.role n x y) (r : Role)
    (x y : D) : I'.rel r x y ↔ I.rel r x y := by
  rcases r with ⟨n, b⟩
  cases b <;> simp [XInterp.rel, XInterp.toInterp, Interp.rel, h]

theorem sat_congrD {S : DSig} {V : Type} {I I' : XInterp (Ob ⊕ V)}
    (hosort : ∀ n, n ∉ S.dr → ∀ x y, I.role n x y → ∃ o o', x = .inl o ∧ y = .inl o')
    (hdsort : ∀ n ∈ S.dr, ∀ x y, I.role n x y → ∃ o v, x = .inl o ∧ y = .inr v)
    (hat : ∀ a o, I'.atom a (.inl o) ↔ I.atom a (.inl o))
    (hatv : ∀ a ∈ S.da, ∀ v, I'.atom a (.inr v) ↔ I.atom a (.inr v))
    (hrole : ∀ n x y, I'.role n x y ↔ I.role n x y) (hind : ∀ i, I'.ind i = I.ind i) :
    ∀ c : XC, c.ObjC S → ∀ o, (I'.sat c (.inl o) ↔ I.sat c (.inl o)) := by
  have hrel := rel_congr hrole
  have hobj : ∀ r : Role, ORole S r → ∀ o y, I.rel r (.inl o) y → ∃ o', y = .inl o' := by
    rintro ⟨n, b⟩ ⟨-, hn⟩ o y h
    cases b
    · obtain ⟨_, o', -, rfl⟩ := hosort n hn _ _ h; exact ⟨o', rfl⟩
    · obtain ⟨o', _, rfl, -⟩ := hosort n hn _ _ h; exact ⟨o', rfl⟩
  have hdat : ∀ r : Role, DRole S r → ∀ o y, I.rel r (.inl o) y → ∃ v, y = .inr v := by
    rintro ⟨n, b⟩ ⟨hb, hn⟩ o y h
    simp at hb; subst hb
    obtain ⟨_, v, -, rfl⟩ := hdsort n hn _ _ h; exact ⟨v, rfl⟩
  have hdata : ∀ c : XC, c.DataC S.da → ∀ v, (I'.sat c (.inr v) ↔ I.sat c (.inr v)) := by
    intro c hc v
    rw [sat_dataC _ c hc, sat_dataC _ c hc]
    exact dsatT_congr (fun a ha => hatv a ha v) c hc
  -- the successor transfer for both kinds of role
  have hpt : ∀ (r : Role) (c : XC), ((ORole S r ∧ c.ObjC S ∧ ∀ o, (I'.sat c (.inl o) ↔ I.sat c (.inl o))) ∨
      (DRole S r ∧ c.DataC S.da)) → ∀ o y, I.rel r (.inl o) y → (I'.sat c y ↔ I.sat c y) := by
    rintro r c (⟨hr, -, ih⟩ | ⟨hr, hc⟩) o y hy
    · obtain ⟨o', rfl⟩ := hobj r hr o y hy; exact ih o'
    · obtain ⟨v, rfl⟩ := hdat r hr o y hy; exact hdata c hc v
  intro c
  induction c with
  | top => intros; simp [XInterp.sat]
  | bottom => intros; simp [XInterp.sat]
  | atom a => intro _ o; exact hat a o
  | nom i => intro _ o; simp [XInterp.sat, hind]
  | not c ih => intro hc o; simp only [XInterp.sat, ih hc o]
  | and c d ihc ihd => intro hc o; simp only [XInterp.sat, ihc hc.1 o, ihd hc.2 o]
  | or c d ihc ihd => intro hc o; simp only [XInterp.sat, ihc hc.1 o, ihd hc.2 o]
  | self r => intro _ o; simp only [XInterp.sat, hrel]
  | allw w c _ => intro hc; exact absurd hc id
  | some r c ih =>
      intro hc o
      have h := hpt r c (hc.imp (fun h => ⟨h.1, h.2, ih h.2⟩) id) o
      simp only [XInterp.sat, hrel]
      exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, (h y h1).1 h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, (h y h1).2 h2⟩⟩
  | all r c ih =>
      intro hc o
      have h := hpt r c (hc.imp (fun h => ⟨h.1, h.2, ih h.2⟩) id) o
      simp only [XInterp.sat, hrel]
      exact ⟨fun h' y h1 => (h y h1).1 (h' y h1), fun h' y h1 => (h y h1).2 (h' y h1)⟩
  | atLeast n r c ih =>
      intro hc o
      have h := hpt r c (hc.imp (fun h => ⟨h.1, h.2, ih h.2⟩) id) o
      simp only [XInterp.sat, hrel]
      exact ⟨fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, fun y hy => ⟨(h3 y hy).1, (h y (h3 y hy).1).1 (h3 y hy).2⟩⟩,
        fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, fun y hy => ⟨(h3 y hy).1, (h y (h3 y hy).1).2 (h3 y hy).2⟩⟩⟩
  | atMost n r c ih =>
      intro hc o
      have h := hpt r c (hc.imp (fun h => ⟨h.1, h.2, ih h.2⟩) id) o
      simp only [XInterp.sat, hrel]
      exact ⟨fun h' l h1 h3 => h' l h1 fun y hy => ⟨(h3 y hy).1, (h y (h3 y hy).1).2 (h3 y hy).2⟩,
        fun h' l h1 h3 => h' l h1 fun y hy => ⟨(h3 y hy).1, (h y (h3 y hy).1).1 (h3 y hy).2⟩⟩

/-- **A two-sorted model gives an OWL model over `Dm`.** -/
theorem dtoOWL_model {S : DSig} {ext : Nat → Dm.Val → Prop} {O : XTBox} {A : XABox}
    {axD : List XGCI} (hF : DFrag S axD O A) (hN : N.Inj)
    (hext : ∀ a ∈ S.da, ∀ (dt : IRI → Dm.Val → Prop) v, ext a v ↔ (N.drg a).ext Dm dt v)
    {I : XInterp (Ob ⊕ Dm.Val)} (hM : IsDModel S ext O A I) (x₀ : Ob) :
    OWL.Model (O.toOWLD N S A) (dtoOWL N I x₀) := by
  obtain ⟨hcn, hrn, hinm, hdpn⟩ := hN
  set J := dtoOWL N I x₀
  have hindJ : ∀ i o, I.ind i = .inl o → J.ind (.named (N.inm i)) = o := by
    intro i o hi
    have h : ∃ j, N.inm j = N.inm i := ⟨i, rfl⟩
    simp only [J, dtoOWL, dif_pos h, hinm h.choose_spec, hi, Sum.elim_inl, id]
  -- `dofOWL` of `J` agrees with `I`
  have hrole : ∀ n x y, (dofOWL N S ext J).role n x y ↔ I.role n x y := by
    intro n x y
    rcases x with x | v <;> rcases y with y | w
    · simp only [dofOWL, J, dtoOWL]
      constructor
      · rintro ⟨-, n', h, h'⟩; rw [hrn h] at h'; exact h'
      · intro h
        refine ⟨fun hn => ?_, n, rfl, h⟩
        obtain ⟨_, _, -, h'⟩ := hM.dsort n hn _ _ h; cases h'
    · simp only [dofOWL, J, dtoOWL]
      constructor
      · rintro ⟨-, n', h, h'⟩; rw [hdpn h] at h'; exact h'
      · intro h
        refine ⟨by_contra fun hn => ?_, n, rfl, h⟩
        obtain ⟨_, _, -, h'⟩ := hM.osort n hn _ _ h; cases h'
    · simp only [dofOWL, false_iff]
      intro h
      by_cases hn : n ∈ S.dr
      · obtain ⟨_, _, h', -⟩ := hM.dsort n hn _ _ h; cases h'
      · obtain ⟨_, _, h', -⟩ := hM.osort n hn _ _ h; cases h'
    · simp only [dofOWL, false_iff]
      intro h
      by_cases hn : n ∈ S.dr
      · obtain ⟨_, _, h', -⟩ := hM.dsort n hn _ _ h; cases h'
      · obtain ⟨_, _, h', -⟩ := hM.osort n hn _ _ h; cases h'
  have hindI : ∀ i, (dofOWL N S ext J).ind i = I.ind i := by
    intro i
    obtain ⟨o, ho⟩ := hM.ind i
    simp only [dofOWL, hindJ i o ho, ho]
  have hext' : ∀ a ∈ S.da, ∀ v, ext a v ↔ J.drExt (N.drg a) v := fun a ha v => hext a ha _ v
  have hcong := sat_congrD (I := I) (I' := dofOWL N S ext J) hM.osort hM.dsort
    (fun a o => by
      simp only [dofOWL, J, dtoOWL]
      exact ⟨fun ⟨a', h, h'⟩ => by rw [hcn h] at h'; exact h', fun h => ⟨a, rfl, h⟩⟩)
    (fun a ha v => (hM.datom a ha v).symm) hrole hindI
  have hobj := dofOWL_obj (N := N) (S := S) (ext := ext) (J := J) hext'
  have hsat : ∀ c : XC, c.ObjC S → ∀ x, (J.ext (c.toOWLD N S) x ↔ I.sat c (.inl x)) :=
    fun c hc x => (hobj c hc x).symm.trans (hcong c hc x)
  have hrelI := rel_congr hrole
  intro ax hax
  simp only [XTBox.toOWLD, List.mem_append, List.mem_map] at hax
  rcases hax with ((((⟨g, hg, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) |
    ⟨p, hp, rfl⟩
  · simp only [OWL.Interp.sat]
    intro x hx
    rw [hsat _ (hF.gcis g hg).1] at hx
    rw [hsat _ (hF.gcis g hg).2]
    exact hM.gcis g hg x hx
  · rcases hF.rias a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [RIA.toOWLD, if_neg h1.2, OWL.Interp.sat]
      rintro x y ⟨z, hxz, hzy⟩
      simp [OWL.Interp.chain] at hzy; subst hzy
      have e1 := (dofOWL_relO (N := N) (ext := ext) (J := J) h1 x (.inl z)).2 ⟨z, rfl, hxz⟩
      rw [hrelI] at e1
      have e2 := hM.rias a ha _ _ e1
      rw [← hrelI, dofOWL_relO h2] at e2
      obtain ⟨z', h', hz⟩ := e2
      cases h'; exact hz
    · rcases a with ⟨⟨n₁, b₁⟩, ⟨n₂, b₂⟩⟩
      obtain ⟨hb₁, hn₁⟩ := h1
      obtain ⟨hb₂, hn₂⟩ := h2
      simp only at hb₁ hb₂ hn₁ hn₂; subst hb₁; subst hb₂
      simp only [RIA.toOWLD, if_pos hn₁, OWL.Interp.sat, OWL.Interp.dp, J, dtoOWL]
      rintro x v ⟨n', h, hv⟩
      rw [hdpn h] at hv
      have := hM.rias _ ha (.inl x) (.inr v) ((rel_pos _ _ _ _).2 hv)
      exact ⟨n₂, rfl, (rel_pos _ _ _ _).1 this⟩
  · simp only [OWL.Interp.sat, OWL.Interp.prop, J, dtoOWL]
    rintro x y z ⟨n₁, h₁, hxy⟩ ⟨n₂, h₂, hyz⟩
    rw [hrn h₁] at hxy; rw [hrn h₂] at hyz
    exact ⟨n, rfl, hM.trans n hn _ _ _ hxy hyz⟩
  · simp only [OWL.Interp.sat]
    obtain ⟨o, ho⟩ := hM.ind p.1
    rw [hindJ _ o ho, hsat _ (hF.types p hp).2, ← ho]
    exact hM.abox.1 p hp
  · simp only [OWL.Interp.sat]
    obtain ⟨o, ho⟩ := hM.ind p.2.1
    obtain ⟨o', ho'⟩ := hM.ind p.2.2
    rw [hindJ _ o ho, hindJ _ o' ho']
    have h := hM.abox.2.1 p hp
    rw [ho, ho', ← hrelI, dofOWL_relO (hF.roles p hp).1] at h
    obtain ⟨z, hz, h'⟩ := h
    cases hz; exact h'
  · simp only [OWL.Interp.sat, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    obtain ⟨o, ho⟩ := hM.ind p.1
    obtain ⟨o', ho'⟩ := hM.ind p.2
    rw [hindJ _ o ho, hindJ _ o' ho']
    intro h; subst h
    exact hM.abox.2.2 p hp (ho.trans ho'.symm)

end ToOWL

/-! ## The two semantics agree -/

section Agree

variable {N : DNames} {S : DSig} {Dm : OWL.DatatypeMap} {ext : Nat → Dm.Val → Prop}
  {O : XTBox} {A : XABox} {axD : List XGCI}

theorem hasD_iff_owl (hF : DFrag S axD O A) (hN : N.Inj)
    (hext : ∀ a ∈ S.da, ∀ (dt : IRI → Dm.Val → Prop) v, ext a v ↔ (N.drg a).ext Dm dt v) :
    ¬ HasDModel S ext O A ↔ DInconsistent Dm (O.toOWLD N S A) := by
  constructor
  · intro h Domain _ J hJ
    exact h ⟨_, _, dofOWL_model hF (fun a ha v => hext a ha _ v) hJ⟩
  · rintro h ⟨Ob, I, hM⟩
    obtain ⟨o, -⟩ := hM.ind 0
    exact @h Ob ⟨o⟩ _ (dtoOWL_model hF hN hext hM o)

theorem dentails_iff_owl (hF : DFrag S axD O A) (hN : N.Inj)
    (hext : ∀ a ∈ S.da, ∀ (dt : IRI → Dm.Val → Prop) v, ext a v ↔ (N.drg a).ext Dm dt v) (a b : Nat) :
    DEntails S ext O A a b ↔ DEntailsSub Dm (O.toOWLD N S A) (N.cn a) (N.cn b) := by
  constructor
  · intro h Domain _ J hJ x hx
    exact h _ _ (dofOWL_model hF (fun a ha v => hext a ha _ v) hJ) x hx
  · intro h Ob I hM o ho
    have := @h Ob ⟨o⟩ _ (dtoOWL_model hF hN hext hM o) o ⟨a, rfl, ho⟩
    obtain ⟨b', hb, hb'⟩ := this
    rw [hN.1 hb] at hb'; exact hb'

/-- **Exact OWL consistency over the datatype map `Dm` for the datatype
fragment with value counts.** -/
theorem ddataC_owl_exact {cax : List (XC × Nat)} {inds : List Nat} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hD : DMapOK S ext axD cax (qMax O A)) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) (hN : N.Inj)
    (hext : ∀ a ∈ S.da, ∀ (dt : IRI → Dm.Val → Prop) v, ext a v ↔ (N.drg a).ext Dm dt v) :
    Acc (fun T' T => RNextC (xtop (dElimC S axD cax O))
        (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) T T') (NS.init (dElimA S A) inds) ∧
    (RCloses (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ↔ DInconsistent Dm (O.toOWLD N S A)) := by
  obtain ⟨h1, -, h3⟩ := ddataC_exact hF hcD hsimp hSO hSA hai hD hi₀
  exact ⟨h1, h3.trans (hasD_iff_owl hF hN hext)⟩

/-- **Exact OWL subsumption over the datatype map `Dm` for the datatype
fragment with value counts.** -/
theorem ddataC_owl_subsumption {cax : List (XC × Nat)} {inds : List Nat} {j a b : Nat}
    (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hjn : j ∈ inds) (hj : j ∉ S.ainds) (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j)
    (hAj : A.FreshInd j) (ha : a ∈ S.oa) (hb : b ≠ S.dat)
    (hD : DMapOK S ext axD cax (qMax O A)) (hN : N.Inj)
    (hext : ∀ a ∈ S.da, ∀ (dt : IRI → Dm.Val → Prop) v, ext a v ↔ (N.drg a).ext Dm dt v) :
    Acc (fun T' T => RNextC (xtop (dElimC S axD cax O))
      (nclFrag (dElimC S axD cax O) (aAdd (dElimA S A) j (subT a b)) inds []) T T')
      (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ∧
    (RCloses (xtop (dElimC S axD cax O))
        (nclFrag (dElimC S axD cax O) (aAdd (dElimA S A) j (subT a b)) inds [])
        (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ↔
      DEntailsSub Dm (O.toOWLD N S A) (N.cn a) (N.cn b)) := by
  obtain ⟨h1, h2⟩ := ddataC_subsumption hF hcD hsimp hSO hSA hai hjn hj hfresh hAj ha hb hD
  exact ⟨h1, h2.trans (dentails_iff_owl hF hN hext a b)⟩

end Agree

/-! ## Literals -/

theorem owl_dataHasValue {Dm : OWL.DatatypeMap} {Domain : Type} (J : OWL.Interp Dm Domain)
    (p : OWL.DataProp) (l : OWL.Literal) (x : Domain) :
    J.ext (.dataHasValue p l) x ↔ J.ext (.dataSome p (.oneOf [l])) x := by
  simp only [OWL.Interp.ext, OWL.Interp.drExt]
  rw [OWL.DataRange.ext]
  simp [and_comm]

theorem owl_dataAssertion {Dm : OWL.DatatypeMap} {Domain : Type} (J : OWL.Interp Dm Domain)
    (Ns : List IRI) (p : OWL.DataProp) (a : OWL.Individual) (l : OWL.Literal) :
    J.sat Ns (.dataPropertyAssertion p a l) ↔ J.sat Ns (.classAssertion (.dataSome p (.oneOf [l])) a) := by
  simp only [OWL.Interp.sat]
  rw [← owl_dataHasValue]
  simp only [OWL.Interp.ext]

/-- A literal range has the extension `{l}` under every interpretation of
the datatypes outside the map. -/
theorem lit_ext {Dm : OWL.DatatypeMap} (l : OWL.Literal) (dt : IRI → Dm.Val → Prop) (v : Dm.Val) :
    (OWL.DataRange.oneOf [l]).ext Dm dt v ↔ Dm.literal l = some v := by
  rw [OWL.DataRange.ext]; simp

/-- The count axiom `(L, 1)` of a literal is valid. -/
theorem lit_count {Dm : OWL.DatatypeMap} (l : OWL.Literal) :
    ∀ vs : List Dm.Val, vs.Nodup → (∀ v ∈ vs, Dm.literal l = some v) → vs.length ≤ 1 := by
  intro vs hnd hall
  match vs, hnd, hall with
  | [], _, _ => simp
  | [_], _, _ => simp
  | v :: w :: _, hnd, hall =>
      exfalso
      have h1 := hall v (by simp)
      have h2 := hall w (by simp)
      rw [h1] at h2
      exact (List.nodup_cons.1 hnd).1 (by rw [Option.some.inj h2]; simp)

end

end ContextCalculus.KoncludeHT
