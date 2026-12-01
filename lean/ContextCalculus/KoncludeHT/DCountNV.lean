import ContextCalculus.KoncludeHT.DCountOWL

/-!
# Non-vacuity of the datatype theorems with value counts

`xsd:boolean` as the bridge represents it: data atoms `B` (10, the range
`xsd:boolean` of a datatype map with value space `Bool`), `T` (11, the
literal `"true"`) and `F` (12, the literal `"false"`); the datatype theory
`⊤ ⊑ B`, `T ⊑ B`, `F ⊑ B`, `T ⊓ F ⊑ ⊥`, `B ⊑ T ⊔ F` (the enumerated cover);
the count axioms `(T, 1)`, `(F, 1)` (literals have one value).  Data role
`p` (5).

* `dcount_nonvacuous`: TBox `A₀ ⊑ ≥3 p.B`, ABox `A₀(a)`: every hypothesis of
  `ddataC_owl_exact` holds, the ontology is inconsistent over the map (a
  boolean data property has at most two values) and the search closes.
  `DType`'s `ddata_exact` cannot say this: its realizability hypothesis
  (`qBound = 3` values per type) fails for `xsd:boolean`.
* `dcount_sub_nonvacuous`: TBox `A₀ ⊑ ≥2 p.B`, `A₁ ≡ ∃p.{"true"}`: every
  hypothesis of `ddataC_owl_subsumption` holds, `A₀ ⊑ A₁` is entailed over
  the map (two distinct booleans include `true`) and the search for
  `(A₀ ⊓ ¬A₁)(j)` closes.
-/

namespace ContextCalculus.KoncludeHT

namespace DCountNV

open ContextCalculus.OWL (IRI)

def xsdBoolean : IRI := "http://www.w3.org/2001/XMLSchema#boolean"
def litT : OWL.Literal := ⟨"true", xsdBoolean, none⟩
def litF : OWL.Literal := ⟨"false", xsdBoolean, none⟩

/-- The datatype map: values `Bool`, `xsd:boolean` all of them, the two
literals. -/
def dmB : OWL.DatatypeMap where
  Val := Bool
  datatype t := if t = xsdBoolean then some (fun _ => True) else none
  literal l := if l = litT then some true else if l = litF then some false else none
  facet _ _ _ := none

def extB (a : Nat) (v : Bool) : Prop := a = 10 ∨ (a = 11 ∧ v = true) ∨ (a = 12 ∧ v = false)

def sB : DSig := ⟨[5], [10, 11, 12], 20, [], [0, 1], [0]⟩

def axB : List XGCI :=
  [⟨.top, .atom 10⟩, ⟨.atom 11, .atom 10⟩, ⟨.atom 12, .atom 10⟩,
    ⟨.and (.atom 11) (.atom 12), .bottom⟩, ⟨.atom 10, .or (.atom 11) (.atom 12)⟩]

def caxB : List (XC × Nat) := [(.atom 11, 1), (.atom 12, 1)]

def nB : DNames := ⟨RChainNV.nmS, RChainNV.nmS, RChainNV.nmS, RChainNV.nmS,
  fun a => if a = 11 then .oneOf [litT] else if a = 12 then .oneOf [litF] else .datatype xsdBoolean⟩

theorem nB_inj : nB.Inj :=
  ⟨RChainNV.nmS_inj, RChainNV.nmS_inj, RChainNV.nmS_inj, RChainNV.nmS_inj⟩

theorem litT_ne : litT ≠ litF := by simp [litT, litF]

theorem extB_ok : ∀ a ∈ sB.da, ∀ (dt : IRI → dmB.Val → Prop) v,
    extB a v ↔ (nB.drg a).ext dmB dt v := by
  intro a ha dt v
  simp only [sB, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · show extB 10 v ↔ (OWL.DataRange.datatype xsdBoolean).ext dmB dt v
    rw [OWL.DataRange.ext]
    simp [extB, OWL.DatatypeMap.dtExt, dmB, xsdBoolean, OWL.rdfsLiteral]
  · show extB 11 v ↔ (OWL.DataRange.oneOf [litT]).ext dmB dt v
    rw [OWL.DataRange.ext]
    simp [extB, dmB, eq_comm]
  · show extB 12 v ↔ (OWL.DataRange.oneOf [litF]).ext dmB dt v
    rw [OWL.DataRange.ext]
    cases v <;> simp [extB, dmB, litT_ne.symm, litT, litF]

theorem nodup_const {l : List Bool} {c : Bool} (hnd : l.Nodup) (h : ∀ v ∈ l, v = c) : l.length ≤ 1 := by
  match l, hnd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | v :: w :: _, hnd, h =>
      exfalso
      have h1 := h v (by simp)
      have h2 := h w (by simp)
      exact (List.nodup_cons.1 hnd).1 (by rw [h1, ← h2]; simp)

theorem bool_len {l : List Bool} (hnd : l.Nodup) : l.length ≤ 2 := by
  have := hnd.length_le_card
  simpa using this

theorem dmapB (S : DSig) (hS : S.da = [10, 11, 12]) (M : Nat) : DMapOK S extB axB caxB M where
  valid := by
    intro g hg v
    simp only [axB, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> cases v <;> simp [DSatT, extB]
  count := by
    intro p hp l hnd hall
    simp only [caxB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact nodup_const hnd fun v hv => by simpa [DSatT, extB] using hall v hv
    · exact nodup_const hnd fun v hv => by simpa [DSatT, extB] using hall v hv
  real := by
    intro P hP
    have hB : P 10 := by simpa [DSatT] using hP ⟨.top, .atom 10⟩ (by simp [axB]) trivial
    have hTF : P 11 ∨ P 12 := by simpa [DSatT] using hP ⟨.atom 10, .or (.atom 11) (.atom 12)⟩ (by simp [axB]) hB
    have hn : ¬ (P 11 ∧ P 12) := by
      intro h; simpa [DSatT] using hP ⟨.and (.atom 11) (.atom 12), .bottom⟩ (by simp [axB]) h
    rcases hTF with hT | hF
    · refine ⟨[true], by simp, ?_, Or.inr ⟨(.atom 11, 1), by simp [caxB], hT, by simp⟩⟩
      intro v hv a ha
      simp only [List.mem_singleton] at hv; subst hv
      simp only [hS, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [extB, hB, hT]
      exact fun h => hn ⟨hT, h⟩
    · refine ⟨[false], by simp, ?_, Or.inr ⟨(.atom 12, 1), by simp [caxB], hF, by simp⟩⟩
      intro v hv a ha
      simp only [List.mem_singleton] at hv; subst hv
      simp only [hS, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [extB, hB, hF]
      exact fun h => hn ⟨h, hF⟩

theorem cD (S : DSig) (hS : S.da = [10, 11, 12]) : ∀ p ∈ caxB, p.1.DataC S.da := by
  intro p hp; simp only [caxB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [XC.DataC, hS]

/-! ### Inconsistency: `A₀ ⊑ ≥3 p.B`, `A₀(a)` -/

def oB : XTBox := ⟨[⟨.atom 0, .atLeast 3 ⟨5, false⟩ (.atom 10)⟩], [], [], []⟩
def aB : XABox := ⟨[(0, .atom 0)], [], []⟩

theorem fragB : DFrag sB axB oB aB where
  datda := by decide
  orl := by simp [sB]
  oa := by simp [sB]
  gcis := by
    intro g hg; simp [oB] at hg; subst hg
    simp [XC.ObjC, sB, DRole, XC.DataC]
  axD := by
    intro g hg
    simp only [axB, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [XC.DataC, sB]
  rias := by simp [oB]
  trans := by simp [oB]
  types := by intro p hp; simp [aB] at hp; subst hp; simp [XC.ObjC, sB]
  roles := by simp [aB]
  diff := by simp [aB]

theorem noModelB : ¬ HasDModel sB extB oB aB := by
  rintro ⟨Ob, I, hM⟩
  obtain ⟨o, ho⟩ := hM.ind 0
  have h0 : I.sat (.atom 0) (.inl o) := by
    have := hM.abox.1 (0, .atom 0) (by simp [aB]); rw [← ho]; exact this
  have h3 := hM.gcis ⟨.atom 0, .atLeast 3 ⟨5, false⟩ (.atom 10)⟩ (by simp [oB]) o h0
  obtain ⟨l, hnd, hlen, hall⟩ := h3
  obtain ⟨vs, rfl⟩ := exists_inr (Ob := Ob) (V := Bool) (l := l) fun y hy => by
    obtain ⟨o', v, -, rfl⟩ := hM.dsort 5 (by simp [sB]) _ _ ((rel_pos _ _ _ _).1 (hall y hy).1)
    exact ⟨v, rfl⟩
  have := bool_len ((List.nodup_map_iff Sum.inr_injective).1 hnd)
  simp at hlen; omega

end DCountNV

open DCountNV in
/-- **Non-vacuity of `ddataC_owl_exact`** with a finite datatype: a boolean
data property with three values. -/
theorem dcount_nonvacuous :
    Acc (fun T' T => RNextC (xtop (dElimC sB axB caxB oB))
        (nclFrag (dElimC sB axB caxB oB) (dElimA sB aB) [0] []) T T') (NS.init (dElimA sB aB) [0]) ∧
    DInconsistent dmB (oB.toOWLD nB sB aB) ∧
    RCloses (xtop (dElimC sB axB caxB oB)) (nclFrag (dElimC sB axB caxB oB) (dElimA sB aB) [0] [])
        (NS.init (dElimA sB aB) [0]) := by
  have hinc := (hasD_iff_owl (N := nB) fragB nB_inj extB_ok).1 noModelB
  obtain ⟨h1, h2⟩ := ddataC_owl_exact (N := nB) (Dm := dmB) (inds := [0]) fragB (cD sB rfl)
    (fun n _ R hR => by simp [xtop, oB] at hR)
    (by intro g hg; simp [oB] at hg; subst hg
        exact ⟨trivial, fun R hR => by simp [xtop, oB] at hR, trivial⟩)
    (by intro p hp; simp [aB] at hp; subst hp; trivial)
    (by simp [sB]) (dmapB sB rfl _) (i₀ := 0) (by simp [sB]) nB_inj extB_ok
  exact ⟨h1, hinc, h2.2 hinc⟩

namespace DCountNV

/-! ### Subsumption: `A₀ ⊑ ≥2 p.B`, `A₁ ≡ ∃p.{"true"}` entail `A₀ ⊑ A₁` -/

def sS : DSig := ⟨[5], [10, 11, 12], 20, [], [0, 1], []⟩

def oS : XTBox := ⟨[⟨.atom 0, .atLeast 2 ⟨5, false⟩ (.atom 10)⟩,
  ⟨.some ⟨5, false⟩ (.atom 11), .atom 1⟩, ⟨.atom 1, .some ⟨5, false⟩ (.atom 11)⟩], [], [], []⟩
def aS : XABox := ⟨[], [], []⟩

theorem fragS : DFrag sS axB oS aS where
  datda := by decide
  orl := by simp [sS]
  oa := by simp [sS]
  gcis := by
    intro g hg
    simp only [oS, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [XC.ObjC, sS, DRole, XC.DataC]
  axD := by
    intro g hg
    simp only [axB, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [XC.DataC, sS]
  rias := by simp [oS]
  trans := by simp [oS]
  types := by simp [aS]
  roles := by simp [aS]
  diff := by simp [aS]

theorem entS : DEntails sS extB oS aS 0 1 := by
  intro Ob I hM o h0
  obtain ⟨l, hnd, hlen, hall⟩ := hM.gcis ⟨.atom 0, .atLeast 2 ⟨5, false⟩ (.atom 10)⟩ (by simp [oS]) o h0
  obtain ⟨vs, rfl⟩ := exists_inr (Ob := Ob) (V := Bool) (l := l) fun y hy => by
    obtain ⟨o', v, -, rfl⟩ := hM.dsort 5 (by simp [sS]) _ _ ((rel_pos _ _ _ _).1 (hall y hy).1)
    exact ⟨v, rfl⟩
  have hnd' := (List.nodup_map_iff Sum.inr_injective).1 hnd
  have htrue : true ∈ vs := by
    by_contra h
    have : vs.length ≤ 1 := nodup_const hnd' fun v hv => by
      cases v
      · rfl
      · exact absurd hv h
    simp at hlen; omega
  have hr := (hall (.inr true) (List.mem_map.2 ⟨true, htrue, rfl⟩)).1
  have hT : I.sat (.atom 11) (.inr true) := (hM.datom 11 (by simp [sS]) true).2 (by simp [extB])
  exact hM.gcis ⟨.some ⟨5, false⟩ (.atom 11), .atom 1⟩ (by simp [oS]) o ⟨_, hr, hT⟩

end DCountNV

open DCountNV in
/-- **Non-vacuity of `ddataC_owl_subsumption`**: a subsumption that holds
only because `xsd:boolean` has two values. -/
theorem dcount_sub_nonvacuous :
    DEntailsSub dmB (oS.toOWLD nB sS aS) (nB.cn 0) (nB.cn 1) ∧
    RCloses (xtop (dElimC sS axB caxB oS))
        (nclFrag (dElimC sS axB caxB oS) (aAdd (dElimA sS aS) 2 (subT 0 1)) [2] [])
        (NS.init (aAdd (dElimA sS aS) 2 (subT 0 1)) [2]) := by
  have hent := (dentails_iff_owl (N := nB) fragS nB_inj extB_ok 0 1).1 entS
  have hSO : ∀ g ∈ oS.gcis, g.lhs.SOK (xtop oS) [2] ∧ g.rhs.SOK (xtop oS) [2] := by
    intro g hg
    simp only [oS, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨by simp [XC.SOK], by simp [XC.SOK, Simple, xtop, oS]⟩
  obtain ⟨-, h2⟩ := ddataC_owl_subsumption (N := nB) (Dm := dmB) (inds := [2]) (j := 2) (a := 0) (b := 1)
    fragS (cD sS rfl) (fun n _ R hR => by simp [xtop, oS] at hR) hSO
    (by simp [aS]) (by simp [sS]) (by simp) (by simp [sS])
    (by
      intro g hg
      simp only [oS, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [XC.NoNom])
    ⟨by simp [aS], by simp [aS], by simp [aS]⟩ (by simp [sS]) (by simp [sS]) (dmapB sS rfl _) nB_inj extB_ok
  exact ⟨hent, h2.2 hent⟩

end ContextCalculus.KoncludeHT
