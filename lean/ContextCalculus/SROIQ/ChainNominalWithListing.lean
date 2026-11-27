import ContextCalculus.SROIQ.ChainEncodingWithListing
import ContextCalculus.SRIQN.DataParts

/-!
# Nominal and datatype chain elimination with an arbitrary finite listing

This new namespace parameterizes the existing nominal/data transport over
`WithListing`. The up direction preserves old concepts and all data edges;
the down direction requires initial-state membership, list closure, and
simple counting roles. Legacy bounded-exploration definitions are untouched.
The wrappers can therefore use either the legacy listing or the proved
uncapped synthesized-rank listing with the same source-model semantics.
-/

namespace ContextCalculus.SROIQ.Proc.WithListing

open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQN (ConsistentN EntailsSubN basePart noms ofSRIQ models_iff NomAt
  DOntology DClause dbase dnoms ConsistentDN)
open ContextCalculus.SRIQD (DInterp DataTheory)

variable {n m p q : Nat} {D : Type}
variable {listing : RT m → List (Stack (Fin m))}

/-! ## Nominals -/

/-- The conditions on the base part. -/
def CondCN (O : SRIQN.Ontology (Fin n) (Fin m)) : Prop := CondC (listing := listing) (basePart O)

abbrev kCN (O : SRIQN.Ontology (Fin n) (Fin m)) : Nat := kC (listing := listing) (basePart O)

/-- **Chain elimination with nominals.** -/
def encChainN (O : SRIQN.Ontology (Fin n) (Fin m)) : SRIQN.Ontology (Fin (n + kCN (listing := listing) O)) (Fin m) :=
  ofSRIQ (encChain (listing := listing) (basePart O)) ++ (noms O).map fun a => .nom (Fin.castAdd (kCN (listing := listing) O) a)

theorem basePart_encChainN (O : SRIQN.Ontology (Fin n) (Fin m)) :
    basePart (encChainN (listing := listing) O) = encChain (listing := listing) (basePart O) :=
  SRIQN.basePart_ofSRIQ_noms _ _ _

theorem noms_encChainN (O : SRIQN.Ontology (Fin n) (Fin m)) :
    noms (encChainN (listing := listing) O) = (noms O).map (Fin.castAdd _) := by
  simp only [encChainN, noms, ofSRIQ, List.filterMap_append, List.filterMap_map]
  simp [List.map_filterMap]

theorem isALCHOIQ_encChainN (O : SRIQN.Ontology (Fin n) (Fin m)) :
    SRIQN.IsALCHOIQ (encChainN (listing := listing) O) := by
  unfold SRIQN.IsALCHOIQ
  rw [basePart_encChainN (listing := listing)]
  exact encChain_isALCHIQ (listing := listing) _

theorem models_encChainN_up {O : SRIQN.Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}
    (hI : SRIQN.models I O) : SRIQN.models (upC (listing := listing) (basePart O) I) (encChainN (listing := listing) O) := by
  obtain ⟨hb, hn⟩ := models_iff.1 hI
  refine models_iff.2 ⟨by rw [basePart_encChainN (listing := listing)]; exact models_upC (listing := listing) hb, fun a' ha' => ?_⟩
  rw [noms_encChainN (listing := listing)] at ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  obtain ⟨x, hx⟩ := hn a ha
  exact ⟨x, fun y => (upC_old (listing := listing) I a y).trans (hx y)⟩

theorem models_encChainN_down (hinit : ∀ S, [(S, false)] ∈ listing S) {O : SRIQN.Ontology (Fin n) (Fin m)} (h : CondCN (listing := listing) O)
    {J : Interp D (Fin (n + kCN (listing := listing) O)) (Fin m)} (hJ : SRIQN.models J (encChainN (listing := listing) O)) :
    SRIQN.models (downC (listing := listing) (basePart O) J) O := by
  obtain ⟨hb, hn⟩ := models_iff.1 hJ
  rw [basePart_encChainN (listing := listing)] at hb
  refine models_iff.2 ⟨models_downC (listing := listing) hinit h hb, fun a ha => ?_⟩
  exact hn (Fin.castAdd _ a) (by rw [noms_encChainN (listing := listing)]; exact List.mem_map_of_mem ha)

/-- **Chain elimination keeps consistency** (nominals). -/
theorem consistentN_encChainN (hinit : ∀ S, [(S, false)] ∈ listing S) {O : SRIQN.Ontology (Fin n) (Fin m)} (h : CondCN (listing := listing) O) :
    ConsistentN O ↔ ConsistentN (encChainN (listing := listing) O) := by
  constructor
  · rintro ⟨D, hD, I, hI⟩
    exact ⟨D, hD, _, models_encChainN_up (listing := listing) hI⟩
  · rintro ⟨D, hD, J, hJ⟩
    exact ⟨D, hD, _, models_encChainN_down (listing := listing) hinit h hJ⟩

/-- **Chain elimination keeps subsumption** between old names (nominals). -/
theorem entailsSubN_encChainN (hinit : ∀ S, [(S, false)] ∈ listing S) {O : SRIQN.Ontology (Fin n) (Fin m)} (h : CondCN (listing := listing) O) (a b : Fin n) :
    EntailsSubN O a b ↔ EntailsSubN (encChainN (listing := listing) O) (Fin.castAdd _ a) (Fin.castAdd _ b) := by
  constructor
  · intro hO D _ J hJ x hx
    exact hO D _ (models_encChainN_down (listing := listing) hinit h hJ) x hx
  · intro hE D _ I hI x hx
    have := hE D _ (models_encChainN_up (listing := listing) hI) x ((upC_old (listing := listing) I a x).2 hx)
    exact (upC_old (listing := listing) I b x).1 this

/-! ## Nominals and data -/

/-- The conditions on the object part. -/
def CondCD (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) : Prop :=
  CondC (listing := listing) (SRIQD.objPart (dbase O))

abbrev kCD (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) : Nat := kC (listing := listing) (SRIQD.objPart (dbase O))

/-- The `SRIQD` clauses of the encoding. -/
def encChainQD (O : SRIQD.Ontology (Fin n) (Fin m) (Fin p) (Fin q)) :
    SRIQD.Ontology (Fin (n + kC (listing := listing) (SRIQD.objPart O))) (Fin m) (Fin p) (Fin q) :=
  (encChain (listing := listing) (SRIQD.objPart O)).map SRIQD.Clause.obj ++
    O.filterMap (SRIQD.Proc.liftData (kC (listing := listing) (SRIQD.objPart O)))

/-- **Chain elimination with nominals and data.** -/
def encChainDN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) :
    DOntology (Fin (n + kCD (listing := listing) O)) (Fin m) (Fin p) (Fin q) :=
  let k := kCD (listing := listing) O
  (encChainQD (listing := listing) (dbase O)).map DClause.base ++ (dnoms O).map fun a => .nom (Fin.castAdd k a)

theorem dbase_encChainDN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) :
    dbase (encChainDN (listing := listing) O) = encChainQD (listing := listing) (dbase O) :=
  SRIQN.Proc.dbase_map_noms _ _ _

theorem dnoms_encChainDN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) :
    dnoms (encChainDN (listing := listing) O) = (dnoms O).map (Fin.castAdd _) := by
  simp only [encChainDN, dnoms, List.filterMap_append, List.filterMap_map]
  simp [List.map_filterMap]

theorem objPart_encChainQD (O : SRIQD.Ontology (Fin n) (Fin m) (Fin p) (Fin q)) :
    SRIQD.objPart (encChainQD (listing := listing) O) = encChain (listing := listing) (SRIQD.objPart O) :=
  SRIQD.Proc.objPart_lift _ O

/-- The encoding is SHIQ (chains of length one, no transitive role). -/
theorem isSHIQD_encChainDN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) :
    SRIQD.Proc.IsSHIQD (dbase (encChainDN (listing := listing) O)) := by
  unfold SRIQD.Proc.IsSHIQD
  rw [dbase_encChainDN (listing := listing), objPart_encChainQD (listing := listing)]
  have h := encChain_isALCHIQ (listing := listing) (SRIQD.objPart (dbase O))
  refine ⟨fun body S hcl => Or.inl (h body S hcl), fun a k R b _ T hT => ?_⟩
  exact absurd (h _ _ hT) (by simp)

variable {V : Type}

theorem models_encChainQD_up {atom : Fin q → V → Prop}
    {O : SRIQD.Ontology (Fin n) (Fin m) (Fin p) (Fin q)} {I : DInterp D V (Fin n) (Fin m) (Fin p)}
    (hI : SRIQD.models atom I O) :
    SRIQD.models atom ({ toInterp := upC (listing := listing) (SRIQD.objPart O) I.toInterp, d := I.d } :
      DInterp D V (Fin (n + kC (listing := listing) (SRIQD.objPart O))) (Fin m) (Fin p)) (encChainQD (listing := listing) O) := by
  obtain ⟨hIo, hId⟩ := SRIQD.models_iff.1 hI
  refine SRIQD.models_iff.2 ⟨?_, fun cl hcl y => ?_⟩
  · rw [objPart_encChainQD (listing := listing)]
    exact models_upC (listing := listing) hIo
  · rcases List.mem_append.1 hcl with h1 | h1
    · obtain ⟨cl0, -, rfl⟩ := List.mem_map.1 h1
      trivial
    · obtain ⟨cl0, h0, hl⟩ := List.mem_filterMap.1 h1
      refine (SRIQD.Proc.dLocal_liftData atom hl _ (fun u => I.d u y)).2 ?_
      have hc : (fun a => (upC (listing := listing) (SRIQD.objPart O) I.toInterp).c (Fin.castAdd _ a) y) =
          fun a => I.c a y := funext fun a => propext (upC_old (listing := listing) I.toInterp a y)
      show SRIQD.dLocal atom (fun a => (upC (listing := listing) (SRIQD.objPart O) I.toInterp).c (Fin.castAdd _ a) y)
        (fun u => I.d u y) cl0
      rw [hc]
      exact hId cl0 h0 y

theorem models_encChainQD_down (hinit : ∀ S, [(S, false)] ∈ listing S) {atom : Fin q → V → Prop}
    {O : SRIQD.Ontology (Fin n) (Fin m) (Fin p) (Fin q)} (h : CondC (listing := listing) (SRIQD.objPart O))
    {J : DInterp D V (Fin (n + kC (listing := listing) (SRIQD.objPart O))) (Fin m) (Fin p)}
    (hJ : SRIQD.models atom J (encChainQD (listing := listing) O)) :
    SRIQD.models atom ({ toInterp := downC (listing := listing) (SRIQD.objPart O) J.toInterp, d := J.d } :
      DInterp D V (Fin n) (Fin m) (Fin p)) O := by
  obtain ⟨hJo, hJd⟩ := SRIQD.models_iff.1 hJ
  rw [objPart_encChainQD (listing := listing)] at hJo
  refine SRIQD.models_iff.2 ⟨models_downC (listing := listing) hinit h hJo, fun cl hcl y => ?_⟩
  cases hl : SRIQD.Proc.liftData (kC (listing := listing) (SRIQD.objPart O)) cl with
  | none =>
    cases cl <;> simp only [SRIQD.Proc.liftData, reduceCtorEq] at hl
    trivial
  | some cl' =>
    have := hJd cl' (List.mem_append_right _ (List.mem_filterMap.2 ⟨cl, hcl, hl⟩)) y
    exact (SRIQD.Proc.dLocal_liftData atom hl _ _).1 this

/-- **Chain elimination keeps consistency** (nominals and data), for every
data theory. -/
theorem consistentDN_encChainDN (hinit : ∀ S, [(S, false)] ∈ listing S) {Θ : DataTheory (Fin q)}
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)} (h : CondCD (listing := listing) O) :
    ConsistentDN Θ O ↔ ConsistentDN Θ (encChainDN (listing := listing) O) := by
  constructor
  · rintro ⟨D, V, hD, atom, hΘ, I, hI, hn⟩
    refine ⟨D, V, hD, atom, hΘ, _, by rw [dbase_encChainDN (listing := listing)]; exact models_encChainQD_up (listing := listing) hI,
      fun a' ha' => ?_⟩
    rw [dnoms_encChainDN (listing := listing)] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨x, hx⟩ := hn a ha
    exact ⟨x, fun y => (upC_old (listing := listing) I.toInterp a y).trans (hx y)⟩
  · rintro ⟨D, V, hD, atom, hΘ, J, hJ, hn⟩
    rw [dbase_encChainDN (listing := listing)] at hJ
    refine ⟨D, V, hD, atom, hΘ, _, models_encChainQD_down (listing := listing) hinit h hJ, fun a ha => ?_⟩
    exact hn (Fin.castAdd _ a) (by rw [dnoms_encChainDN (listing := listing)]; exact List.mem_map_of_mem ha)

end ContextCalculus.SROIQ.Proc.WithListing

#print axioms ContextCalculus.SROIQ.Proc.WithListing.consistentN_encChainN
#print axioms ContextCalculus.SROIQ.Proc.WithListing.entailsSubN_encChainN
#print axioms ContextCalculus.SROIQ.Proc.WithListing.isALCHOIQ_encChainN
#print axioms ContextCalculus.SROIQ.Proc.WithListing.consistentDN_encChainDN
#print axioms ContextCalculus.SROIQ.Proc.WithListing.isSHIQD_encChainDN
