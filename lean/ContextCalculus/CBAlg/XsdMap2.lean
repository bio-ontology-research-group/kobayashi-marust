import ContextCalculus.CBAlg.DataRealXA

/-!
# KM's datatype map, second form: any literals at negative polarity, the
linear form of large vocabularies, language tags, `positiveInteger`, `long`, `unsignedLong`

`XsdMap` proved `Realize`/`DtSound` for KM's pairwise datatype clauses when
the names at negative polarity are string literals.  KM emits the value
relations of a large vocabulary in a *linear form* (`datatypes.rs`,
`linear_value_relation_clauses`): two literals with one value are made
equivalent (`l ⊑ l'`, `l' ⊑ l`), distinct values clash through binary
digit helpers (`l ⊑ d_{p,b}`, `d_{p,0} ⊓ d_{p,1} ⊑ ⊥`), and membership
goes through profile helpers (`l ⊑ P`, `P ⊑ R` or `P ⊓ R ⊑ ⊥`).  The helpers
(`Aux`) are implied only by literals.

* `XV` adds language-tagged strings (`lstr`, in no XSD type), `XT` adds
  `positiveInteger`, `long` and `unsignedLong`.
* `Excl DT N₁ N₂`: `N₁` and `N₂` clash in `DT` directly or through chains
  of inclusions (`Reach`; covers the pairwise clash, the profile and the
  digit forms, and the star of equivalent literals).
* `AuxClosed`: every helper in a label set comes with a literal that
  implies it (`DataRealX.fmodel_auxClosed` makes every model of the sorted
  source so, `DataRealX.fentailsX_real_iffA`).
* **`realize_xsd2`**: `RealizeA` when every disjoint pair of non-helper
  names is `Excl`, every `DataOneOf` and `boolean` name has a cover by
  literals, the helpers are implied only by literals of their extension,
  the names of `Neg` are literals (any value space), and two names with one
  extension are joined by a chain of inclusion clauses (KM's equivalences,
  a star through the first name of the value).
* **`dtSound_xsd2`**: `DtSound` when every clause of `DT` is a valid clash,
  inclusion or cover.
* Non-vacuity `NV`: a linear-form clause list (three string literals, two
  digit helpers, `string`, `integer`, a profile helper) with `Neg` = the
  three literals: `nv_realize2`, `nv_dtSound2`.
-/

namespace ContextCalculus.CBAlg.XsdMap2

open ContextCalculus.CBAlg Front DataRealX DataRealXA

set_option linter.unusedSectionVars false

/-- The values. -/
inductive XV
  | dec (q : ℚ)
  | dbl (q : ℚ)
  | flt (q : ℚ)
  | bool (b : Bool)
  | str (s : ℕ)
  | lstr (s t : ℕ)
  | uri (s : ℕ)
  | dtm (n : ℤ)
  deriving DecidableEq

/-- The XSD types. -/
inductive XT
  | integer | int | nonNegativeInteger | positiveInteger | long | unsignedLong | decimal | double
  | float | boolean | string | language | anyURI | dateTime
  deriving DecidableEq

variable (isLang : ℕ → Prop)

def dtT : XT → XV → Prop
  | .integer, .dec q => q.den = 1
  | .int, .dec q => q.den = 1 ∧ -2147483648 ≤ q ∧ q ≤ 2147483647
  | .nonNegativeInteger, .dec q => q.den = 1 ∧ 0 ≤ q
  | .positiveInteger, .dec q => q.den = 1 ∧ 1 ≤ q
  | .long, .dec q => q.den = 1 ∧ -9223372036854775808 ≤ q ∧ q ≤ 9223372036854775807
  | .unsignedLong, .dec q => q.den = 1 ∧ 0 ≤ q ∧ q ≤ 18446744073709551615
  | .decimal, .dec _ => True
  | .double, .dbl _ => True
  | .float, .flt _ => True
  | .boolean, .bool _ => True
  | .string, .str _ => True
  | .language, .str s => isLang s
  | .anyURI, .uri _ => True
  | .dateTime, .dtm _ => True
  | _, _ => False

inductive XN
  | ty (t : XT)
  | lit (v : XV)
  | oneOf (vs : List XV)

def dtX : XN → XV → Prop
  | .ty t, v => dtT isLang t v
  | .lit w, v => v = w
  | .oneOf vs, v => v ∈ vs

variable {isLang}

/-! ## Witnesses avoiding finitely many values -/

/-- A natural number `< F.card + 1` whose image is outside `F`. -/
theorem exists_avoid (g : ℕ → XV) (hg : Function.Injective g) (F : Finset XV) :
    ∃ n, n < F.card + 1 ∧ g n ∉ F := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.range (F.card + 1)).image g ⊆ F := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact h n (Finset.mem_range.1 hn)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_range] at this
  omega

theorem exists_avoid_lang (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) :
    ∃ n, isLang n ∧ XV.str n ∉ F := by
  classical
  obtain ⟨n, hn, hl⟩ := hL (F.preimage XV.str (fun _ _ _ _ h => XV.str.inj h))
  exact ⟨n, hl, fun h => hn (Finset.mem_preimage.2 h)⟩

/-- The witnesses of each value space, outside `F`. -/
noncomputable def mD (F : Finset XV) : ℕ :=
  Classical.choose (exists_avoid (fun n => XV.dec ((n : ℚ) + 1)) (fun a b h => by simpa using h) F)
noncomputable def mB (F : Finset XV) : ℕ :=
  Classical.choose (exists_avoid (fun n => XV.dbl (n : ℚ)) (fun a b h => by simpa using h) F)
noncomputable def mF (F : Finset XV) : ℕ :=
  Classical.choose (exists_avoid (fun n => XV.flt (n : ℚ)) (fun a b h => by simpa using h) F)
noncomputable def mU (F : Finset XV) : ℕ :=
  Classical.choose (exists_avoid (fun n => XV.uri n) (fun a b h => by simpa using h) F)
noncomputable def mT (F : Finset XV) : ℕ :=
  Classical.choose (exists_avoid (fun n => XV.dtm (n : ℤ)) (fun a b h => by simpa using h) F)
noncomputable def mS (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) : ℕ :=
  Classical.choose (exists_avoid_lang hL F)

/-- The witness of the value space of `v`. -/
noncomputable def good (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) : XV → XV
  | .dec _ => .dec ((mD F : ℚ) + 1)
  | .dbl _ => .dbl (mB F : ℚ)
  | .flt _ => .flt (mF F : ℚ)
  | .bool b => .bool b
  | .str _ => .str (mS hL F)
  | .lstr s t => .lstr s t
  | .uri _ => .uri (mU F)
  | .dtm _ => .dtm (mT F : ℤ)

/-- A value of each type. -/
def rep : XT → XV
  | .integer | .int | .nonNegativeInteger | .positiveInteger | .long | .unsignedLong | .decimal =>
      .dec 0
  | .double => .dbl 0
  | .float => .flt 0
  | .boolean => .bool true
  | .string | .language => .str 0
  | .anyURI => .uri 0
  | .dateTime => .dtm 0

/-- The witness of a type (not `boolean`) outside `F`. -/
noncomputable def wit (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) (t : XT) : XV :=
  good hL F (rep t)

theorem good_ok (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV)
    (hF : F.card < 2147483646) (a : XT) (v : XV) (ha : dtT isLang a v) :
    dtT isLang a (good hL F v) := by
  have hd := (Classical.choose_spec (exists_avoid (fun n => XV.dec ((n : ℚ) + 1))
    (fun a b h => by simpa using h) F)).1
  have hm : ((mD F : ℕ) : ℚ) + 1 ≤ 2147483647 := by
    have : mD F + 1 ≤ 2147483647 := by unfold mD; omega
    exact_mod_cast this
  have hm0 : (0 : ℚ) ≤ ((mD F : ℕ) : ℚ) + 1 := by positivity
  have hm1 : (1 : ℚ) ≤ ((mD F : ℕ) : ℚ) + 1 := by
    have : (0 : ℚ) ≤ ((mD F : ℕ) : ℚ) := by positivity
    linarith
  have hden : (((mD F : ℕ) : ℚ) + 1).den = 1 := by
    rw [show ((mD F : ℕ) : ℚ) + 1 = ((mD F + 1 : ℕ) : ℚ) by push_cast; ring]
    exact Rat.den_natCast _
  have hl : isLang (mS hL F) := (Classical.choose_spec (exists_avoid_lang hL F)).1
  cases v <;> cases a <;> simp only [dtT, good] at ha ⊢
  all_goals first
    | trivial
    | exact ha
    | exact hl
    | exact hden
    | exact ⟨hden, by linarith, by linarith⟩

theorem good_space (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) (t : XT) (v : XV)
    (ht : dtT isLang t v) (hb : t ≠ .boolean) : good hL F v = wit hL F t := by
  unfold wit
  cases t <;> cases v <;> simp only [dtT] at ht <;> first | rfl | exact absurd rfl hb

theorem mD_spec (F : Finset XV) : XV.dec ((mD F : ℚ) + 1) ∉ F :=
  (Classical.choose_spec (exists_avoid (fun n => XV.dec ((n : ℚ) + 1)) (fun a b h => by simpa using h) F)).2
theorem mB_spec (F : Finset XV) : XV.dbl (mB F : ℚ) ∉ F :=
  (Classical.choose_spec (exists_avoid (fun n => XV.dbl (n : ℚ)) (fun a b h => by simpa using h) F)).2
theorem mF_spec (F : Finset XV) : XV.flt (mF F : ℚ) ∉ F :=
  (Classical.choose_spec (exists_avoid (fun n => XV.flt (n : ℚ)) (fun a b h => by simpa using h) F)).2
theorem mU_spec (F : Finset XV) : XV.uri (mU F) ∉ F :=
  (Classical.choose_spec (exists_avoid (fun n => XV.uri n) (fun a b h => by simpa using h) F)).2
theorem mT_spec (F : Finset XV) : XV.dtm (mT F : ℤ) ∉ F :=
  (Classical.choose_spec (exists_avoid (fun n => XV.dtm (n : ℤ)) (fun a b h => by simpa using h) F)).2
theorem mS_spec (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) : XV.str (mS hL F) ∉ F :=
  (Classical.choose_spec (exists_avoid_lang hL F)).2

theorem wit_avoid (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV) (t : XT)
    (ht : t ≠ .boolean) : wit hL F t ∉ F := by
  cases t <;> simp only [wit, rep, good]
  all_goals first
    | exact mD_spec F
    | exact mB_spec F
    | exact mF_spec F
    | exact mU_spec F
    | exact mT_spec F
    | exact mS_spec hL F
    | exact absurd rfl ht

theorem wit_ok (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset XV)
    (hF : F.card < 2147483646) (t a : XT) (v : XV) (ht : dtT isLang t v)
    (ha : dtT isLang a v) (hb : t ≠ .boolean) : dtT isLang a (wit hL F t) := by
  rw [← good_space hL F t v ht hb]
  exact good_ok hL F hF a v ha

/-! ## `Realize` with helpers, and `DtSound` -/

variable {CN RN : Type} (φ : CN → XN)

/-- `H` is reached from `N` by inclusion clauses `M ⊑ M'` of `DT`. -/
def Reach (DT : List (Axiom CN RN)) : CN → CN → Prop :=
  Relation.ReflTransGen (fun a b => Axiom.sub (.atom a) (.atom b) ∈ DT)

/-- `N₁` and `N₂` clash in `DT`, directly or through chains of inclusions
(KM's profile and digit helpers, the star of equivalent literals). -/
def Excl (DT : List (Axiom CN RN)) (N₁ N₂ : CN) : Prop :=
  ∃ H₁ H₂, Reach DT N₁ H₁ ∧ Reach DT N₂ H₂ ∧
    (Axiom.sub (.and (.atom H₁) (.atom H₂)) .bot ∈ DT ∨ Axiom.sub (.and (.atom H₂) (.atom H₁)) .bot ∈ DT)

theorem pt_incl_iff (L : CN → Prop) (M N : CN) :
    PtHolds (RN := RN) L (.sub (.atom M) (.atom N)) ↔ (L M → L N) := by
  simp [PtHolds, gext]

theorem pt_clash_iff (L : CN → Prop) (N₁ N₂ : CN) :
    PtHolds (RN := RN) L (.sub (.and (.atom N₁) (.atom N₂)) .bot) ↔ ¬ (L N₁ ∧ L N₂) := by
  simp [PtHolds, gext]

theorem reach_sound {DT : List (Axiom CN RN)} {L : CN → Prop} (hL : ∀ ax ∈ DT, PtHolds L ax)
    {N H : CN} (h : Reach DT N H) (hN : L N) : L H := by
  induction h with
  | refl => exact hN
  | tail _ hab ih => exact (pt_incl_iff L _ _).1 (hL _ hab) ih

theorem excl_sound {DT : List (Axiom CN RN)} {L : CN → Prop} (hL : ∀ ax ∈ DT, PtHolds L ax)
    {N₁ N₂ : CN} (h : Excl DT N₁ N₂) (h₁ : L N₁) (h₂ : L N₂) : False := by
  obtain ⟨H₁, H₂, e₁, e₂, hc⟩ := h
  have l₁ := reach_sound hL e₁ h₁
  have l₂ := reach_sound hL e₂ h₂
  rcases hc with c | c
  · exact (pt_clash_iff L H₁ H₂).1 (hL _ c) ⟨l₁, l₂⟩
  · exact (pt_clash_iff L H₂ H₁).1 (hL _ c) ⟨l₂, l₁⟩

/-- A cover clause `N ⊑ M₁ ⊔ … ⊔ Mₖ` (as KM writes it, right-nested). -/
def orAtoms : List CN → GConcept CN RN
  | [] => .bot
  | M :: Ms => .or (.atom M) (orAtoms Ms)

theorem gext_orAtoms (L : CN → Prop) (Ms : List CN) :
    gext (⟨fun A _ => L A, fun _ _ _ => False⟩ : DInterp CN RN Unit) (orAtoms Ms) () ↔
      ∃ M ∈ Ms, L M := by
  induction Ms with
  | nil => simp [orAtoms, gext]
  | cons M Ms ih => simp [orAtoms, gext, ih]

/-- The value of a literal name. -/
def litOf : XN → Option XV
  | .lit w => some w
  | _ => none

theorem litOf_eq (a : XN) (w : XV) : litOf a = some w ↔ a = .lit w := by
  cases a <;> simp [litOf]

/-- A cover clause of `N` by `Ms` (KM writes a one-name cover as an
inclusion). -/
def CoverIn (DT : List (Axiom CN RN)) (N : CN) (Ms : List CN) : Prop :=
  Axiom.sub (.atom N) (orAtoms Ms) ∈ DT ∨ ∃ M, Ms = [M] ∧ Axiom.sub (.atom N) (.atom M) ∈ DT

/-- A covered name: some literal of its cover is a label. -/
theorem cover_lit {DT : List (Axiom CN RN)} {L : CN → Prop} (hL : ∀ ax ∈ DT, PtHolds L ax)
    {N : CN} {Ms : List CN} (hax : CoverIn DT N Ms) (hN : L N) :
    ∃ M ∈ Ms, L M := by
  rcases hax with hax | ⟨M, rfl, hax⟩
  · have h := hL _ hax
    simp only [PtHolds, gext] at h
    exact (gext_orAtoms L Ms).1 (h hN)
  · exact ⟨M, List.mem_singleton_self _, (pt_incl_iff L N M).1 (hL _ hax) hN⟩

/-- **The datatype map meets `RealizeA`** for KM's pairwise and linear
datatype clauses. -/
theorem realize_xsd2 (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) {Ns : List CN}
    {Neg Aux : CN → Prop} {DT : List (Axiom CN RN)}
    (hexcl : ∀ N₁ ∈ Ns, ∀ N₂ ∈ Ns, ¬ Aux N₁ → ¬ Aux N₂ →
      (∀ v, ¬ (dtX isLang (φ N₁) v ∧ dtX isLang (φ N₂) v)) → Excl DT N₁ N₂)
    (hcov : ∀ N ∈ Ns, ¬ Aux N → ∀ vs, φ N = .oneOf vs → ∃ Ms : List CN,
      CoverIn DT N Ms ∧ ∀ M ∈ Ms, M ∈ Ns ∧ ¬ Aux M ∧ ∃ w, φ M = .lit w)
    (hcovB : ∀ N ∈ Ns, ¬ Aux N → φ N = .ty .boolean → ∃ Ms : List CN,
      CoverIn DT N Ms ∧ ∀ M ∈ Ms, M ∈ Ns ∧ ¬ Aux M ∧ ∃ w, φ M = .lit w)
    (haux : ∀ A, Aux A → ∀ N, Axiom.sub (.atom N) (.atom A) ∈ DT → ¬ Aux N →
      N ∈ Ns ∧ ∃ w, φ N = .lit w ∧ dtX isLang (φ A) w)
    (hneg : ∀ N, Neg N → N ∈ Ns ∧ ¬ Aux N ∧ ∃ w, φ N = .lit w)
    (hinj : ∀ N₁ ∈ Ns, ∀ N₂ ∈ Ns, ¬ Aux N₁ → ¬ Aux N₂ → φ N₁ = φ N₂ → Reach DT N₁ N₂)
    (hcard : Ns.length < 2147483646) :
    RealizeA (fun N => N ∈ Ns) Neg Aux (fun N v => dtX isLang (φ N) v) DT := by
  classical
  intro L hLc hAC
  -- overlap of two labelled non-helper names
  have hover : ∀ N₁ ∈ Ns, ∀ N₂ ∈ Ns, ¬ Aux N₁ → ¬ Aux N₂ → L N₁ → L N₂ →
      ∃ v, dtX isLang (φ N₁) v ∧ dtX isLang (φ N₂) v := by
    intro N₁ h₁ N₂ h₂ a₁ a₂ l₁ l₂
    by_contra hn
    push Not at hn
    exact excl_sound hLc (hexcl N₁ h₁ N₂ h₂ a₁ a₂ (fun v hv => hn v hv.1 hv.2)) l₁ l₂
  -- the values of the `Neg` names outside `L`
  let F : Finset XV := ((Ns.filter (fun N => Neg N ∧ ¬ L N)).filterMap (fun N => litOf (φ N))).toFinset
  have memF : ∀ w, w ∈ F ↔ ∃ N ∈ Ns, Neg N ∧ ¬ L N ∧ φ N = .lit w := by
    intro w
    simp only [F, List.mem_toFinset, List.mem_filterMap, List.mem_filter, decide_eq_true_eq, litOf_eq]
    constructor
    · rintro ⟨N, ⟨hN, hn, hl⟩, hm⟩
      exact ⟨N, hN, hn, hl, hm⟩
    · rintro ⟨N, hN, hn, hl, hφ⟩
      exact ⟨N, ⟨hN, hn, hl⟩, hφ⟩
  have hFc : F.card < 2147483646 := by
    have h1 : F.card ≤ ((Ns.filter (fun N => Neg N ∧ ¬ L N)).filterMap (fun N => litOf (φ N))).length :=
      List.toFinset_card_le _
    have h2 := List.length_filterMap_le (fun N => litOf (φ N)) (Ns.filter (fun N => Neg N ∧ ¬ L N))
    have h3 := List.length_filter_le (fun N => decide (Neg N ∧ ¬ L N)) Ns
    omega
  -- the `Neg` part, for a value outside `F`
  have negOK : ∀ v, v ∉ F → ∀ N, Neg N → dtX isLang (φ N) v → L N := by
    intro v hv N hN hd
    by_contra hnL
    obtain ⟨hNs, -, w, hw⟩ := hneg N hN
    have : v = w := by simpa [dtX, hw] using hd
    subst this
    exact hv ((memF v).2 ⟨N, hNs, hN, hnL, hw⟩)
  by_cases hlit : ∃ N₀ ∈ Ns, ¬ Aux N₀ ∧ L N₀ ∧ ∃ w, φ N₀ = .lit w
  · obtain ⟨N₀, h₀, a₀, l₀, w₀, hw₀⟩ := hlit
    have atw : ∀ N ∈ Ns, ¬ Aux N → L N → dtX isLang (φ N) w₀ := by
      intro N hN aN lN
      obtain ⟨v, hv₀, hv⟩ := hover N₀ h₀ N hN a₀ aN l₀ lN
      have : v = w₀ := by simpa [dtX, hw₀] using hv₀
      rwa [this] at hv
    refine ⟨w₀, fun N hN lN => ?_, negOK w₀ ?_⟩
    · by_cases aN : Aux N
      · obtain ⟨N', a', l', hinc⟩ := hAC N aN lN
        obtain ⟨hN', w, hw, hwA⟩ := haux N aN N' hinc a'
        have := atw N' hN' a' l'
        rw [hw] at this
        simp only [dtX] at this
        rwa [this]
      · exact atw N hN aN lN
    · intro hF
      obtain ⟨N, hN, hneg', hnL, hw⟩ := (memF w₀).1 hF
      exact hnL (reach_sound hLc (hinj N₀ h₀ N hN a₀ (hneg N hneg').2.1 (hw₀.trans hw.symm)) l₀)
  · push Not at hlit
    -- no labelled literal: no helper, no `DataOneOf`, no `boolean` in `L`
    have noAux : ∀ A, Aux A → ¬ L A := by
      intro A aA lA
      obtain ⟨N', a', l', hinc⟩ := hAC A aA lA
      obtain ⟨hN', w, hw, -⟩ := haux A aA N' hinc a'
      exact hlit N' hN' a' l' w hw
    have coverLit : ∀ N ∈ Ns, ¬ Aux N → L N → ∀ Ms : List CN,
        CoverIn DT N Ms → (∀ M ∈ Ms, M ∈ Ns ∧ ¬ Aux M ∧ ∃ w, φ M = .lit w) →
        False := by
      intro N hN aN lN Ms hax hMs
      obtain ⟨M, hM, lM⟩ := cover_lit hLc hax lN
      obtain ⟨hMN, aM, w, hw⟩ := hMs M hM
      exact hlit M hMN aM lM w hw
    have isTy : ∀ N ∈ Ns, L N → ∃ t, φ N = .ty t ∧ t ≠ .boolean := by
      intro N hN lN
      have aN : ¬ Aux N := fun a => noAux N a lN
      cases hφ : φ N with
      | ty t =>
        refine ⟨t, rfl, fun hb => ?_⟩
        obtain ⟨Ms, hax, hMs⟩ := hcovB N hN aN (hφ.trans (by rw [hb]))
        exact coverLit N hN aN lN Ms hax hMs
      | lit w => exact absurd hφ (hlit N hN aN lN w)
      | oneOf vs =>
        obtain ⟨Ms, hax, hMs⟩ := hcov N hN aN vs hφ
        exact (coverLit N hN aN lN Ms hax hMs).elim
    by_cases hne : ∃ N₀ ∈ Ns, L N₀
    · obtain ⟨N₀, h₀, l₀⟩ := hne
      obtain ⟨t₀, ht₀, hb₀⟩ := isTy N₀ h₀ l₀
      refine ⟨wit hL F t₀, fun N hN lN => ?_, negOK _ (wit_avoid hL F t₀ hb₀)⟩
      obtain ⟨t, ht, -⟩ := isTy N hN lN
      obtain ⟨v, hv₀, hv⟩ := hover N₀ h₀ N hN (fun a => noAux _ a l₀) (fun a => noAux _ a lN) l₀ lN
      rw [ht₀] at hv₀; rw [ht] at hv ⊢
      exact wit_ok hL F hFc t₀ t v hv₀ hv hb₀
    · push Not at hne
      refine ⟨wit hL F .string, fun N hN lN => absurd lN (hne N hN),
        negOK _ (wit_avoid hL F .string (by decide))⟩

/-- A clash clause of two disjoint names holds of every value. -/
theorem pt_clash {Ns : List CN} {N₁ N₂ : CN}
    (h : ∀ v, ¬ (dtX isLang (φ N₁) v ∧ dtX isLang (φ N₂) v)) (v : XV) :
    PtHolds (RN := RN) (fun N => N ∈ Ns ∧ dtX isLang (φ N) v) (.sub (.and (.atom N₁) (.atom N₂)) .bot) :=
  (pt_clash_iff _ N₁ N₂).2 fun ⟨h1, h2⟩ => h v ⟨h1.2, h2.2⟩

/-- An inclusion of contained names holds of every value. -/
theorem pt_incl {Ns : List CN} {M N : CN} (hN : N ∈ Ns)
    (h : ∀ v, dtX isLang (φ M) v → dtX isLang (φ N) v) (v : XV) :
    PtHolds (RN := RN) (fun N => N ∈ Ns ∧ dtX isLang (φ N) v) (.sub (.atom M) (.atom N)) := by
  simp only [PtHolds, gext]
  exact fun hM => ⟨hN, h v hM.2⟩

/-- A cover of a name by names whose values exhaust it holds of every value. -/
theorem pt_cover {Ns : List CN} {N : CN} {Ms : List CN} (hMs : ∀ M ∈ Ms, M ∈ Ns)
    (h : ∀ v, dtX isLang (φ N) v → ∃ M ∈ Ms, dtX isLang (φ M) v) (v : XV) :
    PtHolds (RN := RN) (fun N => N ∈ Ns ∧ dtX isLang (φ N) v) (.sub (.atom N) (orAtoms Ms)) := by
  simp only [PtHolds, gext]
  intro hN
  obtain ⟨M, hM, hv⟩ := h v hN.2
  exact (gext_orAtoms _ Ms).2 ⟨M, hM, hMs M hM, hv⟩

/-- **The datatype map meets `DtSound`** when every clause of `DT` is a valid
clash, inclusion or cover. -/
theorem dtSound_xsd2 {Ns : List CN} {DT : List (Axiom CN RN)}
    (h : ∀ ax ∈ DT,
      (∃ N₁ N₂, ax = .sub (.and (.atom N₁) (.atom N₂)) .bot ∧
        ∀ v, ¬ (dtX isLang (φ N₁) v ∧ dtX isLang (φ N₂) v)) ∨
      (∃ M N, ax = .sub (.atom M) (.atom N) ∧ N ∈ Ns ∧
        ∀ v, dtX isLang (φ M) v → dtX isLang (φ N) v) ∨
      (∃ N Ms, ax = .sub (.atom N) (orAtoms Ms) ∧ (∀ M ∈ Ms, M ∈ Ns) ∧
        ∀ v, dtX isLang (φ N) v → ∃ M ∈ Ms, dtX isLang (φ M) v)) :
    DtSound (fun N => N ∈ Ns) (fun N v => dtX isLang (φ N) v) DT := by
  intro ax hax v
  rcases h ax hax with ⟨N₁, N₂, rfl, hd⟩ | ⟨M, N, rfl, hN, hs⟩ | ⟨N, Ms, rfl, hMs, hc⟩
  · exact pt_clash φ hd v
  · exact pt_incl φ hN hs v
  · exact pt_cover φ hMs hc v

/-! ## Non-vacuity: a clause list in KM's linear form -/

namespace NV

def evenL : ℕ → Prop := fun n => n % 2 = 0

theorem evenL_inf : ∀ F : Finset ℕ, ∃ n ∉ F, evenL n := by
  intro F
  refine ⟨2 * (F.sup id + 1), fun h => ?_, by simp [evenL]⟩
  have := Finset.le_sup (f := id) h
  simp only [id] at this; omega

/-- Names `0 = string`, `1 = integer`, `2 = "a"`, `3 = "b"`, the digit
helpers `4 = d₀₀`, `5 = d₀₁` and the profile helper `6`. -/
def φ0 : Fin 7 → XN
  | 0 => .ty .string | 1 => .ty .integer | 2 => .lit (.str 0) | 3 => .lit (.str 1)
  | 4 => .oneOf [.str 0] | 5 => .oneOf [.str 1] | 6 => .oneOf [.str 0, .str 1]

def Ns0 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

def Aux0 : Fin 7 → Prop := fun N => 4 ≤ N.val

/-- KM's linear form (`linear_value_relation_clauses`) for two string
literals: digits, the profile and its membership, the clash of the types. -/
def DT0 : List (Axiom (Fin 7) Unit) :=
  [.sub (.atom 2) (.atom 4), .sub (.atom 3) (.atom 5), .sub (.and (.atom 4) (.atom 5)) .bot,
   .sub (.atom 2) (.atom 6), .sub (.atom 3) (.atom 6), .sub (.atom 6) (.atom 0),
   .sub (.and (.atom 6) (.atom 1)) .bot, .sub (.and (.atom 0) (.atom 1)) .bot]

theorem ov (a b : Fin 7) (ha : a.val < 4) (hb : b.val < 4)
    (h : ∀ v, ¬ (dtX evenL (φ0 a) v ∧ dtX evenL (φ0 b) v)) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ ((a = 2 ∨ a = 3) ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  have h0 := h (.str 0); have h1 := h (.str 1); have h2 := h (.dec 0)
  fin_cases a <;> fin_cases b <;> simp_all [φ0, dtX, dtT, evenL]

/-- **`RealizeA` holds for the linear form, with both literals at negative
polarity.** -/
theorem nv_realize2 :
    RealizeA (fun N => N ∈ Ns0) (fun N => N = 2 ∨ N = 3) Aux0 (fun N v => dtX evenL (φ0 N) v) DT0 := by
  refine realize_xsd2 φ0 evenL_inf (fun a ha b hb aa ab h => ?_) (fun N _ aN vs h => ?_)
    (fun N _ aN h => ?_) (fun A aA N hin aN => ?_) (fun N h => ?_) (fun a _ b _ aa ab h => ?_)
    (by decide)
  · have ha' : a.val < 4 := by simp [Aux0] at aa; omega
    have hb' : b.val < 4 := by simp [Aux0] at ab; omega
    rcases ov a b ha' hb' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 1, .refl, .refl, Or.inl (by simp [DT0])⟩
    · exact ⟨1, 0, .refl, .refl, Or.inr (by simp [DT0])⟩
    · exact ⟨1, 6, .refl, .single (by simp [DT0]), Or.inr (by simp [DT0])⟩
    · exact ⟨1, 6, .refl, .single (by simp [DT0]), Or.inr (by simp [DT0])⟩
    · exact ⟨6, 1, .single (by simp [DT0]), .refl, Or.inl (by simp [DT0])⟩
    · exact ⟨6, 1, .single (by simp [DT0]), .refl, Or.inl (by simp [DT0])⟩
    · exact ⟨4, 5, .single (by simp [DT0]), .single (by simp [DT0]), Or.inl (by simp [DT0])⟩
    · exact ⟨5, 4, .single (by simp [DT0]), .single (by simp [DT0]), Or.inr (by simp [DT0])⟩
  · fin_cases N <;> simp_all [φ0, Aux0]
  · fin_cases N <;> simp_all [φ0, Aux0]
  · simp only [DT0, List.mem_cons, List.not_mem_nil, or_false, Axiom.sub.injEq, GConcept.atom.injEq,
      reduceCtorEq, and_false, false_or, or_false] at hin
    rcases hin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [Ns0], _, rfl, by simp [φ0, dtX]⟩
    · exact ⟨by simp [Ns0], _, rfl, by simp [φ0, dtX]⟩
    · exact ⟨by simp [Ns0], _, rfl, by simp [φ0, dtX]⟩
    · exact ⟨by simp [Ns0], _, rfl, by simp [φ0, dtX]⟩
    · exact absurd aA (by simp [Aux0])
  · rcases h with rfl | rfl
    · exact ⟨by simp [Ns0], by simp [Aux0], _, rfl⟩
    · exact ⟨by simp [Ns0], by simp [Aux0], _, rfl⟩
  · have ha' : a.val < 4 := by simp [Aux0] at aa; omega
    have hb' : b.val < 4 := by simp [Aux0] at ab; omega
    have : a = b := by fin_cases a <;> fin_cases b <;> simp_all [φ0]
    subst this; exact .refl

/-- **`DtSound` holds for the linear form.** -/
theorem nv_dtSound2 : DtSound (fun N => N ∈ Ns0) (fun N v => dtX evenL (φ0 N) v) DT0 := by
  refine dtSound_xsd2 φ0 (fun ax hax => ?_)
  simp only [DT0, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨_, _, rfl, by simp [Ns0], fun v hv => by simp_all [φ0, dtX]⟩)
  · exact Or.inr (Or.inl ⟨_, _, rfl, by simp [Ns0], fun v hv => by simp_all [φ0, dtX]⟩)
  · exact Or.inl ⟨_, _, rfl, fun v hv => by simp [φ0, dtX] at hv; rcases hv with ⟨rfl, h⟩; simp at h⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, by simp [Ns0], fun v hv => by simp_all [φ0, dtX]⟩)
  · exact Or.inr (Or.inl ⟨_, _, rfl, by simp [Ns0], fun v hv => by simp_all [φ0, dtX]⟩)
  · exact Or.inr (Or.inl ⟨_, _, rfl, by simp [Ns0], fun v hv => by
      simp [φ0, dtX] at hv; rcases hv with rfl | rfl <;> simp [φ0, dtX, dtT]⟩)
  · exact Or.inl ⟨_, _, rfl, fun v hv => by
      simp [φ0, dtX] at hv; rcases hv with ⟨rfl | rfl, h⟩ <;> simp [dtT] at h⟩
  · exact Or.inl ⟨_, _, rfl, fun v hv => by
      rcases v with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [φ0, dtX, dtT] at hv⟩

end NV

end ContextCalculus.CBAlg.XsdMap2
