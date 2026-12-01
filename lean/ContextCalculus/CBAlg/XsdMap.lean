import ContextCalculus.CBAlg.DataRealX

/-!
# KM's datatype map for the XSD types it supports: `Realize` and `DtSound`

`DataRealX` takes two conditions on the datatype map: `Realize` (every label
set allowed by the datatype clauses `DT` has a value carrying its labels and
no other name of `Neg`) and `DtSound` (every value satisfies `DT`).  Here a
concrete value space for the XSD types of the covered corpus inputs
(`integer`, `int`, `nonNegativeInteger`, `decimal`, `double`, `float`,
`boolean`, `string`, `language`, `anyURI`, `dateTime`), literal singletons
and `DataOneOf` ranges, and the two conditions from properties of KM's
clause list that can be read off `km ofn`:

* `XV` (values: decimals as `ℚ`, doubles and floats as separate copies of
  `ℚ`, booleans, strings and URIs by a code in `ℕ`, date-times by `ℤ`),
  `XT`, `dtT`, `XN` (a type, a literal, a `DataOneOf`), `dtX`; `isLang`,
  the codes of language tags, is any infinite set of string codes.
* **`helly_x`**: names that pairwise share a value, and in which every
  `DataOneOf` comes with one of its literals, share a value that avoids any
  finite set of other string literals (different value spaces are disjoint;
  inside a space `0`, `true`, … or a long enough string witness all types).
* **`realize_xsd`**: `Realize` for any class-name type with a map `φ` of
  its datatype names into `XN`, when `DT` has the clash clause
  `N₁ ⊓ N₂ ⊑ ⊥` of every disjoint pair of names (KM emits these), every
  `DataOneOf` name has its cover (`cover_of_clause` turns KM's cover clause
  `N ⊑ l₁ ⊔ … ⊔ lₖ` into this), `Neg` consists of string literals, and `φ`
  is injective on the names.
* `dtSound_xsd`: `DtSound` when every clause of `DT` is a clash of disjoint
  names, an inclusion `M ⊑ N` of contained names, or a cover; the three
  validity lemmas `pt_clash`, `pt_incl`, `pt_cover`.
* Non-vacuity: `nv_realize_xsd`, `nv_dtSound_xsd` on KM's clauses for
  `boolean`, `int`, `string` and the literals `true`, `false`, `"a"`.
-/

namespace ContextCalculus.CBAlg.XsdMap

open ContextCalculus.CBAlg Front DataRealX

set_option linter.unusedSectionVars false

/-- The values. -/
inductive XV
  | dec (q : ℚ)
  | dbl (q : ℚ)
  | flt (q : ℚ)
  | bool (b : Bool)
  | str (s : ℕ)
  | uri (s : ℕ)
  | dtm (n : ℤ)
  deriving DecidableEq

/-- The XSD types. -/
inductive XT
  | integer | int | nonNegativeInteger | decimal | double | float | boolean | string | language
  | anyURI | dateTime
  deriving DecidableEq

variable (isLang : ℕ → Prop)

/-- The value spaces. -/
def dtT : XT → XV → Prop
  | .integer, .dec q => q.den = 1
  | .int, .dec q => q.den = 1 ∧ -2147483648 ≤ q ∧ q ≤ 2147483647
  | .nonNegativeInteger, .dec q => q.den = 1 ∧ 0 ≤ q
  | .decimal, .dec _ => True
  | .double, .dbl _ => True
  | .float, .flt _ => True
  | .boolean, .bool _ => True
  | .string, .str _ => True
  | .language, .str s => isLang s
  | .anyURI, .uri _ => True
  | .dateTime, .dtm _ => True
  | _, _ => False

/-- Datatype names: a type, a literal, a `DataOneOf`. -/
inductive XN
  | ty (t : XT)
  | lit (v : XV)
  | oneOf (vs : List XV)

def dtX : XN → XV → Prop
  | .ty t, v => dtT isLang t v
  | .lit w, v => v = w
  | .oneOf vs, v => v ∈ vs

/-- The witness of a type's value space, avoiding the string codes `F`. -/
noncomputable def wit (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset ℕ) : XT → XV
  | .integer | .int | .nonNegativeInteger | .decimal => .dec 0
  | .double => .dbl 0
  | .float => .flt 0
  | .boolean => .bool true
  | .string | .language => .str (Classical.choose (hL F))
  | .anyURI => .uri 0
  | .dateTime => .dtm 0

variable {isLang}

theorem wit_ok (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset ℕ) (t a : XT) (v : XV)
    (ht : dtT isLang t v) (ha : dtT isLang a v) : dtT isLang a (wit isLang hL F t) := by
  have hs := (Classical.choose_spec (hL F)).2
  cases t <;> cases a <;> cases v <;> simp_all [dtT, wit]

theorem wit_avoid (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (F : Finset ℕ) (t : XT) :
    ∀ s ∈ F, wit isLang hL F t ≠ .str s := by
  intro s hs h
  have hn := (Classical.choose_spec (hL F)).1
  cases t <;> simp only [wit, XV.str.injEq, reduceCtorEq] at h <;> exact hn (h ▸ hs)

/-- **Helly for KM's value spaces, avoiding finitely many strings.** -/
theorem helly_x (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) (S : List XN)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, ∃ v, dtX isLang a v ∧ dtX isLang b v)
    (hcov : ∀ vs, XN.oneOf vs ∈ S → ∃ w ∈ vs, XN.lit w ∈ S) (F : Finset ℕ)
    (hF : ∀ s ∈ F, XN.lit (.str s) ∉ S) :
    ∃ v, (∀ a ∈ S, dtX isLang a v) ∧ ∀ s ∈ F, v ≠ .str s := by
  classical
  by_cases hl : ∃ w, XN.lit w ∈ S
  · obtain ⟨w, hw⟩ := hl
    refine ⟨w, fun a ha => ?_, fun s hs he => hF s hs (he ▸ hw)⟩
    obtain ⟨v, hv1, hv2⟩ := hpair _ hw a ha
    simp only [dtX] at hv1; subst hv1; exact hv2
  · have hno : ∀ a ∈ S, ∃ t, a = .ty t := by
      intro a ha
      rcases a with t | w | vs
      · exact ⟨t, rfl⟩
      · exact absurd ⟨w, ha⟩ hl
      · obtain ⟨w, -, hw⟩ := hcov vs ha; exact absurd ⟨w, hw⟩ hl
    by_cases hS : S = []
    · subst hS; exact ⟨.dec 0, fun _ h => absurd h List.not_mem_nil, fun _ _ h => XV.noConfusion h⟩
    obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hS
    obtain ⟨t0, rfl⟩ := hno _ ha0
    refine ⟨wit isLang hL F t0, fun a ha => ?_, wit_avoid hL F t0⟩
    obtain ⟨t, rfl⟩ := hno _ ha
    obtain ⟨v, hv1, hv2⟩ := hpair _ ha0 _ ha
    exact wit_ok hL F t0 t v hv1 hv2

/-! ## `Realize` and `DtSound` for a source's datatype names -/

/-- The code of a string literal name. -/
def strOf : XN → Option ℕ
  | .lit (.str s) => some s
  | _ => none

theorem strOf_eq (a : XN) (s : ℕ) : strOf a = some s ↔ a = .lit (.str s) := by
  rcases a with t | (_ | _ | _ | _ | s' | _ | _) | vs <;> simp [strOf]

variable {CN RN : Type} (φ : CN → XN)

theorem pt_clash_iff (L : CN → Prop) (N₁ N₂ : CN) :
    PtHolds (RN := RN) L (.sub (.and (.atom N₁) (.atom N₂)) .bot) ↔ ¬ (L N₁ ∧ L N₂) := by
  simp [PtHolds, gext]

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

/-- **The datatype map meets `Realize`.** -/
theorem realize_xsd (hL : ∀ F : Finset ℕ, ∃ n ∉ F, isLang n) {Ns : List CN} {Neg : CN → Prop}
    {DT : List (Axiom CN RN)}
    (hclash : ∀ N₁ ∈ Ns, ∀ N₂ ∈ Ns, (∀ v, ¬ (dtX isLang (φ N₁) v ∧ dtX isLang (φ N₂) v)) →
      Axiom.sub (.and (.atom N₁) (.atom N₂)) .bot ∈ DT ∨
        Axiom.sub (.and (.atom N₂) (.atom N₁)) .bot ∈ DT)
    (hcov : ∀ N ∈ Ns, ∀ vs, φ N = .oneOf vs → ∃ Ms : List CN,
      Axiom.sub (.atom N) (orAtoms Ms) ∈ DT ∧ ∀ M ∈ Ms, M ∈ Ns ∧ ∃ w ∈ vs, φ M = .lit w)
    (hneg : ∀ N, Neg N → N ∈ Ns ∧ ∃ s, φ N = .lit (.str s))
    (hinj : ∀ N₁ ∈ Ns, ∀ N₂ ∈ Ns, φ N₁ = φ N₂ → N₁ = N₂) :
    Realize (fun N => N ∈ Ns) Neg (fun N v => dtX isLang (φ N) v) DT := by
  classical
  intro L hLc
  set S := (Ns.filter (fun N => L N)).map φ with hSdef
  have memS : ∀ a, a ∈ S ↔ ∃ N ∈ Ns, L N ∧ φ N = a := by
    intro a; simp [hSdef, and_assoc]
  have hpair : ∀ a ∈ S, ∀ b ∈ S, ∃ v, dtX isLang a v ∧ dtX isLang b v := by
    intro a ha b hb
    obtain ⟨N₁, h1, l1, rfl⟩ := (memS a).1 ha
    obtain ⟨N₂, h2, l2, rfl⟩ := (memS b).1 hb
    by_contra hn
    push Not at hn
    rcases hclash N₁ h1 N₂ h2 (fun v hv => hn v hv.1 hv.2) with hc | hc
    · exact (pt_clash_iff L N₁ N₂).1 (hLc _ hc) ⟨l1, l2⟩
    · exact (pt_clash_iff L N₂ N₁).1 (hLc _ hc) ⟨l2, l1⟩
  have hcovS : ∀ vs, XN.oneOf vs ∈ S → ∃ w ∈ vs, XN.lit w ∈ S := by
    intro vs hv
    obtain ⟨N, hN, lN, hφ⟩ := (memS _).1 hv
    obtain ⟨Ms, hax, hMs⟩ := hcov N hN vs hφ
    have h := hLc _ hax
    simp only [PtHolds, gext] at h
    obtain ⟨M, hM, lM⟩ := (gext_orAtoms L Ms).1 (h lN)
    obtain ⟨hMN, w, hw, hφM⟩ := hMs M hM
    exact ⟨w, hw, (memS _).2 ⟨M, hMN, lM, hφM⟩⟩
  -- the string codes of the `Neg` names outside `L`
  let F : Finset ℕ := ((Ns.filter (fun N => ¬ L N)).filterMap (fun N => strOf (φ N))).toFinset
  have hF : ∀ s ∈ F, XN.lit (.str s) ∉ S := by
    intro s hs hS
    simp only [F, List.mem_toFinset, List.mem_filterMap, List.mem_filter] at hs
    obtain ⟨N, ⟨hN, hnL⟩, hm⟩ := hs
    obtain ⟨N', hN', lN', hφ'⟩ := (memS _).1 hS
    have hφN : φ N = .lit (.str s) := (strOf_eq _ _).1 hm
    have := hinj N hN N' hN' (hφN.trans hφ'.symm)
    subst this
    have hnL' : ¬ L N := by simpa using hnL
    exact hnL' lN'
  obtain ⟨v, hv, hav⟩ := helly_x hL S hpair hcovS F hF
  refine ⟨v, fun N hN lN => hv _ ((memS _).2 ⟨N, hN, lN, rfl⟩), fun N hNeg hd => ?_⟩
  by_contra hnL
  obtain ⟨hN, s, hφ⟩ := hneg N hNeg
  have hvs : v = .str s := by simpa [dtX, hφ] using hd
  refine hav s ?_ hvs
  simp only [F, List.mem_toFinset, List.mem_filterMap, List.mem_filter]
  exact ⟨N, ⟨hN, by simpa using hnL⟩, (strOf_eq _ _).2 hφ⟩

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
theorem dtSound_xsd {Ns : List CN} {DT : List (Axiom CN RN)}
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

/-! ## Non-vacuity: KM's clauses for `boolean`, `int`, `string`, `true`, `false`, `"a"` -/

namespace NV

/-- Language tags: the even codes (any infinite set will do). -/
def evenL : ℕ → Prop := fun n => n % 2 = 0

theorem evenL_inf : ∀ F : Finset ℕ, ∃ n ∉ F, evenL n := by
  intro F
  refine ⟨2 * (F.sup id + 1), fun h => ?_, by simp [evenL]⟩
  have := Finset.le_sup (f := id) h
  simp only [id] at this; omega

/-- Names `0 = boolean`, `1 = int`, `2 = string`, `3 = true`, `4 = false`, `5 = "a"` (code 7). -/
def φ0 : Fin 6 → XN
  | 0 => .ty .boolean | 1 => .ty .int | 2 => .ty .string
  | 3 => .lit (.bool true) | 4 => .lit (.bool false) | 5 => .lit (.str 7)

def Ns0 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- KM's clauses: pairwise clashes of disjoint names, memberships, the
boolean cover. -/
def DT0 : List (Axiom (Fin 6) Unit) :=
  [.sub (.and (.atom 0) (.atom 1)) .bot, .sub (.and (.atom 0) (.atom 2)) .bot,
   .sub (.and (.atom 1) (.atom 2)) .bot, .sub (.and (.atom 0) (.atom 5)) .bot,
   .sub (.and (.atom 1) (.atom 3)) .bot, .sub (.and (.atom 1) (.atom 4)) .bot,
   .sub (.and (.atom 1) (.atom 5)) .bot, .sub (.and (.atom 2) (.atom 3)) .bot,
   .sub (.and (.atom 2) (.atom 4)) .bot, .sub (.and (.atom 3) (.atom 4)) .bot,
   .sub (.and (.atom 3) (.atom 5)) .bot, .sub (.and (.atom 4) (.atom 5)) .bot,
   .sub (.atom 3) (.atom 0), .sub (.atom 4) (.atom 0), .sub (.atom 5) (.atom 2),
   .sub (.atom 0) (orAtoms [3, 4])]

theorem dis (a b : Fin 6) : (∀ v, ¬ (dtX evenL (φ0 a) v ∧ dtX evenL (φ0 b) v)) ↔
    ¬ ((a = 0 ∧ (b = 0 ∨ b = 3 ∨ b = 4)) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ (b = 2 ∨ b = 5)) ∨
      (a = 3 ∧ (b = 0 ∨ b = 3)) ∨ (a = 4 ∧ (b = 0 ∨ b = 4)) ∨ (a = 5 ∧ (b = 2 ∨ b = 5))) := by
  constructor
  · intro h hc
    rcases hc with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact h (.bool true) (by simp [φ0, dtX, dtT])
    · exact h (.bool true) (by simp [φ0, dtX, dtT])
    · exact h (.bool false) (by simp [φ0, dtX, dtT])
    · exact h (.dec 0) (by simp [φ0, dtX, dtT])
    · exact h (.str 7) (by simp [φ0, dtX, dtT])
    · exact h (.str 7) (by simp [φ0, dtX, dtT])
    · exact h (.bool true) (by simp [φ0, dtX, dtT])
    · exact h (.bool true) (by simp [φ0, dtX, dtT])
    · exact h (.bool false) (by simp [φ0, dtX, dtT])
    · exact h (.bool false) (by simp [φ0, dtX, dtT])
    · exact h (.str 7) (by simp [φ0, dtX, dtT])
    · exact h (.str 7) (by simp [φ0, dtX, dtT])
  · intro hn v hv
    apply hn
    fin_cases a <;> fin_cases b <;> rcases v with _ | _ | _ | b' | _ | _ | _ <;>
      simp_all [φ0, dtX, dtT] <;> (try cases b') <;> simp_all

/-- **`Realize` holds for KM's clauses with `Neg = {"a"}`.** -/
theorem nv_realize_xsd :
    Realize (fun N => N ∈ Ns0) (fun N => N = 5) (fun N v => dtX evenL (φ0 N) v) DT0 := by
  refine realize_xsd φ0 evenL_inf (fun a _ b _ h => ?_) (fun N _ vs h => ?_)
    (fun N h => ⟨by subst h; simp [Ns0], 7, by subst h; rfl⟩) (fun a _ b _ h => ?_)
  · have := (dis a b).1 h
    fin_cases a <;> fin_cases b <;> simp_all [DT0]
  · fin_cases N <;> simp [φ0] at h
  · fin_cases a <;> fin_cases b <;> simp_all [φ0]

/-- **`DtSound` holds for KM's clauses.** -/
theorem nv_dtSound_xsd : DtSound (fun N => N ∈ Ns0) (fun N v => dtX evenL (φ0 N) v) DT0 := by
  refine dtSound_xsd φ0 (fun ax hax => ?_)
  simp only [DT0, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first
    | exact Or.inl ⟨_, _, rfl, (dis _ _).2 (by decide)⟩
    | exact Or.inr (Or.inl ⟨_, _, rfl, by simp [Ns0], fun v hv => by
        rcases v with _ | _ | _ | _ | _ | _ | _ <;> simp_all [φ0, dtX, dtT]⟩)
    | exact Or.inr (Or.inr ⟨_, _, rfl, by simp [Ns0], fun v hv => by
        rcases v with _ | _ | _ | b | _ | _ | _ <;> simp_all [φ0, dtX, dtT] <;> cases b <;> simp⟩)

end NV

end ContextCalculus.CBAlg.XsdMap
