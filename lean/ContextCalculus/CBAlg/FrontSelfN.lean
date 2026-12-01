import ContextCalculus.CBAlg.FrontSelf
import ContextCalculus.CBAlg.FrontCheck

/-!
# Loops in a certified run: the loop concept as a symbol of the run

KM writes `∃R.Self`, `Reflexive(R)` and `Irreflexive(R)` with the loop atom
`R(x, x)` (`FrontSelf.SClause`).  Neither half of the per-run checker reads
that atom.  In certified mode the engine therefore runs on `elimN σ O`: the
loop-free clause set of `FrontSelf.elimS` with the loop symbol `.inr R` named
by a concept `σ R` of the run (KM's `__self__<k>__<R>`).  This file carries
both halves across:

* **`elimN_entails_iff`**, `elimN_unsat_iff`, `elimN_consistent_iff`: the
  answers of `O` (with loops) and of `elimN σ O` coincide, when `σ` is
  injective on a role list `Rs` that holds every role of `O`, and no `σ R` is
  a concept of `O` (`LoopOK`, decided by `loopOKb`) or the queried name.
* **`cover_model`**: the run's clause set `E` (as the engine interned it, with
  its own variable numbers and atom order) has the same models as `elimN σ O`
  when every clause of each is subsumed by a variable renaming of a clause of
  the other (`coverAll`, renamings are untrusted hints).
* **`front_entailsS`**, `front_unsatS`, `front_consistentS`: the frontend
  check (`FrontCheck.frontOK`) run on `O` with every loop written as the
  concept `σ R` (`deloop`) against the source with `∃R.Self` written as the
  atom `σ R` gives the source answers with the loop semantics (`selfDI`: the
  atom `σ R` denotes the loops of `R`).
* **`self_entails`**, `self_unsat`, `self_consistent`: the three joined, from
  the run's clause set to the source.
-/

namespace ContextCalculus.CBAlg.FrontSelfN

open ContextCalculus.CBAlg FrontSelf FrontCheck

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-! ## Loops written as concepts -/

/-- The loop atom `R(x, x)` written as the concept atom `σ R (x)`. -/
def deA (σ : Rol → Con) : SAt F Con Rol → OA F Con Rol
  | .o a => a
  | .self R => .cx (σ R)

def deloop (σ : Rol → Con) (oc : SClause F Con Rol) : OClause F Con Rol :=
  ⟨oc.body.map (deA σ), oc.head.map (deA σ)⟩

/-- **The loop-free clause set over the run's concepts**: `elimS` with the
loop symbol `.inr R` renamed to `σ R`. -/
def elimN (σ : Rol → Con) (O : List (SClause F Con Rol)) : List (OClause F Con Rol) :=
  (elimS O).map (mapOC id (Sum.elim id σ) id)

/-- The role of an atom (loops included). -/
def sRol : SAt F Con Rol → Option Rol
  | .self R => some R
  | .o (.out R _) => some R
  | .o (.inn R _) => some R
  | _ => none

/-- The concept of an atom. -/
def sCon : SAt F Con Rol → Option Con
  | .o (.cx B) => some B
  | .o (.cn B _) => some B
  | _ => none

variable [DecidableEq Con] [DecidableEq Rol]

/-- The role whose loop concept is `c`, if any. -/
def lookR (σ : Rol → Con) (Rs : List Rol) (c : Con) : Option Rol :=
  Rs.find? (fun R => decide (σ R = c))

/-- The conditions on the loop concepts. -/
structure LoopOK (σ : Rol → Con) (Rs : List Rol) (O : List (SClause F Con Rol)) : Prop where
  inj : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂
  roles : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, sRol a = some R → R ∈ Rs
  fresh : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c

def atomOKb (σ : Rol → Con) (Rs : List Rol) (a : SAt F Con Rol) : Bool :=
  (match sRol a with | some R => Rs.contains R | none => true) &&
    (match sCon a with | some c => Rs.all (fun R => σ R != c) | none => true)

def loopOKb (σ : Rol → Con) (Rs : List Rol) (O : List (SClause F Con Rol)) : Bool :=
  Rs.all (fun R₁ => Rs.all (fun R₂ => !(σ R₁ == σ R₂) || R₁ == R₂)) &&
    O.all (fun oc => (oc.body ++ oc.head).all (atomOKb σ Rs))

theorem loopOK_of_b {σ : Rol → Con} {Rs : List Rol} {O : List (SClause F Con Rol)}
    (h : loopOKb σ Rs O = true) : LoopOK σ Rs O := by
  simp only [loopOKb, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hi, ho⟩ := h
  refine ⟨fun R₁ h₁ R₂ h₂ he => ?_, fun oc hoc a ha R hR => ?_, fun oc hoc a ha c hc R hRm => ?_⟩
  · have := hi R₁ h₁ R₂ h₂
    simpa [he] using this
  · have := ho oc hoc a ha
    simp only [atomOKb, hR, Bool.and_eq_true, List.contains_iff_mem] at this
    exact this.1
  · have := ho oc hoc a ha
    simp only [atomOKb, hc, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 R hRm
    simpa using this

theorem lookR_self {σ : Rol → Con} {Rs : List Rol}
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) {R : Rol} (hR : R ∈ Rs) :
    lookR σ Rs (σ R) = some R := by
  unfold lookR
  cases hf : Rs.find? (fun R' => decide (σ R' = σ R)) with
  | none =>
    have := List.find?_eq_none.1 hf R hR
    simp at this
  | some R' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    rw [hi R' h2 R hR h1]

theorem lookR_none {σ : Rol → Con} {Rs : List Rol} {c : Con} (h : ∀ R ∈ Rs, σ R ≠ c) :
    lookR σ Rs c = none := by
  unfold lookR
  exact List.find?_eq_none.2 (fun R hR => by simpa using h R hR)

/-! ## Interpretations with the loop concepts set to the loops -/

section Interp

variable {D : Type}

/-- The loop concepts denote the loops; every other symbol as in `I`. -/
def setL (σ : Rol → Con) (Rs : List Rol) (I : Interp F Con Rol D) : Interp F Con Rol D :=
  ⟨fun c d => match lookR σ Rs c with
    | some R => I.role R d d
    | none => I.conc c d, I.role, I.fn⟩

/-- **The source semantics with loops**: the atom `σ R` of the decoded source
denotes the loops of `R`. -/
def selfDI (σ : Rol → Con) (Rs : List Rol) (I : DI Con Rol D) : DI Con Rol D :=
  ⟨fun c d => match lookR σ Rs c with
    | some R => I.role R d d
    | none => I.conc c d, I.role⟩

theorem setL_conc_none {σ : Rol → Con} {Rs : List Rol} (I : Interp F Con Rol D) {c : Con}
    (h : ∀ R ∈ Rs, σ R ≠ c) (d : D) : (setL σ Rs I).conc c d ↔ I.conc c d := by
  simp only [setL, lookR_none h]

theorem setL_conc_self {σ : Rol → Con} {Rs : List Rol} (I : Interp F Con Rol D)
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) {R : Rol} (hR : R ∈ Rs) (d : D) :
    (setL σ Rs I).conc (σ R) d ↔ I.role R d d := by
  simp only [setL, lookR_self hi hR]

theorem selfDI_none {σ : Rol → Con} {Rs : List Rol} (I : DI Con Rol D) {c : Con}
    (h : ∀ R ∈ Rs, σ R ≠ c) (d : D) : (selfDI σ Rs I).conc c d ↔ I.conc c d := by
  simp only [selfDI, lookR_none h]

theorem selfDI_self {σ : Rol → Con} {Rs : List Rol} (I : DI Con Rol D)
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) {R : Rol} (hR : R ∈ Rs) (d : D) :
    (selfDI σ Rs I).conc (σ R) d ↔ I.role R d d := by
  simp only [selfDI, lookR_self hi hR]

theorem selfDI_setL (σ : Rol → Con) (Rs : List Rol) (I : Interp F Con Rol D) :
    selfDI σ Rs (dI (setL σ Rs I)) = dI (setL σ Rs I) := by
  simp only [selfDI, dI, setL]
  congr 1
  funext c d
  cases lookR σ Rs c <;> rfl

theorem enl_nil (J : Interp F Con Rol D) : enl ([] : List (Rol × Rol)) J = J := by
  cases J
  simp only [enl, List.not_mem_nil, false_and, exists_false, or_false]

/-! ## Atoms -/

theorem holds_deA {σ : Rol → Con} {Rs : List Rol} (I : Interp F Con Rol D)
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) (d : D) (e : ℕ → D) {a : SAt F Con Rol}
    (hr : ∀ R, sRol a = some R → R ∈ Rs) (hc : ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c) :
    holdsO (setL σ Rs I) d e (deA σ a) ↔ holdsS I d e a := by
  rcases a with (B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩) | R
  · exact setL_conc_none I (hc B rfl) d
  · exact setL_conc_none I (hc B rfl) _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact setL_conc_self I hi (hr R rfl) d

/-- An atom of `elimN` read in `setL` is the atom of `elimS` read in `selfI`. -/
theorem holds_mapTA {σ : Rol → Con} {Rs : List Rol} (I : Interp F Con Rol D)
    (hi : ∀ R₁ ∈ Rs, ∀ R₂ ∈ Rs, σ R₁ = σ R₂ → R₁ = R₂) (T : List ℕ) (d : D) (e : ℕ → D)
    {a : SAt F Con Rol}
    (hr : ∀ R, sRol a = some R → R ∈ Rs) (hc : ∀ c, sCon a = some c → ∀ R ∈ Rs, σ R ≠ c) :
    holdsO (setL σ Rs I) d e (mapOA id (Sum.elim id σ) id (tA T a)) ↔
      holdsO (selfI I) d e (tA T a) := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  · exact setL_conc_none I (hc B rfl) d
  · simp only [tA]
    split_ifs
    · exact setL_conc_none I (hc B rfl) d
    · exact setL_conc_none I (hc B rfl) _
  · exact setL_conc_none I (hc B rfl) _
  · simp only [tA]
    split_ifs
    · exact setL_conc_self I hi (hr R rfl) d
    · exact Iff.rfl
  · exact Iff.rfl
  · simp only [tA]
    split_ifs
    · exact setL_conc_self I hi (hr R rfl) d
    · exact Iff.rfl
  · exact Iff.rfl
  · exact setL_conc_self I hi (hr R rfl) d

theorem setL_model {σ : Rol → Con} {Rs : List Rol} {O : List (SClause F Con Rol)}
    (hL : LoopOK σ Rs O) {I : Interp F Con Rol D} (hI : SModel I O) :
    Model (setL σ Rs I) (elimN σ O) := by
  intro oc' hoc' d e hb
  obtain ⟨oc1, hoc1, rfl⟩ := List.mem_map.1 hoc'
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hoc1
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
  have hat : ∀ a ∈ oc.body ++ oc.head, ∀ e : ℕ → D,
      holdsO (setL σ Rs I) d e (mapOA id (Sum.elim id σ) id (tA T a)) ↔
        holdsO (selfI I) d e (tA T a) := fun a ha e =>
    holds_mapTA I hL.inj T d e (hL.roles oc hoc a ha) (hL.fresh oc hoc a ha)
  obtain ⟨a', ha', hh⟩ := selfI_model hI (instS T oc) hoc1 d e (fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (hat a (List.mem_append_left _ ha) e).1
      (hb _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩)))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩,
    (hat a (List.mem_append_right _ ha) e).2 hh⟩

/-- The other way: a model of `elimN σ O` read back through the renaming and
`FrontSelf.unS` (two copies, loops from the loop concepts) is a model of `O`. -/
theorem unS_push_model {σ : Rol → Con} {O : List (SClause F Con Rol)} {J : Interp F Con Rol D}
    (hJ : Model J (elimN σ O)) : SModel (unS (pushI id (Sum.elim id σ) id J)) O :=
  unS_model (model_push id (Sum.elim id σ) id hJ)

end Interp

/-! ## The answers of `O` and `elimN σ O` -/

section Answers

variable {σ : Rol → Con} {Rs : List Rol} {O : List (SClause F Con Rol)}

theorem elimN_entails_iff (hL : LoopOK σ Rs O) {A B : Con} (hA : ∀ R ∈ Rs, σ R ≠ A)
    (hB : ∀ R ∈ Rs, σ R ≠ B) : Entails (elimN σ O) A B ↔ SEntails O A B := by
  constructor
  · intro h D I hI d hAd
    have := h D (setL σ Rs I) (setL_model hL hI) d ((setL_conc_none I hA d).2 hAd)
    exact (setL_conc_none I hB d).1 this
  · intro h D J hJ d hAd
    exact h (D × Bool) _ (unS_push_model hJ) (d, false) hAd

theorem elimN_unsat_iff (hL : LoopOK σ Rs O) {A : Con} (hA : ∀ R ∈ Rs, σ R ≠ A) :
    Unsat (elimN σ O) A ↔ SUnsat O A := by
  constructor
  · intro h D I hI d hAd
    exact h D (setL σ Rs I) (setL_model hL hI) d ((setL_conc_none I hA d).2 hAd)
  · intro h D J hJ d hAd
    exact h (D × Bool) _ (unS_push_model hJ) (d, false) hAd

theorem elimN_consistent_iff (hL : LoopOK σ Rs O) : Consistent (elimN σ O) ↔ SConsistent O := by
  constructor
  · rintro ⟨D, J, ⟨d⟩, hJ⟩
    exact ⟨D × Bool, _, ⟨(d, false)⟩, unS_push_model hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, setL σ Rs I, hne, setL_model hL hI⟩

end Answers

/-! ## The run's clause set: the same clauses up to variable names -/

section Cover

/-- Rename the neighbour variables. -/
def renOT (π : ℕ → ℕ) : OT F → OT F
  | .z j => .z (π j)
  | .f i => .f i

def renOA (π : ℕ → ℕ) : OA F Con Rol → OA F Con Rol
  | .cx B => .cx B
  | .cn B t => .cn B (renOT π t)
  | .out R t => .out R (renOT π t)
  | .inn R t => .inn R (renOT π t)

theorem holds_ren {D : Type} (I : Interp F Con Rol D) (π : ℕ → ℕ) (d : D) (e : ℕ → D)
    (a : OA F Con Rol) : holdsO I d e (renOA π a) ↔ holdsO I d (e ∘ π) a := by
  rcases a with B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩ <;> exact Iff.rfl

variable [DecidableEq F]

/-- `c` renamed by `π` subsumes `c'`: its body and head lie in those of `c'`. -/
def subsB (π : ℕ → ℕ) (c c' : OClause F Con Rol) : Bool :=
  c.body.all (fun a => c'.body.contains (renOA π a)) &&
    c.head.all (fun a => c'.head.contains (renOA π a))

/-- A body atom is also in the head. -/
def tautB (c : OClause F Con Rol) : Bool := c.body.any (fun a => c.head.contains a)

/-- `c'` is a tautology or subsumed by a renaming (the hints `hs`: an index
into `L` and a renaming) of a clause of `L`. -/
def coverB (L : Array (OClause F Con Rol)) (hs : List (ℕ × (ℕ → ℕ))) (c' : OClause F Con Rol) : Bool :=
  tautB c' || hs.any (fun p => match L[p.1]? with
    | some c => subsB p.2 c c'
    | none => false)

/-- Every clause of `E` is covered, with the hints `H` (one list per clause). -/
def coverAll (L : Array (OClause F Con Rol)) (E : List (OClause F Con Rol))
    (H : List (List (ℕ × (ℕ → ℕ)))) : Bool :=
  E.length == H.length && (E.zip H).all (fun p => coverB L p.2 p.1)

theorem cover_holds {D : Type} {I : Interp F Con Rol D} {L : Array (OClause F Con Rol)}
    (hI : Model I L.toList) {hs : List (ℕ × (ℕ → ℕ))} {c' : OClause F Con Rol}
    (h : coverB L hs c' = true) : Model I [c'] := by
  intro oc hoc d e hb
  rw [List.mem_singleton] at hoc
  subst hoc
  simp only [coverB, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨i, π⟩, -, hp⟩
  · simp only [tautB, List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨a, ha, hh⟩ := h
    exact ⟨a, hh, hb a ha⟩
  · simp only at hp
    cases hc : L[i]? with
    | none => rw [hc] at hp; cases hp
    | some c =>
      rw [hc] at hp
      simp only [subsB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hp
      have hcL : c ∈ L.toList := by
        obtain ⟨hi, hci⟩ := Array.getElem?_eq_some_iff.1 hc
        rw [← hci]; exact Array.getElem_mem_toList hi
      obtain ⟨a, ha, hh⟩ := hI c hcL d (e ∘ π) (fun a ha =>
        (holds_ren I π d e a).1 (hb _ (hp.1 a ha)))
      exact ⟨_, hp.2 a ha, (holds_ren I π d e a).2 hh⟩

theorem cover_model {D : Type} {I : Interp F Con Rol D} {L : Array (OClause F Con Rol)}
    {E : List (OClause F Con Rol)} {H : List (List (ℕ × (ℕ → ℕ)))}
    (h : coverAll L E H = true) (hI : Model I L.toList) : Model I E := by
  simp only [coverAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro c' hc'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
  have hz : (E[i], H[i]'(hlen ▸ hi)) ∈ E.zip H := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, ← hlen], by simp⟩
  exact cover_holds hI (hall _ hz) _ (List.mem_singleton_self _)

/-- Clause sets that cover each other have the same models. -/
theorem model_iff_of_cover {D : Type} {I : Interp F Con Rol D} {E L : List (OClause F Con Rol)}
    {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
    (h₁ : coverAll L.toArray E H₁ = true) (h₂ : coverAll E.toArray L H₂ = true) :
    Model I E ↔ Model I L :=
  ⟨fun h => cover_model h₂ (by simpa using h), fun h => cover_model h₁ (by simpa using h)⟩

end Cover


/-! ## The source with loops -/

section Source

/-- Source answers with the loop semantics: the atom `σ R` denotes the loops
of `R` (`selfDI`); this is how the checker reads `∃R.Self` (decoded as the
atom `σ R`), `Reflexive(R)` (`⊤ ⊑ σ R`) and `Irreflexive(R)` (`σ R ⊑ ⊥`). -/
def DEntailsS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModel (selfDI σ Rs I) S → ∀ d, I.conc A d → I.conc B d

def DUnsatS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModel (selfDI σ Rs I) S → ∀ d, ¬ I.conc A d

def DConsistentS (σ : Rol → Con) (Rs : List Rol) (S : List (GAx Con Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModel (selfDI σ Rs I) S

variable [DecidableEq F] (fi : FIn F Con Rol) {σ : Rol → Con} {Rs : List Rol}
  {O : List (SClause F Con Rol)}

/-- The frontend's clause model of a source model (`jOf`) is a model of `O`. -/
theorem jOf_smodel (h : frontOK fi = true) (hO : fi.O.toList = O.map (deloop σ))
    (hL : LoopOK σ Rs O) (hpsi : ∀ R ∈ Rs, fi.psi (σ R) = none) {D : Type} {I : DI Con Rol D}
    (hI : DModel (selfDI σ Rs I) fi.S.toList) : SModel (jOf fi (selfDI σ Rs I)) O := by
  have hm := model_of_dmodel fi h hI
  rw [hO] at hm
  intro oc hoc d e hb
  have hat : ∀ a ∈ oc.body ++ oc.head,
      holdsO (jOf fi (selfDI σ Rs I)) d e (deA σ a) ↔ holdsS (jOf fi (selfDI σ Rs I)) d e a := by
    intro a ha
    rcases a with a | R
    · exact Iff.rfl
    · have hR := hL.roles oc hoc _ ha R rfl
      show (jOf fi (selfDI σ Rs I)).conc (σ R) d ↔ (selfDI σ Rs I).role R d d
      rw [jOf_name fi _ (hpsi R hR)]
      exact selfDI_self I hL.inj hR d
  obtain ⟨a', ha', hh⟩ := hm _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (hat a (List.mem_append_left _ ha)).2 (hb a ha))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  exact ⟨a, ha, (hat a (List.mem_append_right _ ha)).1 hh⟩

/-- A model of `O` with the loop concepts set to the loops is a source model. -/
theorem setL_dmodel (h : frontOK fi = true) (hpru : fi.pru = []) (hO : fi.O.toList = O.map (deloop σ))
    (hL : LoopOK σ Rs O) {D : Type} {I : Interp F Con Rol D} (hI : SModel I O) :
    DModel (selfDI σ Rs (dI (setL σ Rs I))) fi.S.toList := by
  rw [selfDI_setL]
  have hm : Model (setL σ Rs I) fi.O.toList := by
    rw [hO]
    intro oc' hoc' d e hb
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    have hat : ∀ a ∈ oc.body ++ oc.head, holdsO (setL σ Rs I) d e (deA σ a) ↔ holdsS I d e a :=
      fun a ha => holds_deA I hL.inj d e (hL.roles oc hoc a ha) (hL.fresh oc hoc a ha)
    obtain ⟨a, ha, hh⟩ := hI oc hoc d e (fun a ha =>
      (hat a (List.mem_append_left _ ha)).1 (hb _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
    exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (hat a (List.mem_append_right _ ha)).2 hh⟩
  have := dmodel_of_model fi h hm
  rwa [hpru, enl_nil] at this

variable (h : frontOK fi = true) (hpru : fi.pru = []) (hO : fi.O.toList = O.map (deloop σ))
  (hL : LoopOK σ Rs O) (hpsi : ∀ R ∈ Rs, fi.psi (σ R) = none)
include h hpru hO hL hpsi

/-- **Named subsumption: the clauses with loops and the source with Self.** -/
theorem front_entailsS {A B : Con} (hA : fi.psi A = none) (hB : fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    SEntails O A B ↔ DEntailsS σ Rs fi.S.toList A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D _ (jOf_smodel fi h hO hL hpsi hI) d
      ((jOf_name fi _ hA d).2 ((selfDI_none I hAR d).2 hAd))
    exact (selfDI_none I hBR d).1 ((jOf_name fi _ hB d).1 this)
  · intro hE D I hI d hAd
    have := hE D _ (setL_dmodel fi h hpru hO hL hI) d ((setL_conc_none I hAR d).2 hAd)
    exact (setL_conc_none I hBR d).1 this

theorem front_unsatS {A : Con} (hA : fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    SUnsat O A ↔ DUnsatS σ Rs fi.S.toList A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D _ (jOf_smodel fi h hO hL hpsi hI) d
      ((jOf_name fi _ hA d).2 ((selfDI_none I hAR d).2 hAd))
  · intro hU D I hI d hAd
    exact hU D _ (setL_dmodel fi h hpru hO hL hI) d ((setL_conc_none I hAR d).2 hAd)

theorem front_consistentS : SConsistent O ↔ DConsistentS σ Rs fi.S.toList := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, _, hne, setL_dmodel fi h hpru hO hL hI⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, _, hne, jOf_smodel fi h hO hL hpsi hI⟩

/-! ## End to end: the run's clause set and the source -/

variable {E : List (OClause F Con Rol)} {H₁ H₂ : List (List (ℕ × (ℕ → ℕ)))}
  (h₁ : coverAll (elimN σ O).toArray E H₁ = true) (h₂ : coverAll E.toArray (elimN σ O) H₂ = true)
include h₁ h₂

theorem entails_cover {A B : Con} : Entails E A B ↔ Entails (elimN σ O) A B :=
  ⟨fun hE D J hJ => hE D J ((model_iff_of_cover h₁ h₂).2 hJ),
   fun hE D J hJ => hE D J ((model_iff_of_cover h₁ h₂).1 hJ)⟩

/-- **The run's answers are the source answers with loops** (subsumption). -/
theorem self_entails {A B : Con} (hA : fi.psi A = none) (hB : fi.psi B = none)
    (hAR : ∀ R ∈ Rs, σ R ≠ A) (hBR : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E A B ↔ DEntailsS σ Rs fi.S.toList A B :=
  (entails_cover fi h hpru hO hL hpsi h₁ h₂).trans
    ((elimN_entails_iff hL hAR hBR).trans (front_entailsS fi h hpru hO hL hpsi hA hB hAR hBR))

theorem self_unsat {A : Con} (hA : fi.psi A = none) (hAR : ∀ R ∈ Rs, σ R ≠ A) :
    Unsat E A ↔ DUnsatS σ Rs fi.S.toList A := by
  have hm := fun D (J : Interp F Con Rol D) => model_iff_of_cover (I := J) h₁ h₂
  refine Iff.trans ⟨fun hU D J hJ => hU D J ((hm D J).2 hJ), fun hU D J hJ => hU D J ((hm D J).1 hJ)⟩ ?_
  exact (elimN_unsat_iff hL hAR).trans (front_unsatS fi h hpru hO hL hpsi hA hAR)

theorem self_consistent : Consistent E ↔ DConsistentS σ Rs fi.S.toList := by
  have hm := fun D (J : Interp F Con Rol D) => model_iff_of_cover (I := J) h₁ h₂
  have hc : Consistent E ↔ Consistent (elimN σ O) := by
    constructor
    · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, J, hne, (hm D J).1 hJ⟩
    · rintro ⟨D, J, hne, hJ⟩; exact ⟨D, J, hne, (hm D J).2 hJ⟩
  exact hc.trans <| (elimN_consistent_iff hL).trans (front_consistentS fi h hpru hO hL hpsi)

end Source

end ContextCalculus.CBAlg.FrontSelfN
