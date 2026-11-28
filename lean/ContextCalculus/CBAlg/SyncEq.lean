import ContextCalculus.CBAlg.PosNomForest
import ContextCalculus.CBAlg.NVPosNomForest

/-!
# Individual terms in ordinary contexts; Eq on `f(x) ≈ o`; redirection

`PosNomForest` reduced the engine-side completeness for positive nominals to
`SyncOK`: wherever a candidate model places a Skolem successor `f_i(x)` in a
nominal `nom o`, its concept names are those of `o`.  This module extends the
context clause language by **individual terms** (the atoms the engine's Eq
rule produces when it rewrites `f_i(x)` to `o`) and models the rules that act
on them, and shows that these rules give a different property than `SyncOK`:

* `XA`: atoms of an ordinary context with individual terms: the Lean atoms
  `LA` over `x`, `y`, `f_i(x)`; ground concept atoms `B(o)`; role atoms
  `r(x, o)`, `r(o, x)`; and equalities `f_i(x) ≈ o`.
* `rwA ρ`: the Eq rewrite of every position `f_i(x)` with `ρ i = some o` to
  `o` (`f_i(x) ≻ o` in the engine's order, so Eq only rewrites this way).
* `EqDL8Cl`: closure of the extended clause set `SE u` of context `u` under
  Pred of DL8 (`nom o(f_i(x)) → f_i(x) ≈ o`, KM's `Pr` extension) composed
  with Eq on every clause of `u` (one Eq step per rewritten position, the
  equality resolved against the DL8 clause).
* `AgreeX J J0 V`: the extended valuation `V` agrees with the local model `J`
  on `LA` atoms and with the ground context's model `J0` on ground atoms; that
  `V` satisfies `SE u` is the obligation that r-Succ, r-Pred and Join meet
  in the paper (ground agreement, `GroundAgree`).

Results.

* **`redir_sat`**: under `EqDL8Cl` and ground agreement, the **redirected**
  valuation (every atom over a successor `f_i(x)` with `nom (ρ i)(f_i(x))`
  read at the individual `ρ i`) satisfies every clause of the context.  This
  is what the engine's rules give: the successor *is* the individual.
* **`nv_sync_not_derivable`**: a context closed under these rules, a
  candidate model, an extended valuation satisfying the extended clauses, and
  yet `SyncOK.ctx` fails (`→ B(f) ∨ C(f)` with `B(f)` chosen in the context,
  `C(o)` chosen in the ground context).  So `SyncOK` is **not** a consequence
  of the engine's rules: the completeness proof for positive nominals must
  build the model by redirection (successor = individual), not by
  synchronising a separate successor element with `o`.
* `nv_redir`: the same state meets every hypothesis of `redir_sat`.
-/

namespace ContextCalculus.CBAlg.SyncEq

open ContextCalculus.CBAlg ContextCalculus.PropRes

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- Atoms of an ordinary context with individual terms. -/
inductive XA (F Con Rol Ind : Type) where
  | l : LA F Con Rol → XA F Con Rol Ind
  | g : Con → Ind → XA F Con Rol Ind
  | ro : Rol → Ind → XA F Con Rol Ind
  | ri : Rol → Ind → XA F Con Rol Ind
  | e : F → Ind → XA F Con Rol Ind
deriving DecidableEq

/-- The Eq rewrite of the positions `f_i(x)` with `ρ i = some o` to `o`. -/
def rwA (ρ : F → Option Ind) : LA F Con Rol → XA F Con Rol Ind
  | .cn B (.f i) => match ρ i with | some o => .g B o | none => .l (.cn B (.f i))
  | .out R (.f i) => match ρ i with | some o => .ro R o | none => .l (.out R (.f i))
  | .inn R (.f i) => match ρ i with | some o => .ri R o | none => .l (.inn R (.f i))
  | a => .l a

/-- The successor index of an atom, if it is over some `f_i(x)`. -/
def fIdx : LA F Con Rol → Option F
  | .cn _ (.f i) => some i
  | .out _ (.f i) => some i
  | .inn _ (.f i) => some i
  | _ => none

/-- The DL8 bodies `nom o(f_i(x))` for the rewritten positions of an atom. -/
def dl8Body (nom : Ind → Con) (ρ : F → Option Ind) (a : LA F Con Rol) :
    Finset (XA F Con Rol Ind) :=
  match fIdx a with
  | some i => match ρ i with
    | some o => {.l (.cn (nom o) (.f i))}
    | none => ∅
  | none => ∅

/-- The clause the engine derives from `c` by Pred of DL8 and Eq at every
position rewritten by `ρ`: `⋀ nom (ρ i)(f_i(x)) ∧ ρ(body) → ρ(head)`. -/
def eqDL8 (nom : Ind → Con) (ρ : F → Option Ind) (c : PClause (LA F Con Rol)) :
    PClause (XA F Con Rol Ind) :=
  ⟨(c.neg ∪ c.pos).biUnion (dl8Body nom ρ) ∪ c.neg.image (rwA ρ), c.pos.image (rwA ρ)⟩

/-- Subsumption in an extended clause set. -/
def SubX (c : PClause (XA F Con Rol Ind)) (S : Finset (PClause (XA F Con Rol Ind))) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

/-- Closure of `SE` under Pred of DL8 composed with Eq, for the clauses `S`
of the context. -/
def EqDL8Cl (nom : Ind → Con) (S : Finset (PClause (LA F Con Rol)))
    (SE : Finset (PClause (XA F Con Rol Ind))) : Prop :=
  ∀ c ∈ S, ∀ ρ : F → Option Ind, SubX (eqDL8 nom ρ c) SE

/-- The extended valuation agrees with the local model on `LA` atoms and
with the ground context's model on ground concept atoms. -/
structure AgreeX (J : LA F Con Rol → Prop) (J0 : Ind → LA F Con Rol → Prop)
    (V : XA F Con Rol Ind → Prop) : Prop where
  loc : ∀ a, V (.l a) ↔ J a
  gnd : ∀ B o, V (.g B o) ↔ J0 o (.cx B)

/-- `ρ` redirects only successors that the local model places in the
nominal. -/
def RedirOK (nom : Ind → Con) (J : LA F Con Rol → Prop) (ρ : F → Option Ind) : Prop :=
  ∀ i o, ρ i = some o → J (.cn (nom o) (.f i))

theorem sat_of_subX {c : PClause (XA F Con Rol Ind)} {S : Finset (PClause (XA F Con Rol Ind))}
    {V : XA F Con Rol Ind → Prop} (hS : ∀ d ∈ S, d.sat V) (h : SubX c S) : c.sat V := by
  obtain ⟨d, hd, hn, hp⟩ := h
  intro hb
  obtain ⟨x, hx, hVx⟩ := hS d hd (fun b hb' => hb b (hn hb'))
  exact ⟨x, hp hx, hVx⟩

theorem dl8Body_true {nom : Ind → Con} {J : LA F Con Rol → Prop} {ρ : F → Option Ind}
    {V : XA F Con Rol Ind → Prop} (hV : ∀ a, V (.l a) ↔ J a) (hρ : RedirOK nom J ρ)
    (a : LA F Con Rol) : ∀ b ∈ dl8Body nom ρ a, V b := by
  intro b hb
  unfold dl8Body at hb
  split at hb
  · rename_i i _
    split at hb
    · rename_i o ho
      simp only [Finset.mem_singleton] at hb
      subst hb
      exact (hV _).2 (hρ i o ho)
    · simp at hb
  · simp at hb

/-- **Redirection.**  If the extended clause set of a context is closed
under DL8-Pred and Eq and the extended valuation satisfies it (ground
agreement), then the valuation that reads every redirected successor atom
at its individual satisfies every clause of the context. -/
theorem redir_sat {nom : Ind → Con} {S : Finset (PClause (LA F Con Rol))}
    {SE : Finset (PClause (XA F Con Rol Ind))} (hcl : EqDL8Cl nom S SE)
    {J : LA F Con Rol → Prop} {J0 : Ind → LA F Con Rol → Prop} {V : XA F Con Rol Ind → Prop}
    (hag : AgreeX J J0 V) (hV : ∀ d ∈ SE, d.sat V) {ρ : F → Option Ind}
    (hρ : RedirOK nom J ρ) : ∀ c ∈ S, c.sat (fun a => V (rwA ρ a)) := by
  classical
  intro c hc hbody
  obtain ⟨x, hx, hVx⟩ := sat_of_subX hV (hcl c hc ρ) (by
    intro b hb
    simp only [eqDL8, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hb
    rcases hb with ⟨a, -, hb⟩ | ⟨a, ha, rfl⟩
    · exact dl8Body_true hag.loc hρ a b hb
    · exact hbody a ha)
  simp only [eqDL8, Finset.mem_image] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a, ha, hVx⟩

/-- The redirected valuation reads a redirected concept atom at the
individual, and every atom not over a redirected successor locally. -/
theorem rwA_cn {ρ : F → Option Ind} {i : F} {o : Ind} (h : ρ i = some o) (B : Con) :
    (rwA ρ (.cn B (.f i)) : XA F Con Rol Ind) = .g B o := by
  simp [rwA, h]

theorem rwA_none {ρ : F → Option Ind} {a : LA F Con Rol}
    (h : ∀ i, fIdx a = some i → ρ i = none) : (rwA ρ a : XA F Con Rol Ind) = .l a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · rfl
  all_goals
    rcases t with _ | i
    · rfl
    · simp [rwA, h i rfl]

/-- With a redirected successor, the concept atoms that the context's clauses
force at the successor are forced at the individual. -/
theorem redir_conc {nom : Ind → Con} {S : Finset (PClause (LA F Con Rol))}
    {SE : Finset (PClause (XA F Con Rol Ind))} (hcl : EqDL8Cl nom S SE)
    {J : LA F Con Rol → Prop} {J0 : Ind → LA F Con Rol → Prop} {V : XA F Con Rol Ind → Prop}
    (hag : AgreeX J J0 V) (hV : ∀ d ∈ SE, d.sat V) {i : F} {o : Ind}
    (hn : J (.cn (nom o) (.f i))) {B : Con}
    (hB : ⟨∅, {.cn B (.f i)}⟩ ∈ S) : J0 o (.cx B) := by
  classical
  let ρ : F → Option Ind := fun j => if j = i then some o else none
  have hρ : RedirOK nom J ρ := by
    intro j o' h
    simp only [ρ] at h
    split at h
    · rename_i hj; subst hj; cases h; exact hn
    · cases h
  obtain ⟨x, hx, hVx⟩ := redir_sat hcl hag hV hρ _ hB (by simp)
  simp only [Finset.mem_singleton] at hx
  subst hx
  have : rwA ρ (.cn B (.f i)) = (.g B o : XA F Con Rol Ind) := rwA_cn (by simp [ρ]) B
  rw [this] at hVx
  exact (hag.gnd B o).1 hVx


/-! ## Ground agreement from residues in the ground context -/

section Residue

open Ground

/-- The ground head atoms of an extended clause, as a body-free ground
clause of the ground context. -/
def gHead (c : PClause (XA F Con Rol Ind)) : GC F Con Rol Ind :=
  ⟨∅, c.pos.biUnion fun a => match a with
    | .g B o => {GA.c B (.i o)}
    | _ => ∅⟩

/-- An extended valuation with the ground concept atoms read in the ground
context's candidate model. -/
def ovr (V0 : XA F Con Rol Ind → Prop) (G : GA F Con Rol Ind → Prop) :
    XA F Con Rol Ind → Prop
  | .g B o => G (.c B (.i o))
  | a => V0 a

/-- **Ground agreement from residues.**  If the bodies of the extended
clauses are free of ground atoms and every extended clause either has a true
non-ground head atom under `V0` (when its body holds) or has its ground head
in the ground context, then `V0` with the ground atoms read in the ground
context's candidate model satisfies every extended clause.  The residue
condition is what the paper's r-Succ (hypotheses `A → A` from realised
contexts) and r-Pred must establish; it is not discharged here. -/
theorem agree_of_residue {Ctx : Type} {g : GState F Con Rol Ind Ctx}
    {ordG : GA F Con Rol Ind → GA F Con Rol Ind → Prop} {rkG : GA F Con Rol Ind → ℕ}
    (hsh : ShapeGr g ordG rkG) {SE : Finset (PClause (XA F Con Rol Ind))}
    {V0 : XA F Con Rol Ind → Prop}
    (hbody : ∀ c ∈ SE, ∀ a ∈ c.neg, ∀ B o, a ≠ .g B o)
    (hres : ∀ c ∈ SE, (∀ a ∈ c.neg, V0 a) →
      (∃ a ∈ c.pos, (∀ B o, a ≠ .g B o) ∧ V0 a) ∨ SubG (gHead c) g.S) :
    ∀ c ∈ SE, c.sat (ovr V0 (Jr g rkG)) := by
  classical
  intro c hc hb
  have hb0 : ∀ a ∈ c.neg, V0 a := by
    intro a ha
    have := hb a ha
    rcases a with a | ⟨B, o⟩ | ⟨R, o⟩ | ⟨R, o⟩ | ⟨i, o⟩
    · exact this
    · exact absurd rfl (hbody c hc _ ha B o)
    all_goals exact this
  rcases hres c hc hb0 with ⟨a, ha, hng, hVa⟩ | hsub
  · refine ⟨a, ha, ?_⟩
    rcases a with a | ⟨B, o⟩ | ⟨R, o⟩ | ⟨R, o⟩ | ⟨i, o⟩
    · exact hVa
    · exact absurd rfl (hng B o)
    all_goals exact hVa
  · obtain ⟨d, hd, hdn, hdp⟩ := hsub
    obtain ⟨x, hx, hJx⟩ := jr_sat hsh d hd (by
      intro b hb'; have := hdn hb'; simp [gHead] at this)
    have hx' := hdp hx
    simp only [gHead, Finset.mem_biUnion] at hx'
    obtain ⟨a, ha, hxa⟩ := hx'
    rcases a with a | ⟨B, o⟩ | ⟨R, o⟩ | ⟨R, o⟩ | ⟨i, o⟩
    all_goals simp at hxa
    subst hxa
    exact ⟨.g B o, ha, hJx⟩

end Residue

/-! ## `SyncOK` is not a consequence of the rules -/

section NV

/-- Concept names: `0` the nominal name of individual `()`, `1 = B`, `2 = C`. -/
abbrev CN3 := Fin 3

abbrev LAn := LA Unit CN3 Unit
abbrev XAn := XA Unit CN3 Unit Unit

/-- One context `()`: the successor is in the nominal, and `→ B(f) ∨ C(f)`. -/
abbrev cNom : PClause LAn := ⟨∅, {.cn 0 (.f ())}⟩
abbrev cBC : PClause LAn := ⟨∅, {.cn 1 (.f ()), .cn 2 (.f ())}⟩

abbrev stN : CState Unit CN3 Unit Unit := ⟨fun _ => {cNom, cBC}, fun _ _ => none, fun _ => ∅⟩

/-- `C(f) ≺ B(f)`: the context chooses `B(f)`. -/
abbrev ordN : Unit → LAn → LAn → Prop := fun _ a b => a = .cn 2 (.f ()) ∧ b = .cn 1 (.f ())

/-- The context's model: the successor is in the nominal and in `B`. -/
def JN : LAn → Prop := fun a => a = .cn 0 (.f ()) ∨ a = .cn 1 (.f ())

/-- The ground context's model: `o` is in its nominal and in `C`, not in `B`. -/
def J0N : Unit → LAn → Prop := fun _ a => a = .cx 0 ∨ a = .cx 2

/-- The extended clauses: the context's clauses, and their Eq/DL8 images. -/
def SEN : Finset (PClause XAn) :=
  {⟨∅, {.l (.cn 0 (.f ()))}⟩, ⟨∅, {.l (.cn 1 (.f ())), .l (.cn 2 (.f ()))}⟩,
   ⟨{.l (.cn 0 (.f ()))}, {.g 0 ()}⟩, ⟨{.l (.cn 0 (.f ()))}, {.g 1 (), .g 2 ()}⟩}

/-- The extended valuation. -/
def VN : XAn → Prop
  | .l a => JN a
  | .g B _ => B = 0 ∨ B = 2
  | _ => False

theorem eqDL8Cl_N : EqDL8Cl (fun _ : Unit => (0 : CN3)) (stN.S ()) SEN := by
  intro c hc ρ
  cases h : ρ () with
  | none =>
    have hr : ∀ a : LAn, (rwA ρ a : XAn) = .l a := fun a =>
      rwA_none (fun i _ => by cases i; exact h)
    have hd : ∀ a : LAn, dl8Body (fun _ : Unit => (0 : CN3)) ρ a = (∅ : Finset XAn) := by
      intro a; unfold dl8Body; split
      · rename_i i _; cases i; simp [h]
      · rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨∅, {.l (.cn 0 (.f ()))}⟩, by simp [SEN], by simp [eqDL8, hd, hr]⟩
    · exact ⟨⟨∅, {.l (.cn 1 (.f ())), .l (.cn 2 (.f ()))}⟩, by simp [SEN], by
        simp [eqDL8, hd, hr]⟩
  | some o =>
    cases o
    have hr : ∀ B : CN3, (rwA ρ (.cn B (.f ())) : XAn) = .g B () := fun B => rwA_cn h B
    have hd : ∀ B : CN3, dl8Body (fun _ : Unit => (0 : CN3)) ρ (LA.cn (Rol := Unit) B (.f ())) =
        {(.l (.cn 0 (.f ())) : XAn)} := by
      intro B; simp [dl8Body, fIdx, h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · refine ⟨⟨{.l (.cn 0 (.f ()))}, {.g 0 ()}⟩, by simp [SEN], ?_, ?_⟩
      · simp [eqDL8, hd]
      · simp [eqDL8, hr]
    · refine ⟨⟨{.l (.cn 0 (.f ()))}, {.g 1 (), .g 2 ()}⟩, by simp [SEN], ?_, ?_⟩
      · intro b hb; simp at hb; subst hb; simp [eqDL8, hd]
      · intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        simp only [eqDL8, Finset.image_insert, Finset.image_singleton, hr,
          Finset.mem_insert, Finset.mem_singleton]
        exact hb

theorem agree_N : AgreeX JN J0N VN where
  loc _ := Iff.rfl
  gnd B _ := by simp [VN, J0N]

theorem sat_N : ∀ d ∈ SEN, d.sat VN := by
  intro d hd
  simp only [SEN, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · intro _; exact ⟨.l (.cn 0 (.f ())), by simp, Or.inl rfl⟩
  · intro _; exact ⟨.l (.cn 1 (.f ())), by simp, Or.inr rfl⟩
  · intro _; exact ⟨.g 0 (), by simp, Or.inl rfl⟩
  · intro _; exact ⟨.g 2 (), by simp, Or.inr rfl⟩

theorem good_N : Good (st := stN) (ord := ordN) () JN := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · intro _; exact ⟨.cn 0 (.f ()), by simp, Or.inl rfl⟩
    · intro _; exact ⟨.cn 1 (.f ()), by simp, Or.inr rfl⟩
  · intro a ha
    rcases ha with rfl | rfl
    · refine ⟨cNom, by simp, ⟨by simp, fun b hb h => ?_⟩, by simp, ?_⟩
      · exact absurd h.1 (by simp)
      · intro b hb hne; simp at hb; exact absurd hb hne
    · refine ⟨cBC, by simp, ⟨by simp, fun b hb h => ?_⟩, by simp, ?_⟩
      · exact absurd h.1 (by simp)
      · intro b hb hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact absurd rfl hne
        · simp [JN]

/-- **`SyncOK.ctx` does not follow from the rules.**  The context is closed
under DL8-Pred and Eq, its candidate model is `Good`, the extended valuation
agrees with it and with the ground model and satisfies every extended
clause, yet the successor in the nominal has name `B` and `o` does not. -/
theorem nv_sync_not_derivable :
    EqDL8Cl (fun _ : Unit => (0 : CN3)) (stN.S ()) SEN ∧ AgreeX JN J0N VN ∧
      (∀ d ∈ SEN, d.sat VN) ∧ Good (st := stN) (ord := ordN) () JN ∧
      ¬ (∀ o ∈ [()], ∀ u, (fun _ : Unit => True) u → ∀ J,
          Good (st := stN) (ord := ordN) u J → ∀ i, J (.cn ((fun _ : Unit => (0 : CN3)) o) (.f i)) →
          ∀ B, J (.cn B (.f i)) ↔ J0N o (.cx B)) := by
  refine ⟨eqDL8Cl_N, agree_N, sat_N, good_N, fun h => ?_⟩
  have := (h () (by simp) () trivial JN good_N () (Or.inl rfl) 1).1 (Or.inr rfl)
  simp [J0N] at this

/-- The same state meets every hypothesis of `redir_sat`, and the redirected
valuation (the successor read at `o`) satisfies the context's clauses with
`C`, not `B`, at the successor. -/
theorem nv_redir :
    (∀ c ∈ stN.S (), c.sat (fun a => VN (rwA (fun _ : Unit => some ()) a))) ∧
      VN (rwA (fun _ : Unit => some ()) (.cn 2 (.f ()))) ∧
      ¬ VN (rwA (fun _ : Unit => some ()) (.cn 1 (.f ()))) := by
  refine ⟨redir_sat eqDL8Cl_N agree_N sat_N (fun _ _ _ => Or.inl rfl), ?_, ?_⟩
  · simp [rwA, VN]
  · simp [rwA, VN]


/-- `redir_conc` applies: the unit `→ 0(f)` forces the nominal name at `o`. -/
theorem nv_redir_conc : J0N () (.cx 0) :=
  redir_conc (B := 0) eqDL8Cl_N agree_N sat_N (i := ()) (o := ()) (Or.inl rfl) (by simp)

/-- `agree_of_residue` applies: the closed ground state of `NVPosNomForest`
(facts `0(o₀)`, `0(o₁)`) holds the residue `→ 0(o₀)` of the extended clause
`→ 0(o₀)` of a context. -/
theorem nv_agree_residue :
    ∀ c ∈ ({⟨∅, {.g 0 0}⟩} : Finset (PClause (XA Unit (Fin 2) Unit (Fin 2)))),
      c.sat (ovr (fun _ => False) (Ground.Jr (NVPosNomForest.gst false) NVPosNomForest.rkG)) := by
  refine agree_of_residue NVPosNomForest.shapeGr (by simp) ?_
  intro c hc _
  simp only [Finset.mem_singleton] at hc
  subst hc
  refine Or.inr ⟨Ground.unitG (.c 0 (.i 0)), by simp, by simp [gHead, Ground.unitG], ?_⟩
  simp [gHead, Ground.unitG]

end NV

end ContextCalculus.CBAlg.SyncEq
