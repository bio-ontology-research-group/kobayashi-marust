import ContextCalculus.CBAlg.FrontRIA

/-!
# KM's automaton builder (`build` in `regular_role_automaton_clauses`): both language conditions

`bld` is a transcription of the Rust `build` (engine/src/frontend/preprocess.rs,
`regular_role_automaton_clauses` as of commit 67d76343, unfolding
told-equivalent roles together; the engine now runs this builder over
representatives with singleton classes and fails closed on a cut, see
`FrontRIARep`): a call for role `ρ` between states `fr` and `to` takes two
fresh states `a`, `b`, adds `fr → a`, `b → to` (ε) and the move `a -ρ-> b`;
if `ρ` is on the unfolding stack it stops there; otherwise it pushes the
class `cls ρ` of roles told-equivalent to `ρ`, unfolds every non-simple told
sub-role of a member that is not a member between `a` and `b`, every chain
`r ∘ s ⊑ m` into a member (`r` a member: `s` looped at `b`; `s` a member: `r`
looped at `a`; else `r` from `a` to a fresh `mid` and `s` from `mid` to `b`),
and adds `b → a` when a member is transitive or a chain of two members ends
in a member.  `BCfg` holds these inputs at the level of the class (`subs ρ`,
`chains ρ` with member positions written `ρ`, `trans ρ`).  The Rust function
recurses on the stack; `bld` takes fuel (enough fuel never runs out; running
out only drops edges).

* `bld_sound`, `km_ria_sound`: if every listed sub-role, chain and loop is
  backed by the RBox (`CfgOK`), every word the automaton for `R` accepts
  from `0` to `1` is a word of `R` — for **every** RBox, regular or not, and
  any fuel; so the `__ria__` markers add no wrong answer
  (`ria_marker_sound`).  The proof assigns to every state the words that may
  have been read on arrival (`Respects`) and checks each edge.
* `bld_comp`, `bld_moves`, `km_ria_lang`: if the configuration lists
  everything the RBox has (`CfgComp`) and the unfolding order between
  classes has a rank (no cycle through non-simple roles other than told
  equivalence; this holds for the regular hierarchies KM admits), the
  automaton accepts every word of `R` and every move reads every word of its
  role between its states: the two conditions `AdmR` asks of a consumer and
  of a marker move.
* `bld_t1`, `nv_bld_sound`, `nv_km_ria_lang`: for probe `t1` the builder
  produces exactly the automaton `NonVacuity.rA` (copied from `km ofn`) and
  meets all three conditions.
-/

namespace ContextCalculus.CBAlg.FrontRIA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.CBAlg FrontTrans

variable {Rol : Type} [DecidableEq Rol]

/-- The automaton under construction (Rust `Nfa`). -/
structure Nfa (Rol : Type) where
  states : ℕ
  moves : List (ℕ × Rol × ℕ)
  eps : List (ℕ × ℕ)

/-- The builder's inputs: (non-simple) told sub-roles, chains into a role,
transitivity. -/
structure BCfg (Rol : Type) where
  cls : Rol → List Rol
  subs : Rol → List Rol
  chains : Rol → List (Rol × Rol)
  trans : Rol → Bool

def Nfa.aut (N : Nfa Rol) : Aut Rol := ⟨N.moves, N.eps⟩

/-- Rust `build` (with fuel). -/
def bld (C : BCfg Rol) : ℕ → List Rol → Rol → ℕ → ℕ → Nfa Rol → Nfa Rol
  | 0, _, _, _, _, N => N
  | n + 1, st, ρ, fr, tgt, N =>
    let a := N.states
    let b := N.states + 1
    let N₁ : Nfa Rol := ⟨N.states + 2, N.moves ++ [(a, ρ, b)], N.eps ++ [(fr, a), (b, tgt)]⟩
    if ρ ∈ st then N₁ else
    let st' := C.cls ρ ++ st
    let N₂ := (C.subs ρ).foldl (fun M S => bld C n st' S a b M) N₁
    let N₃ := (C.chains ρ).foldl (fun M rs =>
      if rs.1 = ρ ∧ rs.2 = ρ then M
      else if rs.1 = ρ then bld C n st' rs.2 b b M
      else if rs.2 = ρ then bld C n st' rs.1 a a M
      else bld C n st' rs.2 M.states b
        (bld C n st' rs.1 a M.states ⟨M.states + 1, M.moves, M.eps⟩)) N₂
    if C.trans ρ then ⟨N₃.states, N₃.moves, N₃.eps ++ [(b, a)]⟩ else N₃

/-- KM's automaton for `R`: start `0`, final `1`. -/
def kmAut (C : BCfg Rol) (n : ℕ) (R : Rol) : Aut Rol := (bld C n [] R 0 1 ⟨2, [], []⟩).aut

variable {Rb : RBox Rol}

theorem gen_of_subR {U S : Rol} (h : SubR Rb U S) : Gen Rb S [U] := by
  induction h with
  | refl => exact Gen.base U
  | tail _ hbc ih => exact Gen.sub hbc ih

/-- Every edge endpoint is a state. -/
def NWF (N : Nfa Rol) : Prop :=
  (∀ m ∈ N.moves, m.1 < N.states ∧ m.2.2 < N.states) ∧ ∀ e ∈ N.eps, e.1 < N.states ∧ e.2 < N.states

/-- `φ q` is a set of words that may have been read on arrival at `q`;
every edge respects it. -/
def Respects (Rb : RBox Rol) (N : Nfa Rol) (φ : ℕ → List Rol → Prop) : Prop :=
  (∀ m ∈ N.moves, ∀ u U, φ m.1 u → SubR Rb U m.2.1 → φ m.2.2 (u ++ [U])) ∧
    ∀ e ∈ N.eps, ∀ u, φ e.1 u → φ e.2 u

theorem respects_run {N : Nfa Rol} {φ : ℕ → List Rol → Prop} (hR : Respects Rb N φ)
    {p q : ℕ} {w : List Rol} (h : AccW Rb N.aut p w q) : ∀ u, φ p u → φ q (u ++ w) := by
  induction h with
  | nil => intro u hu; simpa using hu
  | eps he _ ih => exact fun u hu => ih u (hR.2 _ he u hu)
  | move hm hU _ ih =>
    intro u hu
    have := ih _ (hR.1 _ hm u _ hu hU)
    simpa using this

/-- The precondition of a call for `ρ` from `fr` to `tgt`. -/
def Pre (Rb : RBox Rol) (ρ : Rol) (fr tgt : ℕ) (N : Nfa Rol) (φ : ℕ → List Rol → Prop) : Prop :=
  fr < N.states ∧ tgt < N.states ∧ ∀ u v, φ fr u → Gen Rb ρ v → φ tgt (u ++ v)

/-- Configuration read off the RBox. -/
structure CfgOK (Rb : RBox Rol) (C : BCfg Rol) : Prop where
  sub : ∀ ρ S, S ∈ C.subs ρ → ∀ w, Gen Rb S w → Gen Rb ρ w
  chain : ∀ ρ r s, (r, s) ∈ C.chains ρ → ∀ w₁ w₂, Gen Rb r w₁ → Gen Rb s w₂ → Gen Rb ρ (w₁ ++ w₂)
  trans : ∀ ρ, C.trans ρ = true → ∀ w₁ w₂, Gen Rb ρ w₁ → Gen Rb ρ w₂ → Gen Rb ρ (w₁ ++ w₂)

/-- Fold of calls that each keep the invariant, given that the preconditions
depend only on the invariant below a bound `k`. -/
theorem fold_ok {α : Type} (L : List α) (g : α → Nfa Rol → Nfa Rol) (k : ℕ)
    (ψ : ℕ → List Rol → Prop)
    (hg : ∀ x ∈ L, ∀ N φ, NWF N → k ≤ N.states → Respects Rb N φ → (∀ q < k, φ q = ψ q) →
      ∃ φ', (∀ q < N.states, φ' q = φ q) ∧ Respects Rb (g x N) φ' ∧ NWF (g x N) ∧
        N.states ≤ (g x N).states) :
    ∀ N φ, NWF N → k ≤ N.states → Respects Rb N φ → (∀ q < k, φ q = ψ q) →
      ∃ φ', (∀ q < N.states, φ' q = φ q) ∧ Respects Rb (L.foldl (fun M x => g x M) N) φ' ∧
        NWF (L.foldl (fun M x => g x M) N) ∧ N.states ≤ (L.foldl (fun M x => g x M) N).states := by
  induction L with
  | nil => intro N φ hN _ hR _; exact ⟨φ, fun _ _ => rfl, hR, hN, le_rfl⟩
  | cons x L ih =>
    intro N φ hN hk hR hψ
    obtain ⟨φ₁, h₁, hR₁, hN₁, hs₁⟩ := hg x (by simp) N φ hN hk hR hψ
    obtain ⟨φ₂, h₂, hR₂, hN₂, hs₂⟩ := ih (fun y hy => hg y (by simp [hy])) (g x N) φ₁ hN₁
      (le_trans hk hs₁) hR₁ (fun q hq => by rw [h₁ q (lt_of_lt_of_le hq hk)]; exact hψ q hq)
    exact ⟨φ₂, fun q hq => by rw [h₂ q (lt_of_lt_of_le hq hs₁), h₁ q hq], hR₂, hN₂, le_trans hs₁ hs₂⟩

/-- Adding edges whose ends respect the invariant. -/
theorem respects_add {N : Nfa Rol} {φ : ℕ → List Rol → Prop} (hR : Respects Rb N φ)
    {ms : List (ℕ × Rol × ℕ)} {es : List (ℕ × ℕ)}
    (hms : ∀ m ∈ ms, ∀ u U, φ m.1 u → SubR Rb U m.2.1 → φ m.2.2 (u ++ [U]))
    (hes : ∀ e ∈ es, ∀ u, φ e.1 u → φ e.2 u) (k : ℕ) :
    Respects Rb ⟨k, N.moves ++ ms, N.eps ++ es⟩ φ := by
  refine ⟨fun m hm => ?_, fun e he => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact hR.1 m hm
    · exact hms m hm
  · rcases List.mem_append.1 he with he | he
    · exact hR.2 e he
    · exact hes e he

/-- Agreement below the old bound keeps old edges respected. -/
theorem respects_congr {N : Nfa Rol} {φ φ' : ℕ → List Rol → Prop} (hR : Respects Rb N φ)
    (hN : NWF N) (h : ∀ q < N.states, φ' q = φ q) : Respects Rb N φ' := by
  refine ⟨fun m hm u U hu hU => ?_, fun e he u hu => ?_⟩
  · rw [h _ (hN.1 m hm).2]; rw [h _ (hN.1 m hm).1] at hu; exact hR.1 m hm u U hu hU
  · rw [h _ (hN.2 e he).2]; rw [h _ (hN.2 e he).1] at hu; exact hR.2 e he u hu

/-- **One call keeps the invariant.** -/
theorem bld_ok {C : BCfg Rol} (hC : CfgOK Rb C) :
    ∀ n st ρ fr tgt N φ, NWF N → Respects Rb N φ → Pre Rb ρ fr tgt N φ →
      ∃ φ', (∀ q < N.states, φ' q = φ q) ∧ Respects Rb (bld C n st ρ fr tgt N) φ' ∧
        NWF (bld C n st ρ fr tgt N) ∧ N.states ≤ (bld C n st ρ fr tgt N).states := by
  intro n
  induction n with
  | zero => intro st ρ fr tgt N φ hN hR _; exact ⟨φ, fun _ _ => rfl, hR, hN, le_rfl⟩
  | succ n ih =>
    intro st ρ fr tgt N φ hN hR ⟨hfr, hto, hpre⟩
    set a := N.states
    set b := N.states + 1
    let Φa : List Rol → Prop := fun u => ∀ v, Gen Rb ρ v → φ tgt (u ++ v)
    let Φb : List Rol → Prop := fun u => ∃ u₀ v, Φa u₀ ∧ Gen Rb ρ v ∧ u = u₀ ++ v
    let φ₁ : ℕ → List Rol → Prop := fun q => if q = a then Φa else if q = b then Φb else φ q
    have h1a : φ₁ a = Φa := by simp [φ₁]
    have h1b : φ₁ b = Φb := by simp [φ₁, b, a]
    have h1o : ∀ q < N.states, φ₁ q = φ q := fun q hq => by
      simp only [φ₁]; rw [if_neg (by omega), if_neg (by omega)]
    let N₁ : Nfa Rol := ⟨N.states + 2, N.moves ++ [(a, ρ, b)], N.eps ++ [(fr, a), (b, tgt)]⟩
    have hN₁ : NWF N₁ := by
      refine ⟨fun m hm => ?_, fun e he => ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · have := hN.1 m hm; exact ⟨by simp [N₁]; omega, by simp [N₁]; omega⟩
        · simp at hm; subst hm; simp [N₁, a, b]
      · rcases List.mem_append.1 he with he | he
        · have := hN.2 e he; exact ⟨by simp [N₁]; omega, by simp [N₁]; omega⟩
        · simp at he; rcases he with rfl | rfl <;> simp [N₁, a, b] <;> omega
    have hR₁ : Respects Rb N₁ φ₁ := by
      refine respects_add (respects_congr hR hN h1o) ?_ ?_ _
      · intro m hm u U hu hU
        simp at hm; subst hm
        simp only at hu hU ⊢
        rw [h1a] at hu; rw [h1b]
        exact ⟨u, [U], hu, gen_of_subR hU, rfl⟩
      · intro e he u hu
        simp at he
        rcases he with rfl | rfl
        · simp only at hu ⊢; rw [h1o _ hfr] at hu; rw [h1a]
          exact fun v hv => hpre u v hu hv
        · simp only at hu ⊢; rw [h1b] at hu; rw [h1o _ hto]
          obtain ⟨u₀, v, hu₀, hv, rfl⟩ := hu
          exact hu₀ v hv
    have hs₁ : N.states ≤ N₁.states := by simp [N₁]
    have hext : ∀ ψ : ℕ → List Rol → Prop, (∀ q < N₁.states, ψ q = φ₁ q) → ∀ q < N.states, ψ q = φ q :=
      fun ψ h q hq => by rw [h q (by simp [N₁]; omega), h1o q hq]
    simp only [bld]
    by_cases hst : ρ ∈ st
    · rw [if_pos hst]; exact ⟨φ₁, h1o, hR₁, hN₁, hs₁⟩
    rw [if_neg hst]
    -- the invariant at `a` and `b` after the first step
    have hka : a < N₁.states := by simp [N₁, a]
    have hkb : b < N₁.states := by simp [N₁, a, b]
    -- sub-role unfoldings
    obtain ⟨φ₂, h₂, hR₂, hN₂, hs₂⟩ := fold_ok (Rb := Rb) (C.subs ρ)
      (fun S M => bld C n (C.cls ρ ++ st) S a b M) N₁.states φ₁ (by
        intro S hS M ψ hM hk hRM hψ
        refine ih (C.cls ρ ++ st) S a b M ψ hM hRM ⟨by omega, by omega, ?_⟩
        intro u v hu hv
        rw [hψ a hka, h1a] at hu; rw [hψ b hkb, h1b]
        exact ⟨u, v, hu, hC.sub ρ S hS v hv, rfl⟩) N₁ φ₁ hN₁ le_rfl hR₁ (fun _ _ => rfl)
    -- chains
    obtain ⟨φ₃, h₃, hR₃, hN₃, hs₃⟩ := fold_ok (Rb := Rb) (C.chains ρ)
      (fun rs M => if rs.1 = ρ ∧ rs.2 = ρ then M
        else if rs.1 = ρ then bld C n (C.cls ρ ++ st) rs.2 b b M
        else if rs.2 = ρ then bld C n (C.cls ρ ++ st) rs.1 a a M
        else bld C n (C.cls ρ ++ st) rs.2 M.states b
          (bld C n (C.cls ρ ++ st) rs.1 a M.states ⟨M.states + 1, M.moves, M.eps⟩)) N₁.states φ₁ (by
        intro rs hrs M ψ hM hk hRM hψ
        have hch := hC.chain ρ rs.1 rs.2 hrs
        have hψa : ψ a = Φa := by rw [hψ a hka, h1a]
        have hψb : ψ b = Φb := by rw [hψ b hkb, h1b]
        by_cases c1 : rs.1 = ρ ∧ rs.2 = ρ
        · simp only [if_pos c1]; exact ⟨ψ, fun _ _ => rfl, hRM, hM, le_rfl⟩
        simp only [if_neg c1]
        by_cases c2 : rs.1 = ρ
        · simp only [if_pos c2]
          refine ih (C.cls ρ ++ st) rs.2 b b M ψ hM hRM ⟨by omega, by omega, ?_⟩
          intro u v hu hv
          rw [hψb] at hu ⊢
          obtain ⟨u₀, v₀, hu₀, hv₀, rfl⟩ := hu
          refine ⟨u₀, v₀ ++ v, hu₀, ?_, by simp⟩
          have := hch _ _ (c2 ▸ hv₀ : Gen Rb rs.1 v₀) hv
          exact this
        simp only [if_neg c2]
        by_cases c3 : rs.2 = ρ
        · simp only [if_pos c3]
          refine ih (C.cls ρ ++ st) rs.1 a a M ψ hM hRM ⟨by omega, by omega, ?_⟩
          intro u v hu hv
          rw [hψa] at hu ⊢
          intro v' hv'
          have := hu (v ++ v') (hch _ _ hv (c3 ▸ hv' : Gen Rb rs.2 v'))
          simpa using this
        simp only [if_neg c3]
        -- a fresh middle state
        generalize hM'def : (⟨M.states + 1, M.moves, M.eps⟩ : Nfa Rol) = M'
        have hMs : M'.states = M.states + 1 := by rw [← hM'def]
        let Φm : List Rol → Prop := fun u => ∀ v, Gen Rb rs.2 v → Φb (u ++ v)
        let ψm : ℕ → List Rol → Prop := fun q => if q = M.states then Φm else ψ q
        have hmo : ∀ q < M.states, ψm q = ψ q := fun q hq => by simp only [ψm]; rw [if_neg (by omega)]
        have hM' : NWF M' := by
          subst hM'def
          exact ⟨fun m hm => by have := hM.1 m hm; simp only; omega,
            fun e he => by have := hM.2 e he; simp only; omega⟩
        have hRM' : Respects Rb M' ψm := by
          have h0 := respects_congr hRM hM hmo
          rw [← hM'def]; exact h0
        have pre4 : ∀ u v, ψm a u → Gen Rb rs.1 v → ψm M.states (u ++ v) := by
          intro u v hu hv
          rw [hmo a (by omega), hψa] at hu
          simp only [ψm, if_pos rfl]
          intro v' hv'
          exact ⟨u, v ++ v', hu, hch _ _ hv hv', by simp⟩
        obtain ⟨φ₄, h₄, hR₄, hN₄, hs₄⟩ := ih (C.cls ρ ++ st) rs.1 a M.states M' ψm hM' hRM'
          ⟨by omega, by omega, pre4⟩
        have pre5 : ∀ u v, φ₄ M.states u → Gen Rb rs.2 v → φ₄ b (u ++ v) := by
          intro u v hu hv
          rw [h₄ M.states (by omega)] at hu
          rw [h₄ b (by omega), hmo b (by omega), hψb]
          simp only [ψm, if_pos rfl] at hu
          exact hu v hv
        obtain ⟨φ₅, h₅, hR₅, hN₅, hs₅⟩ := ih (C.cls ρ ++ st) rs.2 M.states b _ φ₄ hN₄ hR₄
          ⟨by omega, by omega, pre5⟩
        refine ⟨φ₅, fun q hq => ?_, hR₅, hN₅, by omega⟩
        rw [h₅ q (by omega), h₄ q (by omega), hmo q hq])
      _ φ₂ hN₂ (by omega) hR₂ (fun q hq => h₂ q hq)
    -- transitivity
    set N₃ := (C.chains ρ).foldl _ ((C.subs ρ).foldl (fun M S => bld C n (C.cls ρ ++ st) S a b M) N₁)
    have hall : ∀ q < N.states, φ₃ q = φ q := fun q hq => by
      rw [h₃ q (by omega), h₂ q (by simp [N₁]; omega), h1o q hq]
    have h3a : φ₃ a = Φa := by rw [h₃ a (by omega), h₂ a hka, h1a]
    have h3b : φ₃ b = Φb := by rw [h₃ b (by omega), h₂ b hkb, h1b]
    by_cases htr : C.trans ρ = true
    · simp only [htr, if_true]
      refine ⟨φ₃, hall, ?_, ?_, show N.states ≤ N₃.states by omega⟩
      · refine ⟨fun m hm => hR₃.1 m hm, fun e he => ?_⟩
        rcases List.mem_append.1 he with he | he
        · exact hR₃.2 e he
        · simp at he; subst he
          intro u hu
          simp only at hu ⊢
          rw [h3b] at hu; rw [h3a]
          obtain ⟨u₀, v, hu₀, hv, rfl⟩ := hu
          intro v' hv'
          have := hu₀ (v ++ v') (hC.trans ρ htr _ _ hv hv')
          simpa using this
      · refine ⟨fun m hm => hN₃.1 m hm, fun e he => ?_⟩
        rcases List.mem_append.1 he with he | he
        · exact hN₃.2 e he
        · simp at he; subst he; exact ⟨show b < N₃.states by omega, show a < N₃.states by omega⟩
    · simp only [htr, Bool.false_eq_true, if_false]
      exact ⟨φ₃, hall, hR₃, hN₃, by omega⟩
/-- **KM's automaton accepts only words of its role**, for every RBox the
configuration is read off and any fuel. -/
theorem bld_sound {C : BCfg Rol} (hC : CfgOK Rb C) (n : ℕ) (R : Rol) :
    ∀ w, AccW Rb (kmAut C n R) 0 w 1 → Gen Rb R w := by
  intro w hw
  let φ₀ : ℕ → List Rol → Prop := fun q u => if q = 0 then u = [] else if q = 1 then Gen Rb R u else False
  have hN₀ : NWF (⟨2, [], []⟩ : Nfa Rol) := ⟨by simp, by simp⟩
  have hR₀ : Respects Rb ⟨2, [], []⟩ φ₀ := ⟨by simp, by simp⟩
  obtain ⟨φ', h', hR', -, -⟩ := bld_ok hC n [] R 0 1 _ φ₀ hN₀ hR₀
    ⟨by simp, by simp, fun u v hu hv => by
      simp only [φ₀, if_pos rfl] at hu; subst hu; simpa [φ₀] using hv⟩
  have := respects_run hR' hw [] (by rw [h' 0 (by simp)]; simp [φ₀])
  rw [h' 1 (by simp)] at this
  simpa [φ₀] using this

/-- **The `__ria__` markers KM emits add no wrong answer, for every RBox**:
in every model of the RBox and of the consumer `Γ(x) ∧ R(x,y) ∧ ⋀C(y) →
Δ(x)`, reading each marker as "some accepting run along a path to a point
with `⋀C`" makes every marker clause of KM's automaton true and changes no
other concept (`ria_marker_sound` with `bld_sound`). -/
theorem km_ria_sound {F Con D : Type} [DecidableEq Con] {I : Interp F Con Rol D}
    {Gs Cs Ds : List Con} {R : Rol} {C : BCfg Rol} (hC : CfgOK Rb C) (n : ℕ) {mk : ℕ → Con}
    (hmk : Function.Injective mk) (hfresh : ∀ q, mk q ∉ Gs ∧ mk q ∉ Cs ∧ mk q ∉ Ds)
    (hR : RModel I Rb)
    (hc : ∀ d e, (∀ G ∈ Gs, I.conc G d) → I.role R d e → (∀ C ∈ Cs, I.conc C e) →
      ∃ B ∈ Ds, I.conc B d) :
    (∀ B, (∀ q, mk q ≠ B) → (updR I mk (mset I Rb (kmAut C n R) Cs)).conc B = I.conc B) ∧
    Model (updR I mk (mset I Rb (kmAut C n R) Cs))
      ((⟨onX Cs, [.cx (mk 1)]⟩ : OClause F Con Rol) :: markerMv (kmAut C n R) mk ++
        [⟨onX Gs ++ [.cx (mk 0)], onX Ds⟩]) :=
  ria_marker_sound hmk hfresh hR (bld_sound hC n R) hc

/-! ## Completeness for RBoxes whose unfolding never meets the stack -/

/-- `N'` has every edge of `N`. -/
def Ext (N N' : Nfa Rol) : Prop := (∀ m ∈ N.moves, m ∈ N'.moves) ∧ ∀ e ∈ N.eps, e ∈ N'.eps

theorem ext_refl (N : Nfa Rol) : Ext N N := ⟨fun _ h => h, fun _ h => h⟩

theorem ext_trans {N₁ N₂ N₃ : Nfa Rol} (h₁ : Ext N₁ N₂) (h₂ : Ext N₂ N₃) : Ext N₁ N₃ :=
  ⟨fun m hm => h₂.1 m (h₁.1 m hm), fun e he => h₂.2 e (h₁.2 e he)⟩

theorem accW_ext {N N' : Nfa Rol} (h : Ext N N') {p q : ℕ} {w : List Rol}
    (hw : AccW Rb N.aut p w q) : AccW Rb N'.aut p w q := by
  induction hw with
  | nil => exact AccW.nil _
  | eps he _ ih => exact AccW.eps (h.2 _ he) ih
  | move hm hU _ ih => exact AccW.move (h.1 _ hm) hU ih

theorem fold_ext {α : Type} (L : List α) (g : α → Nfa Rol → Nfa Rol) (hg : ∀ x M, Ext M (g x M)) :
    ∀ N, Ext N (L.foldl (fun M x => g x M) N) := by
  induction L with
  | nil => exact ext_refl
  | cons x L ih => exact fun N => ext_trans (hg x N) (ih (g x N))

theorem fold_mem {α : Type} (L : List α) (g : α → Nfa Rol → Nfa Rol) (hg : ∀ x M, Ext M (g x M))
    {x : α} (hx : x ∈ L) : ∀ N, ∃ M, Ext (g x M) (L.foldl (fun M x => g x M) N) := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    intro N
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨N, fold_ext L g hg _⟩
    · exact ih hx (g y N)

theorem ext_app (N : Nfa Rol) (k : ℕ) (ms : List (ℕ × Rol × ℕ)) (es : List (ℕ × ℕ)) :
    Ext N ⟨k, N.moves ++ ms, N.eps ++ es⟩ :=
  ⟨fun m hm => List.mem_append_left _ hm, fun e he => List.mem_append_left _ he⟩

/-- One chain step of the builder. -/
def chainStep (C : BCfg Rol) (n : ℕ) (st : List Rol) (ρ : Rol) (a b : ℕ) (rs : Rol × Rol)
    (M : Nfa Rol) : Nfa Rol :=
  if rs.1 = ρ ∧ rs.2 = ρ then M
  else if rs.1 = ρ then bld C n st rs.2 b b M
  else if rs.2 = ρ then bld C n st rs.1 a a M
  else bld C n st rs.2 M.states b (bld C n st rs.1 a M.states ⟨M.states + 1, M.moves, M.eps⟩)

theorem bld_succ (C : BCfg Rol) (n : ℕ) (st : List Rol) (ρ : Rol) (fr tgt : ℕ) (N : Nfa Rol)
    (hρ : ρ ∉ st) :
    bld C (n + 1) st ρ fr tgt N =
      let N₁ : Nfa Rol := ⟨N.states + 2, N.moves ++ [(N.states, ρ, N.states + 1)],
        N.eps ++ [(fr, N.states), (N.states + 1, tgt)]⟩
      let N₃ := (C.chains ρ).foldl (fun M rs => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M)
        ((C.subs ρ).foldl (fun M S => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M) N₁)
      if C.trans ρ then ⟨N₃.states, N₃.moves, N₃.eps ++ [(N.states + 1, N.states)]⟩ else N₃ := by
  simp only [bld, if_neg hρ, chainStep]

theorem bld_ext (C : BCfg Rol) : ∀ n st ρ fr tgt N, Ext N (bld C n st ρ fr tgt N) := by
  intro n
  induction n with
  | zero => intro st ρ fr tgt N; exact ext_refl N
  | succ n ih =>
    intro st ρ fr tgt N
    by_cases hρ : ρ ∈ st
    · simp only [bld, if_pos hρ]; exact ext_app N _ _ _
    rw [bld_succ C n st ρ fr tgt N hρ]
    have hstep : ∀ rs M, Ext M (chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) := by
      intro rs M
      simp only [chainStep]
      split_ifs
      · exact ext_refl M
      · exact ih _ _ _ _ M
      · exact ih _ _ _ _ M
      · exact ext_trans (ext_trans (ext_refl M : Ext M ⟨M.states + 1, M.moves, M.eps⟩)
          (ih _ _ _ _ ⟨M.states + 1, M.moves, M.eps⟩)) (ih _ _ _ _ _)
    have h₃ := ext_trans (ext_trans (ext_app N (N.states + 2) [(N.states, ρ, N.states + 1)]
      [(fr, N.states), (N.states + 1, tgt)])
      (fold_ext (C.subs ρ) (fun S M => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M)
        (fun S M => ih _ _ _ _ M) _))
      (fold_ext (C.chains ρ) (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep _)
    simp only
    split_ifs
    · exact ext_trans h₃ ⟨fun m hm => hm, fun e he => List.mem_append_left _ he⟩
    · exact h₃

/-- The unfolding order: `σ` is unfolded inside a call for `ρ`. -/
def Dep (C : BCfg Rol) (ρ σ : Rol) : Prop :=
  σ ∈ C.subs ρ ∨ ∃ rs ∈ C.chains ρ, (σ = rs.1 ∨ σ = rs.2) ∧ σ ≠ ρ

/-- The configuration lists everything the RBox has, at the level of the
class `cls ρ` of roles told-equivalent to `ρ`: every told sub-role of a
member is a member, unfolded, or simple; every chain into a member is the
transitivity of the class (both positions members, flagged) or listed, with
member positions written `ρ`. -/
structure CfgComp (Rb : RBox Rol) (C : BCfg Rol) : Prop where
  mem : ∀ ρ, ρ ∈ C.cls ρ
  cls_sub : ∀ ρ m, m ∈ C.cls ρ → SubR Rb m ρ
  sub : ∀ ρ S m, (S, m) ∈ Rb.sub → m ∈ C.cls ρ → S ∈ C.subs ρ ∨ S ∈ C.cls ρ ∨ Simple Rb S
  chain : ∀ ρ r s m, (r, s, m) ∈ Rb.chain → m ∈ C.cls ρ →
    (r ∈ C.cls ρ ∧ s ∈ C.cls ρ ∧ C.trans ρ = true) ∨
      ((if r ∈ C.cls ρ then ρ else r, if s ∈ C.cls ρ then ρ else s) ∈ C.chains ρ ∧
        ¬ (r ∈ C.cls ρ ∧ s ∈ C.cls ρ))

theorem gen_single {S U : Rol} {w : List Rol} (h : Gen Rb S w) (hw : w = [U]) : SubR Rb U S := by
  induction h with
  | base R => simp only [List.cons.injEq, and_true] at hw; subst hw; exact Relation.ReflTransGen.refl
  | sub hp _ ih => exact Relation.ReflTransGen.tail (ih hw) hp
  | @chain S₁ S₂ R w₁ w₂ _ h₁ h₂ _ _ =>
    have := gen_ne_nil h₁; have := gen_ne_nil h₂
    rcases w₁ with _ | ⟨a, _ | ⟨b, w₁⟩⟩
    · contradiction
    · rcases w₂ with _ | ⟨c, w₂⟩
      · contradiction
      · simp at hw
    · simp at hw

/-- **KM's automaton accepts every word of its role** when the unfolding
order is well founded (a rank that every unfolding step decreases; so the
stack cut never fires) and the fuel exceeds the rank: a call for `ρ` reads
every word of `ρ` between its own two states and between its endpoints. -/
theorem bld_comp {C : BCfg Rol} (hC : CfgComp Rb C) (rk : Rol → ℕ)
    (hrk : ∀ ρ σ, Dep C ρ σ → rk σ < rk ρ) (hrkc : ∀ ρ m, m ∈ C.cls ρ → rk ρ ≤ rk m) :
    ∀ n st ρ fr tgt N, rk ρ < n → (∀ τ ∈ st, rk ρ < rk τ) → ∀ w, Gen Rb ρ w →
      AccW Rb (bld C n st ρ fr tgt N).aut N.states w (N.states + 1) ∧
        AccW Rb (bld C n st ρ fr tgt N).aut fr w tgt := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro st ρ fr tgt N hn hst
    have hρ : ρ ∉ st := fun h => lt_irrefl _ (hst ρ h)
    set Nf := bld C (n + 1) st ρ fr tgt N with hNf
    have hst' : ∀ σ, rk σ < rk ρ → ∀ τ ∈ C.cls ρ ++ st, rk σ < rk τ := by
      intro σ hσ τ hτ
      rcases List.mem_append.1 hτ with hτ | hτ
      · exact lt_of_lt_of_le hσ (hrkc ρ τ hτ)
      · exact lt_trans hσ (hst τ hτ)
    have hstep : ∀ rs M, Ext M (chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) := by
      intro rs M
      simp only [chainStep]
      split_ifs
      · exact ext_refl M
      · exact bld_ext C _ _ _ _ _ M
      · exact bld_ext C _ _ _ _ _ M
      · exact ext_trans (ext_trans (ext_refl M : Ext M ⟨M.states + 1, M.moves, M.eps⟩)
          (bld_ext C _ _ _ _ _ ⟨M.states + 1, M.moves, M.eps⟩)) (bld_ext C _ _ _ _ _ _)
    -- the pieces of `Nf`
    set N₁ : Nfa Rol := ⟨N.states + 2, N.moves ++ [(N.states, ρ, N.states + 1)],
        N.eps ++ [(fr, N.states), (N.states + 1, tgt)]⟩ with hN₁
    set N₂ := (C.subs ρ).foldl (fun M S => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M) N₁
    set N₃ := (C.chains ρ).foldl (fun M rs => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) N₂
    have eNf : Nf = if C.trans ρ then ⟨N₃.states, N₃.moves, N₃.eps ++ [(N.states + 1, N.states)]⟩
        else N₃ := bld_succ C n st ρ fr tgt N hρ
    have e3 : Ext N₃ Nf := by
      rw [eNf]; split_ifs
      · exact ⟨fun m hm => hm, fun e he => List.mem_append_left _ he⟩
      · exact ext_refl _
    have e2 : Ext N₂ Nf := ext_trans (fold_ext (C.chains ρ)
      (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep _) e3
    have e1 : Ext N₁ Nf := ext_trans (fold_ext (C.subs ρ)
      (fun S M => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M) (fun S M => bld_ext C _ _ _ _ _ M) _) e2
    have hmove : (N.states, ρ, N.states + 1) ∈ Nf.moves := e1.1 _ (by simp [N₁])
    have hin : (fr, N.states) ∈ Nf.eps := e1.2 _ (by simp [N₁])
    have hout : (N.states + 1, tgt) ∈ Nf.eps := e1.2 _ (by simp [N₁])
    have key : ∀ ρ' w, Gen Rb ρ' w → ρ' ∈ C.cls ρ → AccW Rb Nf.aut N.states w (N.states + 1) := by
      intro ρ' w h
      induction h with
      | base R =>
        intro hR
        exact AccW.move hmove (hC.cls_sub ρ R hR) (AccW.nil _)
      | @sub S R w hp hS ihS =>
        intro hR
        rcases hC.sub ρ S R hp hR with hsub | hcl | hsimp
        · have hd : rk S < rk ρ := hrk ρ S (Or.inl hsub)
          obtain ⟨M, hM⟩ := fold_mem _ (fun S M => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M)
            (fun S M => bld_ext C _ _ _ _ _ M) hsub N₁
          exact accW_ext (ext_trans hM e2)
            (ih (C.cls ρ ++ st) S _ _ M (by omega) (hst' S hd) w hS).2
        · exact ihS hcl
        · obtain ⟨T, rfl⟩ := hsimp _ hS
          exact AccW.move hmove (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.tail (gen_single hS rfl) hp) (hC.cls_sub ρ R hR)) (AccW.nil _)
      | @chain r s R w₁ w₂ hp h₁ h₂ ih₁ ih₂ =>
        intro hR
        rcases hC.chain ρ r s R hp hR with ⟨hr, hs, htr⟩ | ⟨hrs, hnot⟩
        · have hba : (N.states + 1, N.states) ∈ Nf.eps := by
            rw [eNf, if_pos htr]; simp
          exact accW_append (ih₁ hr) (AccW.eps hba (ih₂ hs))
        by_cases c2 : r ∈ C.cls ρ
        · have c3 : s ∉ C.cls ρ := fun h => hnot ⟨c2, h⟩
          have hsρ : s ≠ ρ := fun h => c3 (h ▸ hC.mem ρ)
          rw [if_pos c2, if_neg c3] at hrs
          have hd : rk s < rk ρ := hrk ρ s (Or.inr ⟨(ρ, s), hrs, Or.inr rfl, hsρ⟩)
          obtain ⟨M, hM⟩ := fold_mem _
            (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep hrs N₂
          have e : chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) (ρ, s) M =
              bld C n (C.cls ρ ++ st) s (N.states + 1) (N.states + 1) M := by
            simp [chainStep, hsρ]
          have hM' := ext_trans hM e3
          rw [e] at hM'
          exact accW_append (ih₁ c2)
            (accW_ext hM' (ih (C.cls ρ ++ st) s _ _ M (by omega) (hst' s hd) w₂ h₂).2)
        have hrρ : r ≠ ρ := fun h => c2 (h ▸ hC.mem ρ)
        by_cases c3 : s ∈ C.cls ρ
        · rw [if_neg c2, if_pos c3] at hrs
          have hd : rk r < rk ρ := hrk ρ r (Or.inr ⟨(r, ρ), hrs, Or.inl rfl, hrρ⟩)
          obtain ⟨M, hM⟩ := fold_mem _
            (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep hrs N₂
          have e : chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) (r, ρ) M =
              bld C n (C.cls ρ ++ st) r N.states N.states M := by
            simp [chainStep, hrρ]
          have hM' := ext_trans hM e3
          rw [e] at hM'
          exact accW_append (accW_ext hM' (ih (C.cls ρ ++ st) r _ _ M (by omega) (hst' r hd) w₁ h₁).2)
            (ih₂ c3)
        have hsρ : s ≠ ρ := fun h => c3 (h ▸ hC.mem ρ)
        rw [if_neg c2, if_neg c3] at hrs
        have hdr : rk r < rk ρ := hrk ρ r (Or.inr ⟨(r, s), hrs, Or.inl rfl, hrρ⟩)
        have hds : rk s < rk ρ := hrk ρ s (Or.inr ⟨(r, s), hrs, Or.inr rfl, hsρ⟩)
        obtain ⟨M, hM⟩ := fold_mem _
          (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep hrs N₂
        have e : chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) (r, s) M =
            bld C n (C.cls ρ ++ st) s M.states (N.states + 1)
              (bld C n (C.cls ρ ++ st) r N.states M.states ⟨M.states + 1, M.moves, M.eps⟩) := by
          simp [chainStep, hrρ, hsρ]
        have hM' := ext_trans hM e3
        rw [e] at hM'
        have r1 := (ih (C.cls ρ ++ st) r N.states M.states ⟨M.states + 1, M.moves, M.eps⟩ (by omega)
          (hst' r hdr) w₁ h₁).2
        have r2 := (ih (C.cls ρ ++ st) s M.states (N.states + 1)
          (bld C n (C.cls ρ ++ st) r N.states M.states ⟨M.states + 1, M.moves, M.eps⟩) (by omega)
          (hst' s hds) w₂ h₂).2
        exact accW_append (accW_ext (ext_trans (bld_ext C _ _ _ _ _ _) hM') r1) (accW_ext hM' r2)
    intro w hw
    have hk := key ρ w hw (hC.mem ρ)
    refine ⟨hk, ?_⟩
    have := AccW.eps hin (accW_append hk (AccW.eps hout (AccW.nil tgt)))
    simpa using this

/-- A move is complete in `N`: it reads every word of its role between its
states. -/
def MvComp (Rb : RBox Rol) (N : Nfa Rol) (m : ℕ × Rol × ℕ) : Prop :=
  ∀ w, Gen Rb m.2.1 w → AccW Rb N.aut m.1 w m.2.2

theorem mvComp_ext {N N' : Nfa Rol} (h : Ext N N') {m : ℕ × Rol × ℕ} (hm : MvComp Rb N m) :
    MvComp Rb N' m := fun w hw => accW_ext h (hm w hw)

theorem fold_moves {α : Type} (L : List α) (g : α → Nfa Rol → Nfa Rol) (hg : ∀ x M, Ext M (g x M))
    (P : Nfa Rol → Prop) (hP : ∀ x ∈ L, ∀ M, P M → P (g x M))
    (hstep : ∀ x ∈ L, ∀ M, P M → ∀ m ∈ (g x M).moves, m ∈ M.moves ∨ MvComp Rb (g x M) m) :
    ∀ N, P N → ∀ m ∈ (L.foldl (fun M x => g x M) N).moves, m ∈ N.moves ∨
      MvComp Rb (L.foldl (fun M x => g x M) N) m := by
  induction L with
  | nil => intro N _ m hm; exact Or.inl hm
  | cons x L ih =>
    intro N hN m hm
    rcases ih (fun y hy => hP y (by simp [hy])) (fun y hy => hstep y (by simp [hy])) (g x N)
      (hP x (by simp) N hN) m hm with h | h
    · rcases hstep x (by simp) N hN m h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (mvComp_ext (fold_ext L g hg _) h')
    · exact Or.inr h

/-- **Every move of a call is complete** under the hypotheses of `bld_comp`:
a move of the result is a move of the input or reads every word of its
role. -/
theorem bld_moves {C : BCfg Rol} (hC : CfgComp Rb C) (rk : Rol → ℕ)
    (hrk : ∀ ρ σ, Dep C ρ σ → rk σ < rk ρ) (hrkc : ∀ ρ m, m ∈ C.cls ρ → rk ρ ≤ rk m) :
    ∀ n st ρ fr tgt N, rk ρ < n → (∀ τ ∈ st, rk ρ < rk τ) →
      ∀ m ∈ (bld C n st ρ fr tgt N).moves, m ∈ N.moves ∨ MvComp Rb (bld C n st ρ fr tgt N) m := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro st ρ fr tgt N hn hst
    have hρ : ρ ∉ st := fun h => lt_irrefl _ (hst ρ h)
    have hst' : ∀ σ, rk σ < rk ρ → ∀ τ ∈ C.cls ρ ++ st, rk σ < rk τ := by
      intro σ hσ τ hτ
      rcases List.mem_append.1 hτ with hτ | hτ
      · exact lt_of_lt_of_le hσ (hrkc ρ τ hτ)
      · exact lt_trans hσ (hst τ hτ)
    have hext : ∀ rs M, Ext M (chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) := by
      intro rs M
      simp only [chainStep]
      split_ifs
      · exact ext_refl M
      · exact bld_ext C _ _ _ _ _ M
      · exact bld_ext C _ _ _ _ _ M
      · exact ext_trans (ext_trans (ext_refl M : Ext M ⟨M.states + 1, M.moves, M.eps⟩)
          (bld_ext C _ _ _ _ _ ⟨M.states + 1, M.moves, M.eps⟩)) (bld_ext C _ _ _ _ _ _)
    have hcomp := bld_comp hC rk hrk hrkc (n + 1) st ρ fr tgt N hn hst
    set Nf := bld C (n + 1) st ρ fr tgt N with hNf
    set N₁ : Nfa Rol := ⟨N.states + 2, N.moves ++ [(N.states, ρ, N.states + 1)],
        N.eps ++ [(fr, N.states), (N.states + 1, tgt)]⟩ with hN₁
    set N₂ := (C.subs ρ).foldl (fun M S => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M) N₁
    set N₃ := (C.chains ρ).foldl (fun M rs => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) N₂
    have eNf : Nf = if C.trans ρ then ⟨N₃.states, N₃.moves, N₃.eps ++ [(N.states + 1, N.states)]⟩
        else N₃ := bld_succ C n st ρ fr tgt N hρ
    have e3 : Ext N₃ Nf := by
      rw [eNf]; split_ifs
      · exact ⟨fun m hm => hm, fun e he => List.mem_append_left _ he⟩
      · exact ext_refl _
    have hmv : ∀ m ∈ Nf.moves, m ∈ N₃.moves := by
      rw [eNf]; split_ifs <;> exact fun m hm => hm
    -- moves of the sub-role unfoldings
    have h₂ := fold_moves (Rb := Rb) (C.subs ρ) (fun S M => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M)
      (fun S M => bld_ext C _ _ _ _ _ M) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun S hS M _ => ih (C.cls ρ ++ st) S _ _ M (by have := hrk ρ S (Or.inl hS); omega)
        (hst' S (hrk ρ S (Or.inl hS)))) N₁ trivial
    -- moves of the chain unfoldings
    have h₃ := fold_moves (Rb := Rb) (C.chains ρ)
      (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hext (fun _ => True)
      (fun _ _ _ _ => trivial) (by
        intro rs hrs M _ m hm
        by_cases c1 : rs.1 = ρ ∧ rs.2 = ρ
        · simp only [chainStep, if_pos c1] at hm ⊢; exact Or.inl hm
        by_cases c2 : rs.1 = ρ
        · have c3 : rs.2 ≠ ρ := fun h => c1 ⟨c2, h⟩
          have hd := hrk ρ rs.2 (Or.inr ⟨rs, hrs, Or.inr rfl, c3⟩)
          simp only [chainStep, if_neg c1, if_pos c2] at hm ⊢
          exact ih (C.cls ρ ++ st) rs.2 _ _ M (by omega) (hst' _ hd) m hm
        by_cases c3 : rs.2 = ρ
        · have hd := hrk ρ rs.1 (Or.inr ⟨rs, hrs, Or.inl rfl, c2⟩)
          simp only [chainStep, if_neg c1, if_neg c2, if_pos c3] at hm ⊢
          exact ih (C.cls ρ ++ st) rs.1 _ _ M (by omega) (hst' _ hd) m hm
        have hdr := hrk ρ rs.1 (Or.inr ⟨rs, hrs, Or.inl rfl, c2⟩)
        have hds := hrk ρ rs.2 (Or.inr ⟨rs, hrs, Or.inr rfl, c3⟩)
        simp only [chainStep, if_neg c1, if_neg c2, if_neg c3] at hm ⊢
        rcases ih (C.cls ρ ++ st) rs.2 _ _ _ (by omega) (hst' _ hds) m hm with h | h
        · rcases ih (C.cls ρ ++ st) rs.1 _ _ _ (by omega) (hst' _ hdr) m h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (mvComp_ext (bld_ext C _ _ _ _ _ _) h')
        · exact Or.inr h) N₂ trivial
    intro m hm
    rcases h₃ m (hmv m hm) with h | h
    · rcases h₂ m h with h' | h'
      · simp only [N₁, List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | rfl
        · exact Or.inl h'
        · exact Or.inr (fun w hw => (hcomp w hw).1)
      · exact Or.inr (mvComp_ext (ext_trans (fold_ext (C.chains ρ)
          (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hext _) e3) h')
    · exact Or.inr (mvComp_ext e3 h)

/-- **KM's automaton meets both language conditions of `FrontRIA`** for every
RBox whose unfolding order has a rank (no cycle through a non-simple role:
the stack cut never fires) and fuel above the rank of `R`: it accepts every
word of `R` from `0` to `1` (the consumer condition of `AdmR`), every move
reads every word of its role between its states (the marker-move
condition), and it accepts only words of `R` (`bld_sound`, the condition of
`ria_marker_sound`). -/
theorem km_ria_lang {C : BCfg Rol} (hC : CfgOK Rb C) (hC' : CfgComp Rb C) (rk : Rol → ℕ)
    (hrk : ∀ ρ σ, Dep C ρ σ → rk σ < rk ρ) (hrkc : ∀ ρ m, m ∈ C.cls ρ → rk ρ ≤ rk m) {n : ℕ} {R : Rol} (hn : rk R < n) :
    (∀ w, Gen Rb R w → AccW Rb (kmAut C n R) 0 w 1) ∧
      (∀ m ∈ (kmAut C n R).moves, ∀ w, Gen Rb m.2.1 w → AccW Rb (kmAut C n R) m.1 w m.2.2) ∧
      (∀ w, AccW Rb (kmAut C n R) 0 w 1 → Gen Rb R w) := by
  refine ⟨fun w hw => (bld_comp hC' rk hrk hrkc n [] R 0 1 ⟨2, [], []⟩ hn (by simp) w hw).2, ?_,
    bld_sound hC n R⟩
  intro m hm
  rcases bld_moves hC' rk hrk hrkc n [] R 0 1 ⟨2, [], []⟩ hn (by simp) m hm with h | h
  · simp at h
  · exact h

/-! ## Faithfulness witness: probe `t1` -/

/-- Probe `t1` (`Trans(t)`, `t ⊑ r`; roles `t r` = `0 1`): `sub_roles(r) =
[t]` (`t` non-simple), no chains, `t` transitive. -/
def t1Cfg : BCfg (Fin 2) := ⟨fun ρ => [ρ], fun ρ => if ρ = 1 then [0] else [], fun _ => [], fun ρ => ρ = 0⟩

/-- The builder reproduces the automaton that `km ofn` prints for `t1`
(`NonVacuity.rA`: moves `2 -r-> 3`, `4 -t-> 5`; ε `0→2, 3→1, 2→4, 5→3, 5→4`). -/
theorem bld_t1 : (kmAut t1Cfg 3 1).moves = [(2, 1, 3), (4, 0, 5)] ∧
    (kmAut t1Cfg 3 1).eps = [(0, 2), (3, 1), (2, 4), (5, 3), (5, 4)] := by
  decide

/-- The RBox of `t1`: `t ⊑ r`, `t ∘ t ⊑ t`. -/
abbrev t1Rb : RBox (Fin 2) := ⟨[(0, 1)], [(0, 0, 0)]⟩

/-- `t1Cfg` is read off the RBox of `t1`. -/
theorem t1Cfg_ok : CfgOK t1Rb t1Cfg := by
  refine ⟨fun ρ S h w hw => ?_, fun ρ r s h => by simp [t1Cfg] at h, fun ρ h w₁ w₂ h₁ h₂ => ?_⟩
  · simp only [t1Cfg] at h
    split_ifs at h with h1
    · simp only [List.mem_singleton] at h; subst h; subst h1; exact Gen.sub (by simp) hw
    · simp at h
  · simp only [t1Cfg, decide_eq_true_eq] at h; subst h; exact Gen.chain (by simp) h₁ h₂

/-- Non-vacuity of `bld_sound`: on `t1`, every word accepted from `0` to `1`
is a word of `r`. -/
theorem nv_bld_sound : ∀ w, AccW t1Rb (kmAut t1Cfg 3 1) 0 w 1 → Gen t1Rb 1 w :=
  bld_sound t1Cfg_ok 3 1

theorem t1Cfg_comp : CfgComp t1Rb t1Cfg := by
  refine ⟨fun ρ => by simp [t1Cfg], fun ρ m h => ?_, fun ρ S m h hm => ?_, fun ρ r s m h hm => ?_⟩
  · simp only [t1Cfg, List.mem_singleton] at h; subst h; exact Relation.ReflTransGen.refl
  · simp only [t1Cfg, List.mem_singleton] at hm; subst hm
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl (by simp [t1Cfg])
  · simp only [t1Cfg, List.mem_singleton] at hm; subst hm
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨by simp [t1Cfg], by simp [t1Cfg], by simp [t1Cfg]⟩

theorem t1Cfg_rank : ∀ ρ σ, Dep t1Cfg ρ σ → (σ : ℕ) < (ρ : ℕ) := by
  intro ρ σ h
  rcases h with h | ⟨rs, hrs, -⟩
  · fin_cases ρ <;> fin_cases σ <;> simp_all [t1Cfg]
  · simp [t1Cfg] at hrs

/-- Non-vacuity of `km_ria_lang`: on `t1` all three language conditions hold
for KM's automaton (so `NonVacuity.rA_gen`, proved by hand there, is an
instance). -/
theorem nv_km_ria_lang :
    (∀ w, Gen t1Rb 1 w → AccW t1Rb (kmAut t1Cfg 3 1) 0 w 1) ∧
      (∀ m ∈ (kmAut t1Cfg 3 1).moves, ∀ w, Gen t1Rb m.2.1 w → AccW t1Rb (kmAut t1Cfg 3 1) m.1 w m.2.2) ∧
      (∀ w, AccW t1Rb (kmAut t1Cfg 3 1) 0 w 1 → Gen t1Rb 1 w) :=
  km_ria_lang t1Cfg_ok t1Cfg_comp (fun ρ : Fin 2 => (ρ : ℕ)) t1Cfg_rank
    (fun ρ m h => by simp [t1Cfg] at h; subst h; exact le_rfl) (n := 3) (R := 1) (by decide)

end ContextCalculus.CBAlg.FrontRIA

