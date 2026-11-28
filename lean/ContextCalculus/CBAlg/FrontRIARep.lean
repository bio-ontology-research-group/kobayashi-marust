import ContextCalculus.CBAlg.FrontRIABuild

/-!
# KM's automaton builder over representatives, failing closed on a cut

Since the merge of the C8/C10 fixes of branch `goal/el-algorithm`
(engine/src/frontend/preprocess.rs, `regular_role_automaton_clauses`), the
Rust `build`

* runs over **one representative per class of told-equivalent non-simple
  roles** (`rep`): the representative unfolds the sub-roles and chains of
  every member, mapped to representatives, and a chain whose three roles fall
  into one class is transitivity; this is `bld` of `FrontRIABuild` with the
  configuration `repCfg` (singleton classes);
* **fails closed**: a call that meets its own role on the stack sets the flag
  `recursive`, and the consumer is then not encoded (it is counted as an
  unencoded chain consumer and the run declines to publish a complete
  answer).

KM's regularity check (frontend/conformance/roles.rs, the OWL 2 order of
section 11.2) does **not** give the rank that `bld_comp` asks for: the OWL 2
order is not tied to the simple inclusions, so `a ∘ b ⊑ x`, `x ⊑ c`,
`c ∘ d ⊑ y`, `y ⊑ a` passes it, while the unfolding of `x` meets `x` again
through the chain operand `a` (the C8 example of docs/EL-ALGORITHM-PROOF.md;
`c8_cut` below).  So completeness is stated over the flag instead of a rank:

* `bld_comp_nc`, `bld_moves_nc`: if no call of the unfolding tree meets its
  stack and the fuel does not run out (`nc`), the automaton reads every word
  of its role, and every move reads every word of its letter.  No rank, no
  regularity hypothesis.
* `nc_of_rcut`: with fuel `|Rol| + 1` and singleton classes, the fuel never
  runs out unless a cut fires, so "the Rust flag is not set" (`rcut … =
  false`) implies `nc`.
* `km_rep_lang`: for the representative configuration built from any RBox
  (hypotheses `RepOK`: a representative is told-equivalent to its role and
  idempotent, the non-simple marks contain the chain targets and are closed
  upwards), when the flag is not set, KM's automaton for the representative
  of `t` accepts exactly the words of `t` (both directions) and every move is
  complete: the three conditions of `AdmR` and of `ria_marker_sound`.
* Non-vacuity: `eqv1` (`R ≡ S`, `Trans(S)`, `P ∘ Q ⊑ R`, the probe of the
  sixth session's counterexample) meets every hypothesis (`eqv1_ok`,
  `eqv1_nc`, `nv_km_rep_lang`); for `c8` the flag is set (`c8_cut`).
-/

namespace ContextCalculus.CBAlg.FrontRIA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.CBAlg FrontTrans

variable {Rol : Type} [DecidableEq Rol]

/-! ## No cut instead of a rank -/

/-- No call of the unfolding tree meets its stack, and the fuel does not run
out (`false` at fuel `0`). -/
def nc (C : BCfg Rol) : ℕ → List Rol → Rol → Bool
  | 0, _, _ => false
  | n + 1, st, ρ => !(st.contains ρ) && (C.subs ρ).all (fun S => nc C n (C.cls ρ ++ st) S) &&
      (C.chains ρ).all (fun rs => decide (rs.1 = ρ ∧ rs.2 = ρ) ||
        ((decide (rs.1 = ρ) || nc C n (C.cls ρ ++ st) rs.1) &&
          (decide (rs.2 = ρ) || nc C n (C.cls ρ ++ st) rs.2)))

/-- The Rust flag `recursive` with fuel: some call meets its stack. -/
def rcut (C : BCfg Rol) : ℕ → List Rol → Rol → Bool
  | 0, _, _ => false
  | n + 1, st, ρ => st.contains ρ || (C.subs ρ).any (fun S => rcut C n (C.cls ρ ++ st) S) ||
      (C.chains ρ).any (fun rs => !decide (rs.1 = ρ ∧ rs.2 = ρ) &&
        ((!decide (rs.1 = ρ) && rcut C n (C.cls ρ ++ st) rs.1) ||
          (!decide (rs.2 = ρ) && rcut C n (C.cls ρ ++ st) rs.2)))

theorem nc_succ {C : BCfg Rol} {n : ℕ} {st : List Rol} {ρ : Rol} (h : nc C (n + 1) st ρ = true) :
    ρ ∉ st ∧ (∀ S ∈ C.subs ρ, nc C n (C.cls ρ ++ st) S = true) ∧
      ∀ rs ∈ C.chains ρ, ¬ (rs.1 = ρ ∧ rs.2 = ρ) →
        (rs.1 ≠ ρ → nc C n (C.cls ρ ++ st) rs.1 = true) ∧
          (rs.2 ≠ ρ → nc C n (C.cls ρ ++ st) rs.2 = true) := by
  simp only [nc, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by simpa using h1, h2, fun rs hrs hn => ?_⟩
  rcases h3 rs hrs with h | ⟨ha, hb⟩
  · exact absurd h hn
  · exact ⟨fun hne => ha.resolve_left hne, fun hne => hb.resolve_left hne⟩

/-- With singleton classes and fuel above the number of roles left off the
stack, the fuel never runs out unless a cut fires: the Rust flag not set
implies `nc`. -/
theorem nc_of_rcut [Fintype Rol] {C : BCfg Rol} (hcls : ∀ ρ, C.cls ρ = [ρ]) :
    ∀ n st ρ, st.Nodup → Fintype.card Rol + 1 ≤ n + st.length → rcut C n st ρ = false →
      nc C n st ρ = true := by
  intro n
  induction n with
  | zero =>
    intro st ρ hnd hlen _
    have := hnd.length_le_card
    omega
  | succ n ih =>
    intro st ρ hnd hlen hr
    simp only [rcut, Bool.or_eq_false_iff, List.any_eq_false] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    have h3' : ∀ rs ∈ C.chains ρ, ¬(rs.1 = ρ ∧ rs.2 = ρ) →
        (rs.1 ≠ ρ → rcut C n (C.cls ρ ++ st) rs.1 = false) ∧
          (rs.2 ≠ ρ → rcut C n (C.cls ρ ++ st) rs.2 = false) := by
      intro rs hrs hb
      have := h3 rs hrs
      refine ⟨fun e => ?_, fun e => ?_⟩
      · cases hx : rcut C n (C.cls ρ ++ st) rs.1 <;> simp_all
      · cases hx : rcut C n (C.cls ρ ++ st) rs.2 <;> simp_all
    have h1' : ρ ∉ st := by simpa using h1
    have hnd' : (C.cls ρ ++ st).Nodup := by
      rw [hcls]; exact List.nodup_cons.2 ⟨h1', hnd⟩
    have hlen' : Fintype.card Rol + 1 ≤ n + (C.cls ρ ++ st).length := by
      rw [hcls]; simp; omega
    simp only [nc, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨by simpa using h1', fun S hS => ih _ S hnd' hlen' (by simpa using h2 S hS)⟩, ?_⟩
    intro rs hrs
    by_cases hb : rs.1 = ρ ∧ rs.2 = ρ
    · exact Or.inl hb
    right
    obtain ⟨ha, hb'⟩ := h3' rs hrs hb
    refine ⟨?_, ?_⟩
    · by_cases e : rs.1 = ρ
      · exact Or.inl e
      · exact Or.inr (ih _ _ hnd' hlen' (ha e))
    · by_cases e : rs.2 = ρ
      · exact Or.inl e
      · exact Or.inr (ih _ _ hnd' hlen' (hb' e))

variable {Rb : RBox Rol}

theorem chainStep_ext (C : BCfg Rol) (n : ℕ) (st : List Rol) (ρ : Rol) (a b : ℕ) :
    ∀ rs M, Ext M (chainStep C n st ρ a b rs M) := by
  intro rs M
  simp only [chainStep]
  split_ifs
  · exact ext_refl M
  · exact bld_ext C _ _ _ _ _ M
  · exact bld_ext C _ _ _ _ _ M
  · exact ext_trans (ext_trans (ext_refl M : Ext M ⟨M.states + 1, M.moves, M.eps⟩)
      (bld_ext C _ _ _ _ _ ⟨M.states + 1, M.moves, M.eps⟩)) (bld_ext C _ _ _ _ _ _)

/-- **KM's automaton accepts every word of its role when no cut fires**: as
`bld_comp`, with `nc` in place of the rank. -/
theorem bld_comp_nc {C : BCfg Rol} (hC : CfgComp Rb C) :
    ∀ n st ρ fr tgt N, nc C n st ρ = true → ∀ w, Gen Rb ρ w →
      AccW Rb (bld C n st ρ fr tgt N).aut N.states w (N.states + 1) ∧
        AccW Rb (bld C n st ρ fr tgt N).aut fr w tgt := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; simp [nc] at h
  | succ n ih =>
    intro st ρ fr tgt N hnc
    obtain ⟨hρ, hsubs, hch⟩ := nc_succ hnc
    set Nf := bld C (n + 1) st ρ fr tgt N with hNf
    have hstep := chainStep_ext C n (C.cls ρ ++ st) ρ N.states (N.states + 1)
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
        · obtain ⟨M, hM⟩ := fold_mem _ (fun S M => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M)
            (fun S M => bld_ext C _ _ _ _ _ M) hsub N₁
          exact accW_ext (ext_trans hM e2)
            (ih (C.cls ρ ++ st) S _ _ M (hsubs S hsub) w hS).2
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
          have hd := (hch (ρ, s) hrs (by simp [hsρ])).2 hsρ
          obtain ⟨M, hM⟩ := fold_mem _
            (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep hrs N₂
          have e : chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) (ρ, s) M =
              bld C n (C.cls ρ ++ st) s (N.states + 1) (N.states + 1) M := by
            simp [chainStep, hsρ]
          have hM' := ext_trans hM e3
          rw [e] at hM'
          exact accW_append (ih₁ c2)
            (accW_ext hM' (ih (C.cls ρ ++ st) s _ _ M hd w₂ h₂).2)
        have hrρ : r ≠ ρ := fun h => c2 (h ▸ hC.mem ρ)
        by_cases c3 : s ∈ C.cls ρ
        · rw [if_neg c2, if_pos c3] at hrs
          have hd := (hch (r, ρ) hrs (by simp [hrρ])).1 hrρ
          obtain ⟨M, hM⟩ := fold_mem _
            (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep hrs N₂
          have e : chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) (r, ρ) M =
              bld C n (C.cls ρ ++ st) r N.states N.states M := by
            simp [chainStep, hrρ]
          have hM' := ext_trans hM e3
          rw [e] at hM'
          exact accW_append (accW_ext hM' (ih (C.cls ρ ++ st) r _ _ M hd w₁ h₁).2)
            (ih₂ c3)
        have hsρ : s ≠ ρ := fun h => c3 (h ▸ hC.mem ρ)
        rw [if_neg c2, if_neg c3] at hrs
        have hdr := (hch (r, s) hrs (by simp [hrρ])).1 hrρ
        have hds := (hch (r, s) hrs (by simp [hrρ])).2 hsρ
        obtain ⟨M, hM⟩ := fold_mem _
          (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hstep hrs N₂
        have e : chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) (r, s) M =
            bld C n (C.cls ρ ++ st) s M.states (N.states + 1)
              (bld C n (C.cls ρ ++ st) r N.states M.states ⟨M.states + 1, M.moves, M.eps⟩) := by
          simp [chainStep, hrρ, hsρ]
        have hM' := ext_trans hM e3
        rw [e] at hM'
        have r1 := (ih (C.cls ρ ++ st) r N.states M.states ⟨M.states + 1, M.moves, M.eps⟩ hdr w₁ h₁).2
        have r2 := (ih (C.cls ρ ++ st) s M.states (N.states + 1)
          (bld C n (C.cls ρ ++ st) r N.states M.states ⟨M.states + 1, M.moves, M.eps⟩) hds w₂ h₂).2
        exact accW_append (accW_ext (ext_trans (bld_ext C _ _ _ _ _ _) hM') r1) (accW_ext hM' r2)
    intro w hw
    have hk := key ρ w hw (hC.mem ρ)
    refine ⟨hk, ?_⟩
    have := AccW.eps hin (accW_append hk (AccW.eps hout (AccW.nil tgt)))
    simpa using this

/-- **Every move is complete when no cut fires.** -/
theorem bld_moves_nc {C : BCfg Rol} (hC : CfgComp Rb C) :
    ∀ n st ρ fr tgt N, nc C n st ρ = true →
      ∀ m ∈ (bld C n st ρ fr tgt N).moves, m ∈ N.moves ∨ MvComp Rb (bld C n st ρ fr tgt N) m := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; simp [nc] at h
  | succ n ih =>
    intro st ρ fr tgt N hnc
    obtain ⟨hρ, hsubs, hch⟩ := nc_succ hnc
    have hext := chainStep_ext C n (C.cls ρ ++ st) ρ N.states (N.states + 1)
    have hcomp := bld_comp_nc hC (n + 1) st ρ fr tgt N hnc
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
    have h₂ := fold_moves (Rb := Rb) (C.subs ρ) (fun S M => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M)
      (fun S M => bld_ext C _ _ _ _ _ M) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun S hS M _ => ih (C.cls ρ ++ st) S _ _ M (hsubs S hS)) N₁ trivial
    have h₃ := fold_moves (Rb := Rb) (C.chains ρ)
      (fun rs M => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M) hext (fun _ => True)
      (fun _ _ _ _ => trivial) (by
        intro rs hrs M _ m hm
        by_cases c1 : rs.1 = ρ ∧ rs.2 = ρ
        · simp only [chainStep, if_pos c1] at hm ⊢; exact Or.inl hm
        have hh := hch rs hrs c1
        by_cases c2 : rs.1 = ρ
        · have c3 : rs.2 ≠ ρ := fun h => c1 ⟨c2, h⟩
          simp only [chainStep, if_neg c1, if_pos c2] at hm ⊢
          exact ih (C.cls ρ ++ st) rs.2 _ _ M (hh.2 c3) m hm
        by_cases c3 : rs.2 = ρ
        · simp only [chainStep, if_neg c1, if_neg c2, if_pos c3] at hm ⊢
          exact ih (C.cls ρ ++ st) rs.1 _ _ M (hh.1 c2) m hm
        simp only [chainStep, if_neg c1, if_neg c2, if_neg c3] at hm ⊢
        rcases ih (C.cls ρ ++ st) rs.2 _ _ _ (hh.2 c3) m hm with h | h
        · rcases ih (C.cls ρ ++ st) rs.1 _ _ _ (hh.1 c2) m h with h' | h'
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

/-- The letters of the moves: every move added by a call is over the call's
role or over a role some call is made for. -/
theorem bld_letters (C : BCfg Rol) (P : Rol → Prop) (hs : ∀ ρ S, S ∈ C.subs ρ → P S)
    (hc : ∀ ρ rs, rs ∈ C.chains ρ → P rs.1 ∧ P rs.2) :
    ∀ n st ρ fr tgt N, P ρ → ∀ m ∈ (bld C n st ρ fr tgt N).moves, m ∈ N.moves ∨ P m.2.1 := by
  have fold : ∀ {α : Type} (L : List α) (g : α → Nfa Rol → Nfa Rol),
      (∀ x ∈ L, ∀ M, ∀ m ∈ (g x M).moves, m ∈ M.moves ∨ P m.2.1) →
      ∀ M, ∀ m ∈ (L.foldl (fun M x => g x M) M).moves, m ∈ M.moves ∨ P m.2.1 := by
    intro α L g hg
    induction L with
    | nil => intro M m hm; exact Or.inl hm
    | cons x L ih =>
      intro M m hm
      rcases ih (fun y hy => hg y (by simp [hy])) (g x M) m hm with h | h
      · exact hg x (by simp) M m h
      · exact Or.inr h
  intro n
  induction n with
  | zero => intro _ _ _ _ N _ m hm; exact Or.inl hm
  | succ n ih =>
    intro st ρ fr tgt N hP m hm
    by_cases hρ : ρ ∈ st
    · simp only [bld, if_pos hρ, List.mem_append, List.mem_singleton] at hm
      rcases hm with h | rfl
      · exact Or.inl h
      · exact Or.inr hP
    rw [bld_succ C n st ρ fr tgt N hρ] at hm
    simp only at hm
    have hm' : m ∈ ((C.chains ρ).foldl (fun M rs => chainStep C n (C.cls ρ ++ st) ρ N.states (N.states + 1) rs M)
        ((C.subs ρ).foldl (fun M S => bld C n (C.cls ρ ++ st) S N.states (N.states + 1) M)
          ⟨N.states + 2, N.moves ++ [(N.states, ρ, N.states + 1)],
            N.eps ++ [(fr, N.states), (N.states + 1, tgt)]⟩)).moves := by
      split_ifs at hm <;> exact hm
    rcases fold _ _ (by
        intro rs hrs M m hm
        have hrs' := hc ρ rs hrs
        simp only [chainStep] at hm
        split_ifs at hm
        · exact Or.inl hm
        · exact ih _ _ _ _ _ hrs'.2 m hm
        · exact ih _ _ _ _ _ hrs'.1 m hm
        · rcases ih _ _ _ _ _ hrs'.2 m hm with h | h
          · rcases ih _ _ _ _ _ hrs'.1 m h with h' | h'
            · exact Or.inl h'
            · exact Or.inr h'
          · exact Or.inr h) _ m hm' with h | h
    · rcases fold _ _ (fun S hS M m hm => ih _ _ _ _ _ (hs ρ S hS) m hm) _ m h with h' | h'
      · simp only [List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | rfl
        · exact Or.inl h'
        · exact Or.inr hP
      · exact Or.inr h'
    · exact Or.inr h

/-! ## The representative configuration -/

/-- The builder's inputs over representatives (preprocess.rs since C10:
`c_sub_roles`, `c_chains_into`, `c_trans`, filtered as `build` filters
them): a call for `ρ` unfolds the non-simple sub-roles of every member, as
representatives, the chains into every member with their roles replaced by
representatives, unless all three fall into `ρ`'s class (transitivity). -/
def repCfg (Rb : RBox Rol) (ns : Rol → Bool) (rep : Rol → Rol) : BCfg Rol where
  cls ρ := [ρ]
  subs ρ := (Rb.sub.filter (fun p => decide (rep p.2 = ρ) && !decide (rep p.1 = ρ) && ns (rep p.1))).map
    (fun p => rep p.1)
  chains ρ := (Rb.chain.filter (fun c => decide (rep c.2.2 = ρ) &&
    !decide (rep c.1 = ρ ∧ rep c.2.1 = ρ))).map (fun c => (rep c.1, rep c.2.1))
  trans ρ := Rb.chain.any (fun c => decide (rep c.1 = ρ ∧ rep c.2.1 = ρ ∧ rep c.2.2 = ρ))

/-- The RBox of representatives. -/
def repRb (Rb : RBox Rol) (rep : Rol → Rol) : RBox Rol :=
  ⟨Rb.sub.map (fun p => (rep p.1, rep p.2)), Rb.chain.map (fun c => (rep c.1, rep c.2.1, rep c.2.2))⟩

/-- What the Rust computation of representatives and non-simple marks
guarantees: a representative is told-equivalent to its role and is its own
representative; the non-simple marks contain every chain target (and so
every transitive role) and are closed upwards along the inclusions. -/
structure RepOK (Rb : RBox Rol) (ns : Rol → Bool) (rep : Rol → Rol) : Prop where
  up : ∀ a, SubR Rb a (rep a)
  down : ∀ a, SubR Rb (rep a) a
  idem : ∀ a, rep (rep a) = rep a
  ns_up : ∀ p ∈ Rb.sub, ns (rep p.1) = true → ns (rep p.2) = true
  ns_chain : ∀ c ∈ Rb.chain, ns (rep c.2.2) = true

theorem gen_mono {S T : Rol} (h : SubR Rb S T) {w : List Rol} (hw : Gen Rb S w) : Gen Rb T w := by
  induction h with
  | refl => exact hw
  | tail _ hbc ih => exact Gen.sub hbc ih

theorem repCfg_ok {ns : Rol → Bool} {rep : Rol → Rol} (h : RepOK Rb ns rep) :
    CfgOK Rb (repCfg Rb ns rep) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ S hS w hw
    simp only [repCfg, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hS
    obtain ⟨⟨u, m⟩, ⟨hp, ⟨hm, _⟩, _⟩, rfl⟩ := hS
    simp only at hm
    subst hm
    exact gen_mono (h.up m) (Gen.sub hp (gen_mono (h.down u) hw))
  · intro ρ r s hrs w₁ w₂ h₁ h₂
    simp only [repCfg, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hrs
    obtain ⟨⟨r', s', t⟩, ⟨hc, ht, _⟩, he⟩ := hrs
    simp only [Prod.mk.injEq] at he ht
    obtain ⟨rfl, rfl⟩ := he
    subst ht
    exact gen_mono (h.up t) (Gen.chain hc (gen_mono (h.down r') h₁) (gen_mono (h.down s') h₂))
  · intro ρ hρ w₁ w₂ h₁ h₂
    simp only [repCfg, List.any_eq_true, decide_eq_true_eq] at hρ
    obtain ⟨⟨r, s, t⟩, hc, hr, hs, ht⟩ := hρ
    simp only at hr hs ht
    subst ht
    exact gen_mono (h.up t) (Gen.chain hc (gen_mono (h.down r) (hr ▸ h₁)) (gen_mono (h.down s) (hs ▸ h₂)))

theorem subR_repRb {rep : Rol → Rol} {ns : Rol → Bool} (h : RepOK Rb ns rep) {a b : Rol}
    (hab : SubR (repRb Rb rep) a b) : SubR Rb a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    simp only [repRb, List.mem_map] at hbc
    obtain ⟨⟨u, v⟩, hp, he⟩ := hbc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ih.trans ((h.down u).trans ((Relation.ReflTransGen.single hp).trans (h.up v)))

theorem gen_repRb {rep : Rol → Rol} {t : Rol} {w : List Rol} (hw : Gen Rb t w) :
    Gen (repRb Rb rep) (rep t) (w.map rep) := by
  induction hw with
  | base R => exact Gen.base _
  | @sub S R w hp _ ih =>
    exact Gen.sub (by simp only [repRb, List.mem_map]; exact ⟨(S, R), hp, rfl⟩) ih
  | @chain r s R w₁ w₂ hp _ _ ih₁ ih₂ =>
    rw [List.map_append]
    exact Gen.chain (by simp only [repRb, List.mem_map]; exact ⟨(r, s, R), hp, rfl⟩) ih₁ ih₂

theorem accW_repRb {rep : Rol → Rol} {ns : Rol → Bool} (h : RepOK Rb ns rep) {A : Aut Rol}
    {p q : ℕ} {w' : List Rol} (hA : AccW (repRb Rb rep) A p w' q) :
    ∀ w, w.map rep = w' → AccW Rb A p w q := by
  induction hA with
  | nil => intro w hw; rw [List.map_eq_nil_iff] at hw; subst hw; exact AccW.nil _
  | eps he _ ih => exact fun w hw => AccW.eps he (ih w hw)
  | @move q q' q₂ S U w' hm hU _ ih =>
    intro w hw
    rcases w with _ | ⟨V, w⟩
    · simp at hw
    simp only [List.map_cons, List.cons.injEq] at hw
    obtain ⟨rfl, hw⟩ := hw
    exact AccW.move hm ((h.up V).trans (subR_repRb h hU)) (ih w hw)

/-- Without a non-simple mark, a role of the representative RBox is simple. -/
theorem simple_repRb {rep : Rol → Rol} {ns : Rol → Bool} (h : RepOK Rb ns rep) :
    ∀ X w, Gen (repRb Rb rep) X w → (∃ S, w = [S]) ∨ (∃ a, X = rep a ∧ ns (rep a) = true) := by
  intro X w hw
  induction hw with
  | base R => exact Or.inl ⟨R, rfl⟩
  | @sub S R w hp _ ih =>
    simp only [repRb, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨⟨u, v⟩, hp, rfl, rfl⟩ := hp
    rcases ih with h' | ⟨a, ha, hn⟩
    · exact Or.inl h'
    · refine Or.inr ⟨v, rfl, h.ns_up _ hp ?_⟩
      have : rep (rep u) = rep (rep a) := by rw [ha]
      rw [h.idem, h.idem] at this
      simpa [this] using hn
  | @chain r s R w₁ w₂ hp _ _ _ _ =>
    simp only [repRb, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨⟨r', s', t⟩, hp, rfl, rfl, rfl⟩ := hp
    exact Or.inr ⟨t, rfl, h.ns_chain _ hp⟩

theorem repCfg_comp {ns : Rol → Bool} {rep : Rol → Rol} (h : RepOK Rb ns rep) :
    CfgComp (repRb Rb rep) (repCfg Rb ns rep) := by
  refine ⟨fun ρ => by simp [repCfg], ?_, ?_, ?_⟩
  · intro ρ m hm
    simp only [repCfg, List.mem_singleton] at hm
    subst hm; exact Relation.ReflTransGen.refl
  · intro ρ S m hp hm
    simp only [repCfg, List.mem_singleton] at hm
    subst hm
    simp only [repRb, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨⟨u, v⟩, hp, rfl, rfl⟩ := hp
    by_cases e : rep u = rep v
    · exact Or.inr (Or.inl (by simp [repCfg, e]))
    by_cases hn : ns (rep u) = true
    · left
      simp only [repCfg, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨(u, v), ⟨hp, ⟨rfl, e⟩, hn⟩, rfl⟩
    · right; right
      intro w hw
      rcases simple_repRb h _ w hw with h' | ⟨a, ha, hna⟩
      · exact h'
      · exfalso; apply hn
        have : rep (rep u) = rep (rep a) := by rw [ha]
        rw [h.idem, h.idem] at this
        simpa [this] using hna
  · intro ρ r s m hp hm
    simp only [repCfg, List.mem_singleton] at hm ⊢
    subst hm
    simp only [repRb, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨⟨r', s', t⟩, hp, rfl, rfl, rfl⟩ := hp
    by_cases e : rep r' = rep t ∧ rep s' = rep t
    · left
      refine ⟨e.1, e.2, ?_⟩
      simp only [repCfg, List.any_eq_true, decide_eq_true_eq]
      exact ⟨(r', s', t), hp, e.1, e.2, rfl⟩
    · right
      refine ⟨?_, e⟩
      have e1 : (if rep r' = rep t then rep t else rep r') = rep r' := by split_ifs with h1 <;> simp [h1]
      have e2 : (if rep s' = rep t then rep t else rep s') = rep s' := by split_ifs with h1 <;> simp [h1]
      rw [e1, e2]
      simp only [repCfg, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨(r', s', t), ⟨hp, rfl, e⟩, rfl⟩

/-- **KM's automaton over representatives meets the three language
conditions when the Rust flag is not set**: for every RBox and every role
`t`, if the unfolding for `rep t` meets no stack (`nc`; by `nc_of_rcut`
this follows from the Rust flag `recursive` being unset, with fuel `|Rol| +
1`), the automaton accepts every word of `t` from `0` to `1`, every move
reads every word of its letter between its states, and every accepted word
is a word of `t`.  No regularity or rank hypothesis. -/
theorem km_rep_lang {ns : Rol → Bool} {rep : Rol → Rol} (h : RepOK Rb ns rep) {n : ℕ} {t : Rol}
    (hnc : nc (repCfg Rb ns rep) n [] (rep t) = true) :
    (∀ w, Gen Rb t w → AccW Rb (kmAut (repCfg Rb ns rep) n (rep t)) 0 w 1) ∧
      (∀ m ∈ (kmAut (repCfg Rb ns rep) n (rep t)).moves, ∀ w, Gen Rb m.2.1 w →
        AccW Rb (kmAut (repCfg Rb ns rep) n (rep t)) m.1 w m.2.2) ∧
      (∀ w, AccW Rb (kmAut (repCfg Rb ns rep) n (rep t)) 0 w 1 → Gen Rb t w) := by
  have hC := repCfg_comp h
  refine ⟨fun w hw => ?_, fun m hm w hw => ?_, fun w hw => ?_⟩
  · have := (bld_comp_nc hC n [] (rep t) 0 1 ⟨2, [], []⟩ hnc (w.map rep) (gen_repRb hw)).2
    exact accW_repRb h this w rfl
  · have hfix : rep m.2.1 = m.2.1 := by
      rcases bld_letters (repCfg Rb ns rep) (fun σ => rep σ = σ)
          (fun ρ S hS => by
            simp only [repCfg, List.mem_map] at hS
            obtain ⟨p, _, rfl⟩ := hS; exact h.idem _)
          (fun ρ rs hrs => by
            simp only [repCfg, List.mem_map] at hrs
            obtain ⟨c, _, rfl⟩ := hrs; exact ⟨h.idem _, h.idem _⟩)
          n [] (rep t) 0 1 ⟨2, [], []⟩ (h.idem t) m hm with h' | h'
      · simp at h'
      · exact h'
    rcases bld_moves_nc hC n [] (rep t) 0 1 ⟨2, [], []⟩ hnc m hm with h' | h'
    · simp at h'
    · have := h' (w.map rep) (hfix ▸ gen_repRb hw)
      exact accW_repRb h this w rfl
  · exact gen_mono (h.down t) (bld_sound (repCfg_ok h) n (rep t) w hw)

/-! ## Witnesses -/

set_option maxRecDepth 100000

/-- Probe `eqv1` (`R ⊑ S`, `S ⊑ R`, `Trans(S)`, `P ∘ Q ⊑ R`; roles `R S P Q`
= `0 1 2 3`): representative of `S` is `R`, `R` and `S` non-simple. -/
def eqv1Rb : RBox (Fin 4) := ⟨[(0, 1), (1, 0)], [(1, 1, 1), (2, 3, 0)]⟩
def eqv1Rep : Fin 4 → Fin 4 := fun ρ => if ρ = 1 then 0 else ρ
def eqv1Ns : Fin 4 → Bool := fun ρ => decide (ρ.val < 2)

theorem eqv1_ok : RepOK eqv1Rb eqv1Ns eqv1Rep := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro a
    by_cases e : a = 1
    · subst e; exact Relation.ReflTransGen.single (by decide)
    · simp only [eqv1Rep, if_neg e]; exact Relation.ReflTransGen.refl
  · intro a
    by_cases e : a = 1
    · subst e; exact Relation.ReflTransGen.single (by decide)
    · simp only [eqv1Rep, if_neg e]; exact Relation.ReflTransGen.refl

/-- The Rust flag is not set for `eqv1` (fuel `|Rol| + 1 = 5`). -/
theorem eqv1_nc : nc (repCfg eqv1Rb eqv1Ns eqv1Rep) 5 [] (eqv1Rep 0) = true := by decide +kernel

theorem eqv1_rcut : rcut (repCfg eqv1Rb eqv1Ns eqv1Rep) 5 [] (eqv1Rep 0) = false := by decide +kernel

/-- Non-vacuity of `km_rep_lang`: on `eqv1` all three conditions hold for
the consumer role `R`, and in particular `P Q P Q` (the word the old builder
missed) is accepted. -/
theorem nv_km_rep_lang :
    (∀ w, Gen eqv1Rb 0 w → AccW eqv1Rb (kmAut (repCfg eqv1Rb eqv1Ns eqv1Rep) 5 (eqv1Rep 0)) 0 w 1) ∧
      AccW eqv1Rb (kmAut (repCfg eqv1Rb eqv1Ns eqv1Rep) 5 (eqv1Rep 0)) 0 [2, 3, 2, 3] 1 := by
  have h := km_rep_lang eqv1_ok eqv1_nc
  refine ⟨h.1, h.1 _ ?_⟩
  have hPQ : Gen eqv1Rb 0 [2, 3] := Gen.chain (by simp [eqv1Rb]) (Gen.base 2) (Gen.base 3)
  have hS : Gen eqv1Rb 1 [2, 3] := Gen.sub (by simp [eqv1Rb]) hPQ
  have := Gen.sub (S := 1) (R := 0) (by simp [eqv1Rb]) (Gen.chain (S₁ := 1) (S₂ := 1) (by simp [eqv1Rb]) hS hS)
  simpa using this

/-- C8 (`a ∘ b ⊑ x`, `x ⊑ c`, `c ∘ d ⊑ y`, `y ⊑ a`; roles `a b x c d y` =
`0 … 5`): KM's regularity check (frontend/conformance/roles.rs) accepts it,
and the unfolding of `x` meets `x` again through the chain operand `a`, so
the flag is set and the consumer is not encoded.  No rank as in `bld_comp`
exists: `x` unfolds `a` (a chain operand), `a` unfolds `y`, `y` unfolds `c`,
`c` unfolds `x`. -/
def c8Rb : RBox (Fin 6) := ⟨[(2, 3), (5, 0)], [(0, 1, 2), (3, 4, 5)]⟩
def c8Ns : Fin 6 → Bool := fun ρ => decide (ρ = 0 ∨ ρ = 2 ∨ ρ = 3 ∨ ρ = 5)

theorem c8_ok : RepOK c8Rb c8Ns id := by
  refine ⟨fun _ => Relation.ReflTransGen.refl, fun _ => Relation.ReflTransGen.refl, fun _ => rfl,
    by decide, by decide⟩

theorem c8_cut : rcut (repCfg c8Rb c8Ns id) 7 [] 2 = true ∧ nc (repCfg c8Rb c8Ns id) 7 [] 2 = false := by
  decide +kernel

theorem c8_no_rank : ¬ ∃ rk : Fin 6 → ℕ, ∀ ρ σ, Dep (repCfg c8Rb c8Ns id) ρ σ → rk σ < rk ρ := by
  rintro ⟨rk, hrk⟩
  have h1 := hrk 2 0 (Or.inr ⟨(0, 1), by decide, Or.inl rfl, by decide⟩)
  have h2 := hrk 0 5 (Or.inl (by decide))
  have h3 := hrk 5 3 (Or.inr ⟨(3, 4), by decide, Or.inl rfl, by decide⟩)
  have h4 := hrk 3 2 (Or.inl (by decide))
  omega

end ContextCalculus.CBAlg.FrontRIA
