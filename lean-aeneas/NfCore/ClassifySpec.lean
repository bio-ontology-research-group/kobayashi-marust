import NfCore.Classify

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore
open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

theorem lu0 : (0#u32).val = 0 := rfl
theorem lu1 : (1#u32).val = 1 := rfl
theorem ls0 : (0#usize).val = 0 := rfl
theorem ls1 : (1#usize).val = 1 := rfl
theorem ls2 : (2#usize).val = 2 := rfl

theorem iff_true_mp {P : Prop} (h : true = true ↔ P) : P := h.mp rfl

macro "leafc" : tactic => `(tactic| first
  | (subst_vars; scalar_tac)
  | (subst_vars; simp only [gv0, gv1, gv2, gv3, gv4, gv5, gv6, gv7]; done)
  | (subst_vars; simp only [gv0, gv1, gv2, gv3, gv4, gv5, gv6, gv7]; scalar_tac)
  | (subst_vars; simp only [gv0, gv1, gv2, gv3, gv4, gv5, gv6, gv7]; apply iff_true_mp; assumption)
  | (subst_vars; simp_all [UScalar.eq_equiv]; done))

set_option maxHeartbeats 4000000 in
theorem classify_spec (atoms : Slice At) (b0 b1 h1 : Usize)
    (h01 : b0.val ≤ b1.val) (h12 : b1.val ≤ h1.val) (hl : h1.val ≤ atoms.val.length) :
    nf_classify atoms b0 b1 h1 ⦃ code => CodeOK atoms.val b0.val b1.val h1.val code ⦄ := by
  unfold nf_classify
  step*
  all_goals first
    | exact codeok_zero
    | skip
  next =>
    apply (config := { newGoals := .all }) leaf3
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf4
    case hk0 => scalar_tac
    case hall =>
      subst_vars
      simp only [gv3]
      exact b2_post.mp rfl
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf1
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf2
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf5
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf6
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf7
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf8
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf9a
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf9b
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf10
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf11
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf12
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf13a
    all_goals leafc
  next =>
    apply (config := { newGoals := .all }) leaf13b
    all_goals leafc

end NfCore
