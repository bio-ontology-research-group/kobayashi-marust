import ContextCalculus.CBAlg.FrontNomR
import ContextCalculus.CBAlg.NVCertE
import ContextCalculus.CBAlg.NVCertR

/-!
# Non-vacuity of `FrontNom`

`nvN`: the source `A ⊑ ∃r.{o}` with the proxy `N` (= 1) of `{o}`, KM's
clauses `A → Q`, `Q → r(x, f(x))`, `Q → N(f(x))` with the definer `Q` (= 2)
read as `∃r.N` and owner of `f`.  `frontOK` accepts it (`nv_frontOK`); `Op`
adds the uniformity clauses `N ∧ A → ⊥`, `N ∧ Q → ⊥` (`τ N = {N}`); every
clause is merge-safe, `Op` has a model with `N` nonempty, so `NomOK` holds
(`nv_nomOK`) and the readouts apply (`nv_front_entailsNom`,
`nv_front_consistentNom`).  `Op` is consistent (`nv_consistent`), so the
source is consistent with the nominal semantics.  The readouts over the
transitive and the `__ria__` paths apply to the witnesses `nvT` and `nvR` of
those paths (`nv_front_entailsTNom`, `nv_front_entailsRNom`; no proxy).
-/

namespace ContextCalculus.CBAlg.FrontNom.NV

open ContextCalculus.CBAlg ContextCalculus.CBAlg.FrontCheck ContextCalculus.CBAlg.FrontNom

abbrev A : Fin 3 := 0
abbrev N : Fin 3 := 1
abbrev Q : Fin 3 := 2
abbrev r : Fin 1 := 0
abbrev f : Fin 1 := 0

def nvN : FIn (Fin 1) (Fin 3) (Fin 1) where
  S := #[.sub (.atom A) (.ex (.nm r) (.atom N))]
  O := #[⟨[.cx A], [.cx Q]⟩, ⟨[.cx Q], [.out r (.f f)]⟩, ⟨[.cx Q], [.cn N (.f f)]⟩]
  psi := fun c => if c = Q then some (.ex (.nm r) (.atom N)) else none
  owner := fun _ => some (Q, .nm r, .atom N)
  shint := #[[0], [], []]
  chint := #[[.cl 0, .sk 1 [2]]]
  fuel := 4

theorem nv_frontOK : frontOK nvN = true := by decide +kernel

def opN : List (OClause (Fin 1) (Fin 3) (Fin 1)) := nvN.O.toList ++ [uCl N A, uCl N Q]

def tauN : Fin 3 → Fin 3 → Bool := fun _ P => P == N

theorem nv_ms : ∀ oc ∈ opN, msB oc = true := by
  intro oc hoc
  simp only [opN, nvN, uCl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with (rfl | rfl | rfl) | rfl | rfl <;> decide

/-- `N` true at one point, nothing else. -/
def I0 : Interp (Fin 1) (Fin 3) (Fin 1) Unit := ⟨fun c _ => c = N, fun _ _ _ => False, fun _ _ => ()⟩

theorem I0_model : Model I0 opN := by
  intro oc hoc d e hb
  simp only [opN, nvN, uCl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with (rfl | rfl | rfl) | rfl | rfl <;>
    simp [holdsO, I0] at hb <;> exact absurd hb (by decide)

theorem nv_ne : ∀ n ∈ [N], ¬ Unsat opN n := by
  intro n hn hU
  simp only [List.mem_singleton] at hn
  subst hn
  exact hU Unit I0 I0_model () rfl

theorem nv_nomOK : NomOK nvN.O.toList opN [N] tauN := by
  refine NomOK.of_clauses nvN.O.toList opN [N] tauN (fun oc hoc => List.mem_append_left _ hoc) nv_ms
    ?_ ?_ nv_ne
  · intro n hn P hP
    simp only [List.mem_singleton] at hn
    subst hn
    simp only [tauN, beq_iff_eq] at hP
    subst hP
    exact fun _ _ _ _ h => h
  · intro n hn P hP
    simp only [List.mem_singleton] at hn
    subst hn
    simp only [opN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    right
    fin_cases P
    · left; rfl
    · simp [tauN] at hP
    · right; rfl

theorem nv_front_entailsNom :
    (Entails nvN.O.toList A A → DEntailsN nvN.S.toList [N] A A) ∧
      (DEntailsN nvN.S.toList [N] A A → Entails opN A A) :=
  front_entailsNom nv_frontOK nv_nomOK (by decide) (by decide)

theorem nv_consistent : Consistent opN := ⟨Unit, I0, ⟨()⟩, I0_model⟩

theorem nv_front_consistentNom : DConsistentN nvN.S.toList [N] :=
  (front_consistentNom nv_frontOK nv_nomOK).1 nv_consistent

def oT : List (OClause (Fin 1) (Fin 2) (Fin 1)) :=
  [⟨[.cn 0 (.z 0), .out 0 (.z 0)], [.cx 1]⟩, ⟨[.cn 1 (.z 0), .out 0 (.z 0)], [.cx 1]⟩]

theorem nvT_nomOK : NomOK oT oT [] (fun _ _ => true) :=
  ⟨fun _ h => h, by decide, fun _ _ _ n hn => absurd hn (List.not_mem_nil), fun n hn => absurd hn (List.not_mem_nil)⟩

theorem nv_front_entailsTNom :
    (Entails oT 0 0 → DEntailsTN CheckE.NV.nvT.fi.S.toList CheckE.NV.nvT.Fs CheckE.NV.nvT.Ts [] 0 0) ∧
      (DEntailsTN CheckE.NV.nvT.fi.S.toList CheckE.NV.nvT.Fs CheckE.NV.nvT.Ts [] 0 0 → Entails oT 0 0) :=
  front_entailsTNom CheckE.NV.nv_frontOKT rfl nvT_nomOK (by decide) (by decide)

theorem nvR_nomOK : NomOK FrontCheck.NVR.ocs FrontCheck.NVR.ocs [] (fun _ _ => true) :=
  ⟨fun _ h => h, by decide, fun _ _ _ n hn => absurd hn (List.not_mem_nil), fun n hn => absurd hn (List.not_mem_nil)⟩

theorem nv_front_entailsRNom :
    (Entails FrontCheck.NVR.ocs 0 0 → DEntailsRN FrontCheck.NVR.nvR.t.fi.S.toList FrontCheck.NVR.nvR.t.Fs
        FrontCheck.NVR.nvR.t.Ts FrontCheck.NVR.nvR.Ch [] 0 0) ∧
      (DEntailsRN FrontCheck.NVR.nvR.t.fi.S.toList FrontCheck.NVR.nvR.t.Fs FrontCheck.NVR.nvR.t.Ts
        FrontCheck.NVR.nvR.Ch [] 0 0 → Entails FrontCheck.NVR.ocs 0 0) :=
  front_entailsRNom FrontCheck.NVR.nv_frontOKR rfl nvR_nomOK (by decide) (by decide)

end ContextCalculus.CBAlg.FrontNom.NV
