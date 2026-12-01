import ContextCalculus.KoncludeHT.NFrag
import ContextCalculus.KoncludeHT.NReq

/-!
# Dichotomy and exact decision of the SHOIQ + Self search, given termination

The search relation restricted to clash-free states (`NNextC`: Konclude
stops a branch at its first clash; the unrestricted relation has infinite
runs, `nnext_not_acc`).  From every state from which `NNextC` terminates the
search closes or reaches a complete clash-free state (`n_decide`); so over
the fragment the search decides OWL consistency of TBox plus ABox exactly
(`owl_frag_exact`).  Termination of `NNextC` itself is open.
-/

namespace ContextCalculus.KoncludeHT

open NS

/-- One rule application to a state that does not clash. -/
def NNextC (T : XTerm) (cl : List XS) (S S' : NS) : Prop := ¬ S.Clash T.rias ∧ NNext T cl S S'

/-- The search reaches a complete clash-free state. -/
def NOpens (T : XTerm) (cl : List XS) (S : NS) : Prop :=
  ∃ S', Relation.ReflTransGen (NNextC T cl) S S' ∧ NComplete T cl S' ∧ ¬ S'.Clash T.rias

theorem nnextC_reach {T : XTerm} {cl : List XS} {S S' : NS}
    (h : Relation.ReflTransGen (NNextC T cl) S S') : Relation.ReflTransGen (NNext T cl) S S' :=
  h.mono fun _ _ h => h.2

/-- **Dichotomy**: wherever the clash-free search terminates, it closes or
reaches a complete clash-free state. -/
theorem n_decide {T : XTerm} {cl : List XS} {S : NS}
    (h : Acc (fun S' S => NNextC T cl S S') S) : NCloses T cl S ∨ NOpens T cl S := by
  induction h with
  | intro S _ ih =>
      by_cases hc : S.Clash T.rias
      · exact Or.inl (NCloses.clash hc)
      by_cases hcomp : NComplete T cl S
      · exact Or.inr ⟨S, Relation.ReflTransGen.refl, hcomp, hc⟩
      obtain ⟨Gs, hs⟩ := not_not.1 hcomp
      by_cases hall : ∀ S' ∈ Gs, NCloses T cl S'
      · exact Or.inl (NCloses.step hs hall)
      push_neg at hall
      obtain ⟨S', hS', hno⟩ := hall
      rcases ih S' ⟨hc, Gs, hs, hS'⟩ with h' | ⟨S'', hr, hcomp', hc'⟩
      · exact absurd h' hno
      · exact Or.inr ⟨S'', Relation.ReflTransGen.head ⟨hc, Gs, hs, hS'⟩ hr, hcomp', hc'⟩

theorem n_not_closes_and_opens {T : XTerm} {O : XTBox} (hT : XSound T O) {cl : List XS}
    {A : XABox} {inds : List Nat} {i₀ : Nat} (hi₀ : i₀ ∈ inds) (hside : NSide T cl inds A)
    (hch : T.chains = []) (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hcl : NCloses T cl (NS.init A inds)) (ho : NOpens T cl (NS.init A inds)) : False := by
  obtain ⟨S, hr, hc, hnc⟩ := ho
  obtain ⟨D, I, hO, hA, -⟩ := n_consistent_of_complete hside.closed (nnextC_reach hr) hc hnc hi₀
    hside.noW hside.selfS hside.simple hside.nom hside.nomCl hch hcomp
    hside.types hside.roles hside.diff
  exact n_inconsistent_of_closes hT hcl ⟨D, I, hO, hA⟩

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Exact SHOIQ + Self consistency, given termination.**  For a TBox in
the fragment and an ABox over `inds`, if the clash-free search terminates
from the initial state, it closes exactly when TBox plus ABox are
OWL-inconsistent. -/
theorem owl_frag_exact {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hacc : Acc (fun S' S => NNextC (xtop O) (nclFrag O A inds E) S S') (NS.init A inds)) :
    NCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A) := by
  constructor
  · exact owl_n_inconsistent (xtop_sound O)
  · intro hinc
    rcases n_decide hacc with h | ⟨S, hr, hc, hnc⟩
    · exact h
    · exact absurd hinc (owl_frag_consistent hcn hrn hinm hO hE htypes hroles hdiff hi₀
        (nnextC_reach hr) hc hnc)

end ToOWL

end ContextCalculus.KoncludeHT
