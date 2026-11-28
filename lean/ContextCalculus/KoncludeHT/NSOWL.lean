import ContextCalculus.KoncludeHT.NInvStep
import ContextCalculus.KoncludeHT.NOWL
import ContextCalculus.KoncludeHT.XOWLLink

/-!
# The SHOIQ + Self search against OWL semantics

Over the TOP encoding `xtop O` (or any sound encoding for the negative
direction): a closed search proves the OWL translation of TBox plus ABox
inconsistent (`owl_n_inconsistent`); a complete clash-free reachable state
proves it consistent (`owl_n_consistent`) and refutes every subsumption
`A ⊑ B` with `A` but not `B` at an unblocked node (`owl_n_nonsubsumption`).
-/

namespace ContextCalculus.KoncludeHT

open NS

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

/-- The side conditions of `n_consistent_of_complete` on the closure. -/
structure NSide (T : XTerm) (cl : List XS) (inds : List Nat) (A : XABox) : Prop where
  closed : NClosed T cl
  noW : ∀ s ∈ cl, s.NoW
  selfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r
  simple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r
  nom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds
  nomCl : ∀ i ∈ inds, (⟨.nom i, false⟩ : XS) ∈ cl
  types : ∀ p ∈ A.types, p.1 ∈ inds ∧ (⟨p.2, false⟩ : XS) ∈ cl
  roles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds ∧ SelfOK cl p.1
  diff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds

/-- **Soundness against OWL**: a closed SHOIQ + Self search proves the
OWL translation of TBox plus ABox inconsistent. -/
theorem owl_n_inconsistent {T : XTerm} {O : XTBox} (hT : XSound T O) {cl : List XS}
    {A : XABox} {inds : List Nat} (h : NCloses T cl (NS.init A inds)) :
    OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro Dm Domain _ J hJ
  obtain ⟨h1, h2⟩ := xofOWL_models J hJ
  exact n_inconsistent_of_closes hT h ⟨Domain, _, h1, h2⟩

include hcn hrn hinm in
/-- **Completeness against OWL**: a complete clash-free reachable state of
the search over the TOP encoding proves TBox plus ABox OWL-consistent. -/
theorem owl_n_consistent {O : XTBox} {cl : List XS} {A : XABox} {inds : List Nat} {i₀ : Nat}
    (hi₀ : i₀ ∈ inds) (hside : NSide (xtop O) cl inds A) (hch : O.chains = []) {S : NS}
    (hreach : Relation.ReflTransGen (NNext (xtop O) cl) (NS.init A inds) S)
    (hcomp : NComplete (xtop O) cl S) (hnc : ¬ S.Clash (xtop O).rias) :
    ¬ OWL.Inconsistent (O.toOWL cn rn inm A) := by
  intro hinc
  have hI := NReach.ninv (inds := inds) (A := A) hside.closed hreach
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
  obtain ⟨D, I, hO, hA, hx⟩ := n_consistent_of_complete hside.closed hreach hcomp hnc hi₀
    hside.noW hside.selfS hside.simple hside.nom hside.nomCl hch (xtop_complete O)
    hside.types hside.roles hside.diff
  have ha := (hI.indA i₀ hi₀)
  obtain ⟨d, -⟩ := hx _ ha.1 (NS.not_blk_short (by omega))
  exact @hinc OWL.DatatypeMap.trivial D ⟨d⟩ _ (xtoOWL_modelA hcn hrn hinm I d hO hA)

include hcn hrn hinm in
/-- **Non-subsumption against OWL** read off a complete clash-free reachable
state at an unblocked node. -/
theorem owl_n_nonsubsumption {O : XTBox} {cl : List XS} {A : XABox} {inds : List Nat}
    {i₀ : Nat} (hi₀ : i₀ ∈ inds) (hside : NSide (xtop O) cl inds A) (hch : O.chains = [])
    {S : NS} (hreach : Relation.ReflTransGen (NNext (xtop O) cl) (NS.init A inds) S)
    (hcomp : NComplete (xtop O) cl S) (hnc : ¬ S.Clash (xtop O).rias)
    {x : QNode} (hx : x ∈ S.alive) (hxb : ¬ S.Blk x) {a b : Nat}
    (ha : (⟨.atom a, false⟩ : XS) ∈ S.label x) (hb : (⟨.atom b, false⟩ : XS) ∉ S.label x) :
    ¬ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b) := by
  intro hent
  obtain ⟨D, I, hO, hA, hmod⟩ := n_consistent_of_complete hside.closed hreach hcomp hnc hi₀
    hside.noW hside.selfS hside.simple hside.nom hside.nomCl hch (xtop_complete O)
    hside.types hside.roles hside.diff
  obtain ⟨d, -, hat⟩ := hmod x hx hxb
  have hm := xtoOWL_modelA hcn hrn hinm I d hO hA
  obtain ⟨b', hb', hdb⟩ := @hent OWL.DatatypeMap.trivial D ⟨d⟩ _ hm d ⟨a, rfl, (hat a).2 ha⟩
  rw [hcn hb'] at hdb
  exact hb ((hat b).1 hdb)

end ToOWL

end ContextCalculus.KoncludeHT
