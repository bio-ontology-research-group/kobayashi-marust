import ContextCalculus.SROIQ.ChainNominalWithListing
import ContextCalculus.SROIQ.ChainSelf
import ContextCalculus.SRIQN.Self

/-!
# Self clause transport with an arbitrary finite role-state listing

Old concept names are preserved. Positive Self constraints transport
through both model maps; negative Self constraints require the existing
simple-role premise. Initial states and closure come from the chosen
listing, allowing the proved uncapped rank-synthesis construction.
-/

namespace ContextCalculus.SROIQ.Proc.WithListing

open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQN (DOntology dbase dnoms ConsistentDS SClause satS NomAt)

variable {n m p q : Nat}
variable {listing : RT m → List (Stack (Fin m))}

/-- The self clauses on the old names of the chain encoding. -/
def liftSC (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) (SC : List (SClause (Fin n) (Fin m))) :
    List (SClause (Fin (n + kCD (listing := listing) O)) (Fin m)) :=
  SC.map (SClause.mapC (Fin.castAdd _))

/-- `liftSC` without evaluating the number of fresh names (stage C3e: as an
argument of `Fin.castAdd` it was computed again wherever the lifted
clauses were used). -/
def liftSCF (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) (SC : List (SClause (Fin n) (Fin m))) :
    List (SClause (Fin (n + kCD (listing := listing) O)) (Fin m)) :=
  SC.map (SClause.mapC fun a => ⟨a.val, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right _ _)⟩)

@[csimp] theorem liftSC_eq_F : @liftSC = @liftSCF := by
  funext n m p q listing O SC
  rfl

/-- **Chain elimination keeps consistency with self clauses.** -/
theorem consistentDS_encChainDN (hinit : ∀ S, [(S, false)] ∈ listing S) {Θ : SRIQD.DataTheory (Fin q)}
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)} {SC : List (SClause (Fin n) (Fin m))}
    (h : CondCD (listing := listing) O) (hs : SelfSimple O SC) :
    ConsistentDS Θ O SC ↔ ConsistentDS Θ (encChainDN (listing := listing) O) (liftSC (listing := listing) O SC) := by
  constructor
  · rintro ⟨D, V, hD, atom, hΘ, I, hI, hn, hS⟩
    refine ⟨D, V, hD, atom, hΘ, _, by rw [dbase_encChainDN (listing := listing)]; exact models_encChainQD_up (listing := listing) hI,
      fun a' ha' => ?_, fun sc' hsc' => ?_⟩
    · rw [dnoms_encChainDN (listing := listing)] at ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨x, hx⟩ := hn a ha
      exact ⟨x, fun y => (upC_old (listing := listing) I.toInterp a y).trans (hx y)⟩
    · obtain ⟨sc, hsc, rfl⟩ := List.mem_map.1 hsc'
      have := hS sc hsc
      cases sc with
      | selfR body R =>
        intro x hx
        rw [upC_rt (listing := listing)]
        exact this x fun a ha => (upC_old (listing := listing) I.toInterp a x).1 (hx _ (List.mem_map_of_mem ha))
      | selfL R head =>
        intro x hx
        rw [upC_rt (listing := listing)] at hx
        obtain ⟨b, hb, hbx⟩ := this x hx
        exact ⟨_, List.mem_map_of_mem hb, (upC_old (listing := listing) I.toInterp b x).2 hbx⟩
  · rintro ⟨D, V, hD, atom, hΘ, J, hJ, hn, hS⟩
    rw [dbase_encChainDN (listing := listing)] at hJ
    have hJo : SRIQ.models J.toInterp (encChain (listing := listing) (SRIQD.objPart (dbase O))) := by
      have := (SRIQD.models_iff.1 hJ).1
      rwa [objPart_encChainQD (listing := listing)] at this
    refine ⟨D, V, hD, atom, hΘ, _, models_encChainQD_down (listing := listing) hinit h hJ, fun a ha => ?_, fun sc hsc => ?_⟩
    · exact hn (Fin.castAdd _ a) (by rw [dnoms_encChainDN (listing := listing)]; exact List.mem_map_of_mem ha)
    · have := hS _ (List.mem_map_of_mem (f := SClause.mapC (Fin.castAdd _)) hsc)
      cases sc with
      | selfR body R =>
        intro x hx
        have h1 := this x fun a' ha' => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
          exact (downC_old (listing := listing) J.toInterp a x).1 (hx a ha)
        exact (downC_rt (listing := listing) R x x).2 ⟨[R], gen_self R, (path_single _ R x x).2 h1⟩
      | selfL R head =>
        intro x hx
        have h1 := (downC_rt_simple (listing := listing) hJo (hs R head hsc) x x).1 hx
        obtain ⟨b', hb', hbx⟩ := this x h1
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact ⟨b, hb, hbx⟩

end ContextCalculus.SROIQ.Proc.WithListing

#print axioms ContextCalculus.SROIQ.Proc.WithListing.consistentDS_encChainDN
