import ContextCalculus.KoncludeHT.NClosure

/-!
# A syntactic fragment condition for the SHOIQ + Self search

`XTBox.ShoiqFrag O inds`: no role chains, and every subconcept of every GCI
is free of automaton states, puts cardinality restrictions and `Self` only
on simple roles, and mentions only nominals among `inds`.  For such a TBox,
the closure `nclOf (xcl (xtop O) (nE A inds E)) (A.roles.map (·.1))` meets
every side condition of the SHOIQ + Self completeness theorems
(`nside_frag`), so `owl_n_consistent` and `owl_n_nonsubsumption` hold with
no hypothesis beyond the fragment (`owl_frag_consistent`,
`owl_frag_nonsubsumption`).
-/

namespace ContextCalculus.KoncludeHT

/-- A subconcept allowed in the SHOIQ + Self search. -/
def XC.ShoiqOK (T : XTerm) (inds : List Nat) (d : XC) : Prop :=
  (match d with | .allw _ _ => False | _ => True) ∧
  (∀ n r c, (d = .atMost n r c ∨ d = .atLeast n r c) → Simple T r) ∧
  (∀ r, d = .self r → Simple T r) ∧ (∀ i, d = .nom i → i ∈ inds)

/-- The SHOIQ + Self fragment condition on a TBox over the individuals
`inds`. -/
def XTBox.ShoiqFrag (O : XTBox) (inds : List Nat) : Prop :=
  O.chains = [] ∧ ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans,
    d.ShoiqOK (xtop O) inds

/-- The test concepts of the search: the nominal of every individual, the
asserted types, and the extra concepts `E` (e.g. `A ⊓ ¬B`'s atoms). -/
def nE (A : XABox) (inds : List Nat) (E : List XC) : List XC :=
  inds.map XC.nom ++ A.types.map (·.2) ++ E

/-- The closure used with the fragment. -/
def nclFrag (O : XTBox) (A : XABox) (inds : List Nat) (E : List XC) : List XS :=
  nclOf (xcl (xtop O) (nE A inds E)) (A.roles.map (·.1))

theorem shoiqOK_top (T : XTerm) (inds : List Nat) : XC.ShoiqOK T inds .top :=
  ⟨trivial, by simp, by simp, by simp⟩

theorem frag_cl {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds) :
    ∀ s ∈ xcl (xtop O) (nE A inds E), s.c.ShoiqOK (xtop O) inds := by
  intro s hs
  obtain ⟨e, he, hse⟩ := mem_xcl.1 hs
  have htr : (xtop O).trans = O.trans := rfl
  rw [htr] at hse
  simp only [xbase, nE, xtop, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    false_and, exists_false, or_false] at he
  rcases he with ((rfl | (⟨i, hi, rfl⟩ | h) | h) | ⟨ρ, ⟨g, hg, rfl⟩, rfl⟩)
  · simp [XC.xsubs] at hse; rw [hse]; exact shoiqOK_top _ _
  · simp [XC.xsubs] at hse; rw [hse]
    exact ⟨trivial, by simp, by simp, by rintro j ⟨⟩; exact hi⟩
  · obtain ⟨p, hp, rfl⟩ := h
    exact hE _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)) _ hse
  · exact hE _ (List.mem_append_right _ h) _ hse
  · simp only [XC.xsubs, List.mem_cons, List.mem_append] at hse
    rcases hse with h | (h | h) | h
    · rw [h]; exact ⟨trivial, by simp, by simp, by simp⟩
    · rw [h]; exact ⟨trivial, by simp, by simp, by simp⟩
    · exact hO.2 g hg _ (List.mem_append_left _ h)
    · exact hO.2 g hg _ (List.mem_append_right _ h)

/-- **The fragment discharges the closure conditions.** -/
theorem nside_frag {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    NSide (xtop O) (nclFrag O A inds E) inds A := by
  have key := frag_cl hO hE
  refine nside_nclOf (xcl_closed _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdiff
  · intro s hs
    have := (key s hs).1
    unfold XS.NoW; exact this
  · intro r hs
    exact (key _ hs).2.2.1 r rfl
  · intro s hs n r c hp
    have k2 := (key s hs).2.1
    rcases s with ⟨c', b⟩
    cases c' <;> cases b <;> simp [XS.atMostPart] at hp
    · rename_i m _ _
      cases m with
      | zero => simp at hp
      | succ m => simp at hp; obtain ⟨rfl, rfl, rfl⟩ := hp; exact k2 _ _ _ (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hp; exact k2 _ _ _ (Or.inl rfl)
  · intro i b hs
    exact (key _ hs).2.2.2 i rfl
  · intro i hi
    exact xcl_base (by simp [xbase, nE, hi]) _
  · intro p hp
    exact ⟨htypes p hp, xcl_base (by
      unfold xbase nE
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)))))) _⟩
  · intro p hp
    exact ⟨(hroles p hp).1, (hroles p hp).2, List.mem_map.2 ⟨p, hp, rfl⟩⟩

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **OWL consistency from the search, for every SHOIQ + Self TBox.**  A
complete clash-free state reachable from the initial state of the ABox
proves TBox plus ABox consistent under the OWL 2 direct semantics. -/
theorem owl_frag_consistent {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) {S : NS}
    (hreach : Relation.ReflTransGen (NNext (xtop O) (nclFrag O A inds E)) (NS.init A inds) S)
    (hcomp : NComplete (xtop O) (nclFrag O A inds E) S) (hnc : ¬ S.Clash (xtop O).rias) :
    ¬ OWL.Inconsistent (O.toOWL cn rn inm A) :=
  owl_n_consistent hcn hrn hinm hi₀ (nside_frag hO hE htypes hroles hdiff) hO.1 hreach hcomp hnc

include hcn hrn hinm in
/-- **OWL non-subsumption from the search, for every SHOIQ + Self TBox.** -/
theorem owl_frag_nonsubsumption {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) {S : NS}
    (hreach : Relation.ReflTransGen (NNext (xtop O) (nclFrag O A inds E)) (NS.init A inds) S)
    (hcomp : NComplete (xtop O) (nclFrag O A inds E) S) (hnc : ¬ S.Clash (xtop O).rias)
    {x : QNode} (hx : x ∈ S.alive) (hxb : ¬ S.Blk x) {a b : Nat}
    (ha : (⟨.atom a, false⟩ : XS) ∈ S.label x) (hb : (⟨.atom b, false⟩ : XS) ∉ S.label x) :
    ¬ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b) :=
  owl_n_nonsubsumption hcn hrn hinm hi₀ (nside_frag hO hE htypes hroles hdiff) hO.1 hreach
    hcomp hnc hx hxb ha hb

end ToOWL

end ContextCalculus.KoncludeHT
