import ContextCalculus.KoncludeHT.XClosure

/-!
# KP-set classification for SHIQ

The bridge's per-subject answer over the SHIQ search: the subject test
`{A}` closes (unsatisfiable), or it reaches a complete clash-free state whose
root label filters the candidates (absent named classes are refuted), and
each remaining candidate `B` is verified by the test `A ⊓ ¬B`.
`qanswer_exact`: every such answer is exact against OWL semantics;
`qanswer_exists`: every subject has one (the searches terminate).
-/

namespace ContextCalculus.KoncludeHT

variable {cn rn inm : Nat → OWL.IRI}

abbrev qcl (O : XTBox) (Q : List Nat) : List XS := xcl (xtop O) (Q.map .atom)

def QAnswer (O : XTBox) (Q : List Nat) (a : Nat) (unsat : Bool) (subs : Nat → Prop) : Prop :=
  (unsat = true ∧ QCloses (xtop O) (qcl O Q) (QS.init {⟨.atom a, false⟩})) ∨
  (unsat = false ∧ ∃ S, Relation.ReflTransGen (QNext (xtop O) (qcl O Q))
      (QS.init {⟨.atom a, false⟩}) S ∧ QComplete (xtop O) (qcl O Q) S ∧
      ¬ S.Clash (xtop O).rias ∧ QAll (xtop O) (qcl O Q) S ∧
      ∀ b ∈ Q, subs b ↔ ((⟨.atom b, false⟩ : XS) ∈ S.label [] ∧
        QCloses (xtop O) (qcl O Q) (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩})))

theorem qcl_atom {O : XTBox} {Q : List Nat} {a : Nat} (ha : a ∈ Q) (b : Bool) :
    (⟨.atom a, b⟩ : XS) ∈ qcl O Q := xcl_base (by simp [xbase, ha]) _

/-- The SHIQ fragment conditions for the classification closure. -/
theorem shiq_frag_qcl {O : XTBox} (hO : O.ShiqFrag) (Q : List Nat) :
    (∀ s ∈ qcl O Q, s.Shiq) ∧
      ∀ s ∈ qcl O Q, ∀ n r c, s.atMostPart = some (n, r, c) → Simple (xtop O) r := by
  have key : ∀ s ∈ qcl O Q, (⟨s.c, false⟩ : XS).Shiq ∧
      ∀ n r c, (s.c = .atMost n r c ∨ s.c = .atLeast n r c) → Simple (xtop O) r := by
    intro s hs
    obtain ⟨e, he, hse⟩ := mem_xcl.1 hs
    simp only [xbase, xtop, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      false_and, exists_false, or_false] at he
    rcases he with (rfl | ⟨q, _, rfl⟩) | ⟨ρ, ⟨g, hg, rfl⟩, rfl⟩
    · simp [XC.xsubs] at hse; rw [hse]; exact ⟨trivial, by intro n r c h; simp at h⟩
    · simp [XC.xsubs] at hse; rw [hse]; exact ⟨trivial, by intro n r c h; simp at h⟩
    · simp only [XC.xsubs, List.mem_cons, List.mem_append] at hse
      rcases hse with h | (h | h) | h
      · rw [h]; exact ⟨trivial, by intro n r c h; simp at h⟩
      · rw [h]; exact ⟨trivial, by intro n r c h; simp at h⟩
      · exact hO.2 g hg _ (List.mem_append_left _ h)
      · exact hO.2 g hg _ (List.mem_append_right _ h)
  refine ⟨fun s hs => ?_, fun s hs n r c hp => ?_⟩
  · have := (key s hs).1; simpa [XS.Shiq] using this
  · have k2 := (key s hs).2
    rcases s with ⟨c', b⟩
    cases c' <;> cases b <;> simp [XS.atMostPart] at hp
    · rename_i m _ _
      cases m with
      | zero => simp at hp
      | succ m => simp at hp; obtain ⟨rfl, rfl, rfl⟩ := hp; exact k2 _ _ _ (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hp; exact k2 _ _ _ (Or.inl rfl)

/-- **Exactness of the SHIQ KP-set answer against OWL semantics.** -/
theorem qanswer_exact (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) {O : XTBox} (hO : O.ShiqFrag) {Q : List Nat} {a : Nat}
    (ha : a ∈ Q) {u : Bool} {subs : Nat → Prop} (h : QAnswer O Q a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) := by
  obtain ⟨hshiq, hsimp⟩ := shiq_frag_qcl hO Q
  have hch : (xtop O).chains = [] := by simp [xtop, hO.1]
  have hcl : XClosed (xtop O) (qcl O Q) := xcl_closed _ _
  have hsub := fun b (hb : b ∈ Q) => (q_subsumption_exact (xtop_sound O) (xtop_complete O) hch
    hcl hshiq hsimp (qcl_atom ha false) (qcl_atom hb true)).trans
    (x_entails_iff_owl (cn := cn) (rn := rn) (inm := inm) hcn hrn hinm O a b)
  -- unsatisfiability of `A` in X semantics ↔ OWL
  have hunsat : QCloses (xtop O) (qcl O Q) (QS.init {⟨.atom a, false⟩}) ↔
      OWL.Unsatisfiable (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) := by
    rw [q_closes_iff_unsat (xtop_sound O) (xtop_complete O) hch hcl hshiq hsimp
      (by intro s hs; simp at hs; subst hs; exact qcl_atom ha false)]
    constructor
    · intro h Dm Domain _ J hJ x hx
      exact h ⟨Domain, xofOWL (cn := cn) (rn := rn) (inm := inm) J, (xofOWL_models J hJ).1, x,
        by intro s hs; simp at hs; subst hs; simpa [XInterp.sat, xofOWL] using hx⟩
    · rintro h ⟨D, I, hOI, x, hx⟩
      have hm := xtoOWL_model hcn hrn hinm I x hOI
      exact @h OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, by simpa using hx ⟨.atom a, false⟩ (by simp)⟩
  rcases h with ⟨rfl, hc⟩ | ⟨rfl, S, hr, hcomp, hnc, hq, hsubs⟩
  · exact ⟨⟨fun _ => hunsat.1 hc, fun _ => rfl⟩, by simp⟩
  · have hfin := qfinal_of_complete hq hcomp hnc hshiq hsimp
    obtain ⟨D, I, hOI, x, hx, hat⟩ := qmodel_of_final hfin hch (xtop_complete O)
    have hroot := (QReach.root_label hcl hr (QAll.init (T := xtop O)
      (by intro s hs; simp at hs; subst hs; exact qcl_atom ha false))).1
    have hxa : I.sat (.atom a) x := by
      have := hx ⟨.atom a, false⟩ (hroot (by simp [QS.init])); simpa using this
    refine ⟨?_, fun _ b hb => ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      intro hu
      have hm := xtoOWL_model hcn hrn hinm I x hOI
      exact @hu OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hxa⟩
    · rw [hsubs b hb, ← hsub b hb]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have hent := (q_subsumption_exact (xtop_sound O) (xtop_complete O) hch hcl hshiq hsimp
          (qcl_atom ha false) (qcl_atom hb true)).1 h
        exact (hat b).1 (hent D I hOI x hxa)

/-- **Totality.** -/
theorem qanswer_exists {O : XTBox} (Q : List Nat) {a : Nat} (ha : a ∈ Q) :
    ∃ u subs, QAnswer O Q a u subs := by
  classical
  rcases q_decide (xcl_closed (xtop O) (Q.map XC.atom))
      (QAll.init (T := xtop O) (cl := qcl O Q) (L := {⟨.atom a, false⟩})
        (by intro s hs; simp at hs; subst hs; exact qcl_atom ha false)) with h | ⟨S, hr, hc, hnc, hq⟩
  · exact ⟨true, fun _ => True, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨false, fun b => (⟨.atom b, false⟩ : XS) ∈ S.label [] ∧
      QCloses (xtop O) (qcl O Q) (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}),
      Or.inr ⟨rfl, S, hr, hc, hnc, hq, fun _ _ => Iff.rfl⟩⟩

end ContextCalculus.KoncludeHT
