import ContextCalculus.OWLFrontend.RuleHintRows

/-!
# Class queries over DL-safe rules and object keys

Grounding extends a source model only at a fresh role. Class and individual
interpretations stay fixed. Query individuals are added after the source's
DL-safe named domain has been fixed.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
variable {DM : DatatypeMap}

/-- Each source model extends without changing any class or individual. -/
theorem model_extension_encRules [Nonempty DM.Val] (bi : BuiltIns DM)
    {O : OntologyR} {O' : Ontology} (h : encRules O = some O')
    {Dom : Type} (I : Interp DM Dom) (hI : ModelR bi O I) :
    ∃ J : Interp DM Dom, OWL.Model O' J ∧ J.cls = I.cls ∧ J.ind = I.ind := by
  unfold encRules at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨ras, hras, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hk, -⟩ := hc
  have hk' : ∀ ax ∈ O.onto.axioms, ax.noKey = true := by
    simpa [Ontology.noKey, List.all_eq_true] using hk
  set N := O.named.eraseDups
  set u := ruleU O
  set h0 := ruleH O
  have hfu : u ∉ O.roleNames := freshOf_not_mem _ _
  have hu_ax : ∀ ax ∈ O.onto.axioms, u ∉ ax.objectPropertyNames := fun ax hax hm =>
    hfu (List.mem_append_left _ (List.mem_flatMap.2 ⟨ax, hax, hm⟩))
  have hu_at : ∀ ρ ∈ O.rules, NoU u ρ := fun ρ hρ a ha hm =>
    hfu (List.mem_append_right _ (List.mem_flatMap.2 ⟨ρ, hρ, List.mem_flatMap.2 ⟨a, ha, hm⟩⟩))
  obtain ⟨hI1, hI2⟩ := hI
  let J := withRole I u fun _ y => I.IsNamed O.named y
  refine ⟨J, ?_, rfl, rfl⟩
  intro ax hax
  rcases List.mem_append.1 hax with hax | hax
  · rcases List.mem_append.1 hax with hax | hax
    · rw [sat_withRole I _ _ (hu_ax ax hax), sat_N_noKey I (hk' ax hax) _ O.named]
      exact hI1 ax hax
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hax
      show J.prop (.named u) (J.ind (.named h0)) (J.ind (.named b))
      simp only [J, withRole, Interp.prop, ↓reduceIte]
      exact ⟨b, List.mem_eraseDups.1 hb, rfl⟩
  · obtain ⟨L, hL, hax⟩ := List.mem_flatten.1 hax
    obtain ⟨ρ, hρ, hrL⟩ := mapM_some_bwd hras L hL
    have hni : NamedIn N ρ := fun a ha t ht b hb =>
      List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_flatMap.2
        ⟨ρ, hρ, List.mem_flatMap.2 ⟨a, ha, mem_iargs_named ht hb⟩⟩))
    exact ruleAxs_fwd bi hrL (hu_at ρ hρ) hni (hI2 ρ hρ) ax hax
theorem model_extension_rulesOnto [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOnto R = some O)
    {Dom : Type} (I : Interp DM Dom) (hI : ModelR bi R I) :
    ∃ J : Interp DM Dom, OWL.Model O J ∧ J.cls = I.cls ∧ J.ind = I.ind := by
  unfold rulesOnto at h
  split_ifs at h with he
  · cases h
    have hr : R.rules = [] := List.isEmpty_iff.1 he
    have hR : R = ⟨R.onto, []⟩ := by cases R; simp_all
    refine ⟨I, ?_, rfl, rfl⟩
    rw [hR] at hI
    exact (modelR_nil bi R.onto I).1 hI
  · exact model_extension_encRules bi h I hI

theorem model_extension_rulesOntoK [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOntoK R = some O)
    {Dom : Type} (I : Interp DM Dom) (hI : ModelR bi R I) :
    ∃ J : Interp DM Dom, OWL.Model O J ∧ J.cls = I.cls ∧ J.ind = I.ind := by
  unfold rulesOntoK at h
  split_ifs at h
  · exact model_extension_rulesOnto bi h I hI
  · obtain ⟨R', hR', h'⟩ := Option.bind_eq_some_iff.1 h
    exact model_extension_rulesOnto bi h' I ((modelR_keyOff bi hR' I).1 hI)

/-- Exact preservation includes the OWL meanings of Thing and Nothing. -/
theorem entailsType_rulesOntoK [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOntoK R = some O) (C a : IRI) :
    EntailsAtR DM bi R (.classAssertion (clsOf C) (.named a)) ↔
      EntailsAt DM O (.classAssertion (clsOf C) (.named a)) := by
  constructor
  · intro he Dom _ I hI
    exact he Dom I (modelR_of_rulesOntoK bi h I hI)
  · intro he Dom _ I hI
    obtain ⟨J, hJ, hc, hi⟩ := model_extension_rulesOntoK bi h I hI
    have ht := he Dom J hJ
    simp only [Interp.sat, clsOf] at ht ⊢
    split_ifs at ht ⊢ <;> simp_all [Interp.ext]

/-- Evaluate the negated class assertion only after grounding the source. -/
def owlRulesType (R : OntologyR) (C a : IRI) (hint : Option RawHint) : Option Bool :=
  (rulesOntoK R).bind fun O =>
    rowG owlC3DConsistent O [.classAssertion (.not (clsOf C)) (.named a)] hint

theorem owlRulesType_sound (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {C a : IRI} {hint : Option RawHint} {v : Bool}
    (h : owlRulesType R C a hint = some v) :
    v = true ↔ EntailsAtR (owl2MapP pat) bi R (.classAssertion (clsOf C) (.named a)) := by
  obtain ⟨O, hO, hr⟩ := Option.bind_eq_some_iff.1 h
  rw [entailsType_rulesOntoK bi hO]
  obtain ⟨hk, hL, hv⟩ := rowG_of (fun pat _ _ _ h => owlC3DConsistent_sound pat h) pat hr
  rw [hv, consistentAt_iff_not, not_not]
  constructor
  · intro hn Dom _ I hI
    by_contra hc
    apply hn Dom I
    apply (model_addAxs_noKey hk hL I).2
    refine ⟨hI, ?_⟩
    simpa [Interp.sat, Interp.ext] using hc
  · intro he Dom _ I hI
    obtain ⟨hI, hs⟩ := (model_addAxs_noKey hk hL I).1 hI
    have ht := he Dom I hI
    simp only [List.mem_singleton, forall_eq, Interp.sat, Interp.ext] at hs ht
    exact hs ht

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.model_extension_encRules
#print axioms ContextCalculus.OWLFrontend.model_extension_rulesOnto
#print axioms ContextCalculus.OWLFrontend.model_extension_rulesOntoK
#print axioms ContextCalculus.OWLFrontend.entailsType_rulesOntoK
#print axioms ContextCalculus.OWLFrontend.owlRulesType_sound
