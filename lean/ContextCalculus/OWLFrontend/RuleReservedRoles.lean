import ContextCalculus.OWLFrontend.RuleQueryTransport

/-! Reserve query object-property names using declarations only. This keeps
exactly the original named-individual domain for rules and object keys,
while preventing the grounding helper role from capturing query symbols. -/
namespace ContextCalculus.OWLFrontend.RuleReservedRoles
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
variable {DM : DatatypeMap} {Dom : Type}

def reserve (R : OntologyR) (names : List IRI) : OntologyR :=
  ⟨⟨R.onto.axioms ++ names.map Axiom.declareObjectProperty⟩, R.rules⟩

theorem reserve_named (R : OntologyR) (names : List IRI) :
    (reserve R names).named = R.named := by
  simp [reserve, OntologyR.named, Ontology.namedIndividuals, Axiom.namedIndividuals,
    List.flatMap_append, List.flatMap_map]

theorem modelR_reserve (bi : BuiltIns DM) (R : OntologyR) (names : List IRI)
    (I : Interp DM Dom) : ModelR bi (reserve R names) I ↔ ModelR bi R I := by
  unfold ModelR
  rw [reserve_named]
  constructor
  · rintro ⟨ha,hr⟩
    exact ⟨fun ax hx => ha ax (List.mem_append_left _ hx),hr⟩
  · rintro ⟨ha,hr⟩
    refine ⟨?_,hr⟩
    intro ax hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ha ax hx
    · obtain ⟨r,_,rfl⟩ := List.mem_map.1 hx
      trivial

theorem declared_role_mem {R : OntologyR} {r : IRI}
    (h : Axiom.declareObjectProperty r ∈ R.onto.axioms) : r ∈ R.roleNames := by
  apply List.mem_append_left
  exact List.mem_flatMap.2 ⟨.declareObjectProperty r,h,by simp [Axiom.objectPropertyNames]⟩

/-- Every axiom whose object-property names were reserved retains exactly
its satisfaction, including arbitrary class expressions and data atoms. -/
def Preserves (names : List IRI) (I J : Interp DM Dom) : Prop :=
  ∀ ax : Axiom, (∀ r ∈ ax.objectPropertyNames, r ∈ names) →
    ∀ N, J.sat N ax ↔ I.sat N ax

theorem extension_encRules [Nonempty DM.Val] (bi : BuiltIns DM)
    {O : OntologyR} {O' : Ontology} (h : encRules O = some O')
    {names : List IRI} (hdecl : ∀ r ∈ names, Axiom.declareObjectProperty r ∈ O.onto.axioms)
    (I : Interp DM Dom) (hI : ModelR bi O I) :
    ∃ J : Interp DM Dom, OWL.Model O' J ∧ Preserves names I J := by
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
  refine ⟨J, ?_, ?_⟩
  · intro ax hax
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
  · intro ax hroles N
    apply sat_withRole I _ N
    intro hu
    exact hfu (declared_role_mem (hdecl u (hroles u hu)))

theorem extension_rulesOnto [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOnto R = some O)
    {names : List IRI} (hdecl : ∀ r ∈ names, Axiom.declareObjectProperty r ∈ R.onto.axioms)
    (I : Interp DM Dom) (hI : ModelR bi R I) :
    ∃ J : Interp DM Dom, OWL.Model O J ∧ Preserves names I J := by
  unfold rulesOnto at h
  split_ifs at h with he
  · cases h
    have hr : R.rules = [] := List.isEmpty_iff.1 he
    have hR : R = ⟨R.onto, []⟩ := by cases R; simp_all
    refine ⟨I, ?_, fun _ _ _ => Iff.rfl⟩
    rw [hR] at hI
    exact (modelR_nil bi R.onto I).1 hI
  · exact extension_encRules bi h hdecl I hI

theorem declared_keyOff {R R' : OntologyR} (h : keyOff R = some R')
    {r : IRI} (hr : Axiom.declareObjectProperty r ∈ R.onto.axioms) :
    Axiom.declareObjectProperty r ∈ R'.onto.axioms := by
  unfold keyOff at h
  split_ifs at h
  cases h
  exact List.mem_filter.2 ⟨hr,rfl⟩

theorem extension_rulesOntoK [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {O : Ontology} (h : rulesOntoK R = some O)
    {names : List IRI} (hdecl : ∀ r ∈ names, Axiom.declareObjectProperty r ∈ R.onto.axioms)
    (I : Interp DM Dom) (hI : ModelR bi R I) :
    ∃ J : Interp DM Dom, OWL.Model O J ∧ Preserves names I J := by
  unfold rulesOntoK at h
  split_ifs at h
  · exact extension_rulesOnto bi h hdecl I hI
  · obtain ⟨R',hR',h'⟩ := Option.bind_eq_some_iff.1 h
    exact extension_rulesOnto bi h' (fun r hr => declared_keyOff hR' (hdecl r hr))
      I ((modelR_keyOff bi hR' I).1 hI)

def encode (R : OntologyR) (names : List IRI) : Option Ontology :=
  rulesOntoK (reserve R names)

theorem model_of_encode [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {names : List IRI} {O : Ontology} (h : encode R names = some O)
    (I : Interp DM Dom) (hI : OWL.Model O I) : ModelR bi R I :=
  (modelR_reserve bi R names I).1 (modelR_of_rulesOntoK bi h I hI)

theorem extension_encode [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {names : List IRI} {O : Ontology} (h : encode R names = some O)
    (I : Interp DM Dom) (hI : ModelR bi R I) :
    ∃ J : Interp DM Dom, OWL.Model O J ∧ Preserves names I J := by
  apply extension_rulesOntoK bi h _ I ((modelR_reserve bi R names I).2 hI)
  intro r hr
  exact List.mem_append_right _ (List.mem_map.2 ⟨r,hr,rfl⟩)

/-- Exact query transport after reserving only query roles. The source rule
and key domain is unchanged even when the query contains fresh individuals. -/
theorem entails_encode [Nonempty DM.Val] (bi : BuiltIns DM)
    {R : OntologyR} {names : List IRI} {O : Ontology} (h : encode R names = some O)
    (ax : Axiom) (ha : ∀ r ∈ ax.objectPropertyNames, r ∈ names) :
    EntailsAtR DM bi R ax ↔ EntailsAt DM O ax := by
  constructor
  · intro he D _ I hI
    exact he D I (model_of_encode bi h I hI)
  · intro he D _ I hI
    obtain ⟨J,hJ,hpres⟩ := extension_encode bi h I hI
    exact (hpres ax ha _).1 (he D J hJ)

end ContextCalculus.OWLFrontend.RuleReservedRoles
#print axioms ContextCalculus.OWLFrontend.RuleReservedRoles.reserve_named
#print axioms ContextCalculus.OWLFrontend.RuleReservedRoles.modelR_reserve
#print axioms ContextCalculus.OWLFrontend.RuleReservedRoles.extension_encode
#print axioms ContextCalculus.OWLFrontend.RuleReservedRoles.entails_encode
