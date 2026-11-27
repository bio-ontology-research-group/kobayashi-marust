import ContextCalculus.SROIQ.StrongRoleScope

/-! # The SROIQ role-hierarchy restriction of Horrocks, Kutz and Sattler (2006)

`HKSOrder` states Definition 2 of *The Even More Irresistible SROIQ* (KR 2006)
for KM's clause form. As in footnote 2 of that paper, roles are compared up to
hierarchy equivalence: the strict order must not distinguish equivalent roles,
and recursive positions need only hold a role equivalent to the head.
Unlike the printed OWL 2 property-order bullets (`Proc.RegOrder`), the order
also constrains single-role inclusions `R ⊑ S`: either `R` and `S` are
equivalent (this covers `R⁻ ⊑ R`), or `R ≺ S`.

The main theorem, `admittedB_of_hks`, proves that every hierarchy with such an
order passes the automatic strong role compiler. Together with
`StrongRoleCompiler.compiled_exact` and the general nominal procedure, the
complete terminating route therefore covers every SROIQ-regular hierarchy.
The two hierarchies that the printed OWL 2 order admits but the compiler
declines are shown to lie outside this restriction.
-/
namespace ContextCalculus.SROIQ.HKSRegularity
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
open Proc (RT)
open RoleEquivalenceNormalize (normalize representative)
variable {n m : Nat}

/-- Admissible shapes of a role inclusion with a body of length other than one:
transitivity, all children strictly lower, or one recursive end. -/
def ChainShapeOK (O : Ontology (Fin n) (Fin m)) (lt : RT m → RT m → Prop)
    (body : List (RT m)) (S : RT m) : Prop :=
  (∃ A B, body = [A, B] ∧ Eqv O A S ∧ Eqv O B S) ∨
  (∀ B ∈ body, lt B S) ∨
  (∃ A rest, body = A :: rest ∧ Eqv O A S ∧ ∀ B ∈ rest, lt B S) ∨
  (∃ init Z, body = init ++ [Z] ∧ Eqv O Z S ∧ ∀ B ∈ init, lt B S)

/-- A regular order in the sense of HKS 2006, Definition 2, on equivalence classes. -/
structure HKSOrder (O : Ontology (Fin n) (Fin m)) (lt : RT m → RT m → Prop) : Prop where
  irrefl : ∀ R, ¬ lt R R
  trans : ∀ R S T, lt R S → lt S T → lt R T
  flip : ∀ R S, lt R S ↔ lt R.flip S
  eqvLeft : ∀ R R' S, Eqv O R R' → lt R S → lt R' S
  eqvRight : ∀ R S S', Eqv O S S' → lt R S → lt R S'
  unary : ∀ R S, Clause.chain [R] S ∈ O → Eqv O R S ∨ lt R S
  chains : ∀ body S, Clause.chain body S ∈ O → body.length ≠ 1 → ChainShapeOK O lt body S

/-- The role hierarchy is regular in the sense of the original SROIQ paper. -/
def HKSRegular (O : Ontology (Fin n) (Fin m)) : Prop := ∃ lt, HKSOrder O lt

/-! ## Equivalence and inverses -/

theorem roleLe_flip' {O : Ontology (Fin n) (Fin m)} {R S : RT m} (h : RoleLe O R S) :
    RoleLe O R.flip S.flip := SRI.roleLe_flip h

theorem eqv_flip {O : Ontology (Fin n) (Fin m)} {R S : RT m} (h : Eqv O R S) :
    Eqv O R.flip S.flip := ⟨roleLe_flip' h.1, roleLe_flip' h.2⟩

theorem eqv_symm {O : Ontology (Fin n) (Fin m)} {R S : RT m} (h : Eqv O R S) : Eqv O S R :=
  ⟨h.2, h.1⟩

theorem eqv_rep (O : Ontology (Fin n) (Fin m)) (R : RT m) : Eqv O R (representative O R) :=
  RoleEquivalenceNormalize.representative_eqv O R

theorem rep_eq_iff {O : Ontology (Fin n) (Fin m)} {R S : RT m} :
    representative O R = representative O S ↔ Eqv O R S := by
  constructor
  · intro h
    have h1 := eqv_rep O R
    have h2 := eqv_rep O S
    rw [h] at h1
    exact ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩
  · exact RoleEquivalenceNormalize.representative_eq

/-! ## The symmetrized order -/

section Order
variable {O : Ontology (Fin n) (Fin m)} {lt : RT m → RT m → Prop}

/-- The order closed under inverting the larger role. -/
def lt2 (lt : RT m → RT m → Prop) (R S : RT m) : Prop := lt R S ∨ lt R S.flip

theorem lt2_irrefl (h : HKSOrder O lt) (R : RT m) : ¬ lt2 lt R R := by
  rintro (hr | hr)
  · exact h.irrefl R hr
  · exact h.irrefl R.flip ((h.flip R R.flip).1 hr)

theorem lt2_trans (h : HKSOrder O lt) {R S T : RT m} (h1 : lt2 lt R S) (h2 : lt2 lt S T) :
    lt2 lt R T := by
  have hf : ∀ {X Y}, lt X Y → lt X.flip Y := fun {X Y} => (h.flip X Y).1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h.trans _ _ _ h1 h2)
  · exact Or.inr (h.trans _ _ _ h1 h2)
  · exact Or.inl (h.trans _ _ _ h1 (hf h2))
  · exact Or.inr (h.trans _ _ _ h1 (hf h2))

theorem lt2_flip_right {R S : RT m} : lt2 lt R S.flip ↔ lt2 lt R S := by
  unfold lt2; rw [RoleT.flip_flip]; exact Or.comm

theorem lt2_eqv_right (h : HKSOrder O lt) {R S S' : RT m} (he : Eqv O S S')
    (hl : lt2 lt R S) : lt2 lt R S' := by
  rcases hl with hl | hl
  · exact Or.inl (h.eqvRight _ _ _ he hl)
  · exact Or.inr (h.eqvRight _ _ _ (eqv_flip he) hl)

theorem lt2_eqv_left (h : HKSOrder O lt) {R R' S : RT m} (he : Eqv O R R')
    (hl : lt2 lt R S) : lt2 lt R' S := by
  rcases hl with hl | hl
  · exact Or.inl (h.eqvLeft _ _ _ he hl)
  · exact Or.inr (h.eqvLeft _ _ _ he hl)

open Classical in
/-- Number of roles strictly below `R`. -/
noncomputable def rank (lt : RT m → RT m → Prop) (R : RT m) : Nat :=
  ((Proc.allRT m).toFinset.filter fun T => lt2 lt T R).card

open Classical in
theorem rank_mono {R S : RT m} (hs : ∀ T, lt2 lt T R → lt2 lt T S) : rank lt R ≤ rank lt S := by
  unfold rank
  apply Finset.card_le_card
  intro T hT
  simp only [Finset.mem_filter] at hT ⊢
  exact ⟨hT.1, hs T hT.2⟩

open Classical in
theorem rank_strict (h : HKSOrder O lt) {R S : RT m} (hl : lt2 lt R S) : rank lt R < rank lt S := by
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨R, ?_, ?_⟩
  · intro T hT
    simp only [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, lt2_trans h hT.2 hl⟩
  · simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨Proc.mem_allRT R, hl⟩
  · simp only [Finset.mem_filter, not_and]
    exact fun _ => lt2_irrefl h R

theorem rank_flip (R : RT m) : rank lt R.flip = rank lt R :=
  le_antisymm (rank_mono fun _ hT => lt2_flip_right.1 hT)
    (rank_mono fun _ hT => lt2_flip_right.2 hT)

theorem rank_eqv (h : HKSOrder O lt) {R S : RT m} (he : Eqv O R S) : rank lt R = rank lt S :=
  le_antisymm (rank_mono fun _ hT => lt2_eqv_right h he hT)
    (rank_mono fun _ hT => lt2_eqv_right h (eqv_symm he) hT)

/-! ## The unary hierarchy -/

theorem mem_sriPart_chain {body : List (RT m)} {S : RT m} :
    SRI.Clause.chain body S ∈ SRIQ.sriPart O ↔ Clause.chain body S ∈ O := by
  unfold SRIQ.sriPart
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, he⟩
    cases c <;> simp_all [SRIQ.toSRI]
  · intro hc
    exact ⟨_, hc, rfl⟩

theorem step_cases (h : HKSOrder O lt) {R S : RT m} (hs : SRI.RoleStep (SRIQ.sriPart O) R S) :
    Eqv O R S ∨ lt2 lt R S := by
  rcases hs with hs | hs
  · rcases h.unary R S (mem_sriPart_chain.1 hs) with he | hl
    · exact Or.inl he
    · exact Or.inr (Or.inl hl)
  · rcases h.unary _ _ (mem_sriPart_chain.1 hs) with he | hl
    · have := eqv_flip he
      simp only [RoleT.flip_flip] at this
      exact Or.inl this
    · have := (h.flip _ _).1 hl
      simp only [RoleT.flip_flip] at this
      exact Or.inr (Or.inr this)

theorem below_mono (h : HKSOrder O lt) {R S : RT m} (hle : RoleLe O R S) :
    ∀ T, lt2 lt T R → lt2 lt T S := by
  induction hle with
  | refl => exact fun _ hT => hT
  | tail _ hst ih =>
    intro T hT
    rcases step_cases h hst with he | hl
    · exact lt2_eqv_right h he (ih T hT)
    · exact lt2_trans h (ih T hT) hl

theorem exists_strict_step (h : HKSOrder O lt) {R S : RT m} (hle : RoleLe O R S)
    (hn : ¬ RoleLe O S R) : ∃ X Y, RoleLe O R X ∧ lt2 lt X Y ∧ RoleLe O Y S := by
  induction hle with
  | refl => exact (hn .refl).elim
  | @tail b c hab hst ih =>
    rcases step_cases h hst with he | hl
    · have hb : ¬ RoleLe O b R := fun hbR => hn (he.2.trans hbR)
      obtain ⟨X, Y, hRX, hXY, hYb⟩ := ih hb
      exact ⟨X, Y, hRX, hXY, hYb.trans he.1⟩
    · exact ⟨b, c, hab, hl, .refl⟩

/-! ## Recursive positions after normalization -/

/-- The four admissible syntactic patterns of a body against its literal head. -/
def Pattern (T : RT m) (L : List (RT m)) : Prop :=
  L = [T, T] ∨ T ∉ L ∨ (∃ L', L = T :: L' ∧ T ∉ L') ∨ (∃ L', L = L' ++ [T] ∧ T ∉ L')

theorem pushed_ne {T : RT m} {L : List (RT m)} (hp : Pattern T L) (hl : L.length ≠ 1) :
    ∀ R ∈ Ranked.pushedBody T L, R ∈ L ∧ R ≠ T := by
  intro R hR
  unfold Ranked.pushedBody shapeOf at hR
  split_ifs at hR with h0 h1 h2 h3
  · simp at hR
  · simp at hR
  · -- left recursion: the pushed part is the tail
    simp only at hR
    refine ⟨List.mem_of_mem_tail hR, ?_⟩
    rintro rfl
    rcases hp with hp | hp | ⟨L', rfl, hL'⟩ | ⟨L', rfl, hL'⟩
    · exact h1 hp
    · exact hp (List.mem_of_mem_tail hR)
    · exact hL' hR
    · cases L' with
      | nil => simp at hl
      | cons a L' =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h2
        subst h2
        exact hL' (List.mem_cons_self ..)
  · -- right recursion: the pushed part is the initial segment
    simp only at hR
    refine ⟨List.dropLast_subset _ hR, ?_⟩
    rintro rfl
    rcases hp with hp | hp | ⟨L', rfl, hL'⟩ | ⟨L', rfl, hL'⟩
    · exact h1 hp
    · exact hp (List.dropLast_subset _ hR)
    · cases L' with
      | nil => simp at hl
      | cons a L' => exact h2 rfl
    · simp only [List.dropLast_concat] at hR
      exact hL' hR
  · -- ordinary: the whole body is pushed
    simp only at hR
    refine ⟨hR, ?_⟩
    rintro rfl
    rcases hp with hp | hp | ⟨L', rfl, hL'⟩ | ⟨L', rfl, hL'⟩
    · exact h1 hp
    · exact hp hR
    · exact h2 rfl
    · exact h3 (by simp)

theorem mem_flipW {R : RT m} {L : List (RT m)} : R ∈ flipW L ↔ R.flip ∈ L := by
  unfold flipW
  simp only [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨R.flip, h, by simp⟩

theorem pattern_flip {T : RT m} {L : List (RT m)} (hp : Pattern T L) : Pattern T.flip (flipW L) := by
  rcases hp with rfl | hp | ⟨L', rfl, hL'⟩ | ⟨L', rfl, hL'⟩
  · exact Or.inl (by simp [flipW])
  · exact Or.inr (Or.inl fun h => hp (by simpa using mem_flipW.1 h))
  · refine Or.inr (Or.inr (Or.inr ⟨flipW L', ?_, fun h => hL' (by simpa using mem_flipW.1 h)⟩))
    rw [flipW_cons]
  · refine Or.inr (Or.inr (Or.inl ⟨flipW L', ?_, fun h => hL' (by simpa using mem_flipW.1 h)⟩))
    rw [flipW_append]; simp [flipW]

/-- A source shape gives one of the syntactic patterns of its normalized body,
and every role of that body other than the head comes from a strictly lower role. -/
theorem pattern_of_shape (h : HKSOrder O lt) {body : List (RT m)} {S : RT m}
    (hs : ChainShapeOK O lt body S) :
    Pattern (representative O S) (body.map (representative O)) ∧
      ∀ B ∈ body, representative O B ≠ representative O S → lt B S := by
  have hne : ∀ B, lt B S → representative O B ≠ representative O S := fun B hB he =>
    h.irrefl S (h.eqvLeft _ _ _ (rep_eq_iff.1 he) hB)
  have hnot : ∀ (L : List (RT m)), (∀ B ∈ L, lt B S) →
      representative O S ∉ L.map (representative O) := by
    intro L hL hm
    obtain ⟨B, hB, he⟩ := List.mem_map.1 hm
    exact hne B (hL B hB) he
  rcases hs with ⟨A, B, rfl, hA, hB⟩ | hall | ⟨A, rest, rfl, hA, hrest⟩ | ⟨init, Z, rfl, hZ, hinit⟩
  · refine ⟨Or.inl ?_, fun C hC hCne => ?_⟩
    · simp [rep_eq_iff.2 hA, rep_eq_iff.2 hB]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact (hCne (rep_eq_iff.2 hA)).elim
      · exact (hCne (rep_eq_iff.2 hB)).elim
  · exact ⟨Or.inr (Or.inl (hnot body hall)), fun B hB _ => hall B hB⟩
  · refine ⟨Or.inr (Or.inr (Or.inl ⟨rest.map (representative O), ?_, hnot rest hrest⟩)), ?_⟩
    · simp [rep_eq_iff.2 hA]
    · intro C hC hCne
      rcases List.mem_cons.1 hC with rfl | hC
      · exact (hCne (rep_eq_iff.2 hA)).elim
      · exact hrest C hC
  · refine ⟨Or.inr (Or.inr (Or.inr ⟨init.map (representative O), ?_, hnot init hinit⟩)), ?_⟩
    · simp [rep_eq_iff.2 hZ]
    · intro C hC hCne
      rcases List.mem_append.1 hC with hC | hC
      · exact hinit C hC
      · simp only [List.mem_singleton] at hC
        subst hC
        exact (hCne (rep_eq_iff.2 hZ)).elim

/-- Rules of the normalized ontology come from source chains with bodies of
length other than one, in either orientation. -/
theorem mem_rules_normalize {T : RT m} {b : List (RT m)} (hr : (T, b) ∈ rules (normalize O)) :
    ∃ body S, Clause.chain body S ∈ O ∧ body.length ≠ 1 ∧
      ((T = representative O S ∧ b = body.map (representative O)) ∨
       (T = (representative O S).flip ∧ b = flipW (body.map (representative O)))) := by
  unfold rules normalize at hr
  simp only [List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨c', ⟨c, hc, rfl⟩, hm⟩ | ⟨c, hc, hm⟩
  · cases c with
    | chain body S =>
      simp only [RoleEquivalenceNormalize.mapRoles, rulesOf, List.length_map] at hm
      split_ifs at hm with hl
      · simp at hm
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        exact ⟨body, S, hc, hl, hm⟩
    | _ => simp [RoleEquivalenceNormalize.mapRoles, rulesOf] at hm
  · unfold RoleEquivalenceNormalize.links at hc
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨R, -, rfl | rfl⟩ := hc <;> simp [rulesOf] at hm

theorem production (h : HKSOrder O lt) {T : RT m} {b : List (RT m)}
    (hr : (T, b) ∈ rules (normalize O)) : ∀ R ∈ Ranked.pushedBody T b, rank lt R < rank lt T := by
  obtain ⟨body, S, hc, hl, hTb⟩ := mem_rules_normalize hr
  obtain ⟨hp, hlow⟩ := pattern_of_shape h (h.chains body S hc hl)
  have hlm : (body.map (representative O)).length ≠ 1 := by simpa using hl
  have key : ∀ R ∈ body.map (representative O), R ≠ representative O S →
      rank lt R < rank lt (representative O S) := by
    intro R hR hne
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hR
    rw [← rank_eqv h (eqv_rep O B), ← rank_eqv h (eqv_rep O S)]
    exact rank_strict h (Or.inl (hlow B hB hne))
  rcases hTb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro R hR
    obtain ⟨hm, hne⟩ := pushed_ne hp hlm R hR
    exact key R hm hne
  · intro R hR
    have hlf : (flipW (body.map (representative O))).length ≠ 1 := by rwa [length_flipW]
    obtain ⟨hm, hne⟩ := pushed_ne (pattern_flip hp) hlf R hR
    have hne' : R.flip ≠ representative O S := fun he => hne (by rw [← he, RoleT.flip_flip])
    have := key R.flip (mem_flipW.1 hm) hne'
    rw [rank_flip] at this
    rw [rank_flip]
    exact this

end Order

/-! ## Main results -/

/-- **Every SROIQ-regular hierarchy has a strong ranking.** -/
theorem strongRanking_of_hks {O : Ontology (Fin n) (Fin m)} {lt : RT m → RT m → Prop}
    (h : HKSOrder O lt) : StrongRoleCompiler.StrongRanking O (rank lt) where
  inverse R := rank_flip R
  hierarchy R S hle := rank_mono (below_mono h hle)
  strictHierarchy R S hle hn := by
    obtain ⟨X, Y, hRX, hXY, hYS⟩ := exists_strict_step h hle hn
    exact (rank_mono (below_mono h hRX)).trans_lt
      ((rank_strict h hXY).trans_le (rank_mono (below_mono h hYS)))
  production entry hentry R hR := production h hentry R hR

/-- **The automatic strong role compiler accepts every SROIQ-regular hierarchy.** -/
theorem admittedB_of_hks {O : Ontology (Fin n) (Fin m)} (h : HKSRegular O) :
    StrongRoleCompiler.admittedB O = true := by
  obtain ⟨lt, hlt⟩ := h
  exact StrongRoleCompiler.synthesis_of_strong (strongRanking_of_hks hlt)

/-- Every role language of a SROIQ-regular hierarchy has an exact compiled DFA. -/
theorem compiled_exact_of_hks {O : Ontology (Fin n) (Fin m)} (h : HKSRegular O)
    (R : RT m) (w : List (RT m)) :
    w ∈ ((StrongRoleCompiler.compiled O).dfa R).accepts ↔ Gen O w R :=
  StrongRoleCompiler.compiled_exact (admittedB_of_hks h) R w

/-! ## The boundary examples are outside the SROIQ restriction -/

/-- The six-role hierarchy with a nonregular language violates HKS regularity. -/
theorem nonregular_not_hks : ¬ HKSRegular RegularLanguageObstacle.ontology := fun h => by
  have := admittedB_of_hks h
  rw [StrongRoleCompiler.Tests.nonregular_rejected] at this
  exact Bool.false_ne_true this

/-- The printed-OWL-order example with a regular language also violates it. -/
theorem printed_order_not_hks : ¬ HKSRegular StrongRoleScope.ontology := fun h => by
  have := admittedB_of_hks h
  rw [StrongRoleScope.compiler_declines] at this
  exact Bool.false_ne_true this

end ContextCalculus.SROIQ.HKSRegularity

#print axioms ContextCalculus.SROIQ.HKSRegularity.strongRanking_of_hks
#print axioms ContextCalculus.SROIQ.HKSRegularity.admittedB_of_hks
#print axioms ContextCalculus.SROIQ.HKSRegularity.compiled_exact_of_hks
#print axioms ContextCalculus.SROIQ.HKSRegularity.nonregular_not_hks
#print axioms ContextCalculus.SROIQ.HKSRegularity.printed_order_not_hks
