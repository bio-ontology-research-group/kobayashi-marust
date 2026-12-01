import NfCore.Sem

/-!
# The two model translations and the exactness of the normal forms

`sem_models`: an EL model of `ont` gives a source model of the items (the
Skolem function `f` picks, at an element of the role half's subject, a
successor with the existential's role and filler). `sem_interp`: a source
model of the items gives the EL model `interpOf A M` of `ont`.
`items_exact`: so the items' entailments between named concepts and their
inconsistency are those of `ont`.
-/

namespace NfCore

open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

variable {A : List Nat → Nat} {ps : List (ParsedItem × Ab)}
  {nf3 : List T3} {nf5p : List Nat}

section sel
theorem s_nf1 : ∀ x y : Ab, (Ab.app x y).nf1 = x.nf1 ++ y.nf1 := fun _ _ => rfl
theorem s_nf2 : ∀ x y : Ab, (Ab.app x y).nf2 = x.nf2 ++ y.nf2 := fun _ _ => rfl
theorem s_nf4 : ∀ x y : Ab, (Ab.app x y).nf4 = x.nf4 ++ y.nf4 := fun _ _ => rfl
theorem s_nf5 : ∀ x y : Ab, (Ab.app x y).nf5 = x.nf5 ++ y.nf5 := fun _ _ => rfl
theorem s_nf6 : ∀ x y : Ab, (Ab.app x y).nf6 = x.nf6 ++ y.nf6 := fun _ _ => rfl
theorem s_nf7 : ∀ x y : Ab, (Ab.app x y).nf7 = x.nf7 ++ y.nf7 := fun _ _ => rfl
theorem s_refl : ∀ x y : Ab, (Ab.app x y).refl = x.refl ++ y.refl := fun _ _ => rfl
theorem s_roles : ∀ x y : Ab, (Ab.app x y).roles = x.roles ++ y.roles := fun _ _ => rfl
theorem s_fills : ∀ x y : Ab, (Ab.app x y).fills = x.fills ++ y.fills := fun _ _ => rfl
end sel

/-- The Skolem witness condition: `y` is a successor of `x` for every
existential of `f` whose subject holds at `x`. -/
def Wit {D : Type} (I : ELCompletion.Interp D Nat Nat 0 1) (roles fills : List T3)
    (f : Nat) (x y : D) : Prop :=
  ∀ a r b, (f, a, r) ∈ roles → ((f, a, b) ∈ fills ∨ (b = 0 ∧ ∀ a' b', (f, a', b') ∉ fills)) →
    I.concept a x → I.role r x y ∧ I.concept b y

open Classical in
/-- The source model of an EL model. -/
noncomputable def modelOf {D : Type} (I : ELCompletion.Interp D Nat Nat 0 1)
    (roles fills : List T3) (x0 : D) : TModel D where
  conc := I.concept
  rol := I.role
  const := fun _ => x0
  fn := fun f x => if h : ∃ y, Wit I roles fills f x y then Classical.choose h else x

theorem wit_exists {D : Type} {I : ELCompletion.Interp D Nat Nat 0 1}
    {roles fills : List T3} (hP : PairOK roles fills nf3 nf5p)
    (hm : ∀ c ∈ nf3.map (fun x => ELCompletion.Clause.nf3 x.1 x.2.1 x.2.2) ++ nf5p.map .nf5,
      ELCompletion.satClause I c)
    (f : Nat) (x : D) : ∃ y, Wit I roles fills f x y := by
  by_cases hx : ∃ a r, (f, a, r) ∈ roles ∧ I.concept a x
  · obtain ⟨a, r, hr, hax⟩ := hx
    rcases hP.emit hr with ⟨b, hb, h1, h3⟩ | ⟨hnone, h0⟩
    · by_cases hb1 : b = 1
      · have := hm (.nf5 a) (List.mem_append_right _ (List.mem_map.mpr ⟨a, h1 hb1, rfl⟩))
        exact (this x hax).elim
      · have hs := hm (.nf3 a r b) (List.mem_append_left _
          (List.mem_map.mpr ⟨(a, r, b), h3 hb1, rfl⟩))
        obtain ⟨y, hy1, hy2⟩ := hs x hax
        refine ⟨y, fun a' r' b' hr' hb' _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := hP.runiq hr hr'
        rcases hb' with hb' | ⟨_, hn⟩
        · rw [← hP.funiq hb hb']; exact ⟨hy1, hy2⟩
        · exact (hn _ _ hb).elim
    · have hs := hm (.nf3 a r 0) (List.mem_append_left _
          (List.mem_map.mpr ⟨(a, r, 0), h0, rfl⟩))
      obtain ⟨y, hy1, _⟩ := hs x hax
      refine ⟨y, fun a' r' b' hr' hb' _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := hP.runiq hr hr'
      rcases hb' with hb' | ⟨rfl, _⟩
      · exact (hnone _ _ hb').elim
      · exact ⟨hy1, I.top_true y⟩
  · refine ⟨x, fun a r b hr _ ha => (hx ⟨a, r, hr, ha⟩).elim⟩

theorem fn_wit {D : Type} {I : ELCompletion.Interp D Nat Nat 0 1}
    {roles fills : List T3} (x0 : D) (hex : ∀ f x, ∃ y, Wit I roles fills f x y)
    (f : Nat) (x : D) : Wit I roles fills f x ((modelOf I roles fills x0).fn f x) := by
  have h := hex f x
  simp only [modelOf, dif_pos h]
  exact Classical.choose_spec h

theorem mem_ont_nf1 {d : Ab} {x : Nat × Nat} (h : x ∈ d.nf1) :
    ELCompletion.Clause.nf1 x.1 x.2 ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((List.mem_map_of_mem h))))))))
theorem mem_ont_nf2 {d : Ab} {x : T3} (h : x ∈ d.nf2) :
    ELCompletion.Clause.nf2 x.1 x.2.1 x.2.2 ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ((List.mem_map_of_mem h))))))))
theorem mem_ont_nf3 {d : Ab} {x : T3} (h : x ∈ nf3) :
    ELCompletion.Clause.nf3 x.1 x.2.1 x.2.2 ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ((List.mem_map_of_mem h)))))))
theorem mem_ont_nf4 {d : Ab} {x : T3} (h : x ∈ d.nf4) :
    ELCompletion.Clause.nf4 x.1 x.2.1 x.2.2 ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ((List.mem_map_of_mem h))))))
theorem mem_ont_nf5 {d : Ab} {x : Nat} (h : x ∈ d.nf5 ∨ x ∈ nf5p) :
    ELCompletion.Clause.nf5 x ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (List.mem_append.mpr h)))))
theorem mem_ont_nf6 {d : Ab} {x : Nat × Nat} (h : x ∈ d.nf6) :
    ELCompletion.Clause.nf6 x.1 x.2 ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inl (Or.inr ((List.mem_map_of_mem h))))
theorem mem_ont_nf7 {d : Ab} {x : T3} (h : x ∈ d.nf7) :
    ELCompletion.Clause.nf7 x.1 x.2.1 x.2.2 ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inl (Or.inr ((List.mem_map_of_mem h)))
theorem mem_ont_refl {d : Ab} {x : Nat} (h : x ∈ d.refl) :
    ELCompletion.Clause.reflexive x ∈ ont d nf3 nf5p := by
  simp only [ont, List.mem_append]
  exact Or.inr (List.mem_map_of_mem h)

theorem chain_len {l p : List Nat} (h : p.Perm l) (hl : 2 ≤ l.length) : 2 ≤ p.length := by
  rw [h.length_eq]; exact hl

/-- An EL model of `ont` gives a source model of every item. -/
theorem sem_models (hE : ∀ q ∈ ps, Emit A q.1 q.2)
    (hP : PairOK (Ab.sum (ps.map Prod.snd)).roles (Ab.sum (ps.map Prod.snd)).fills nf3 nf5p)
    {D : Type} (I : ELCompletion.Interp D Nat Nat 0 1)
    (hI : ELCompletion.models I (ont (Ab.sum (ps.map Prod.snd)) nf3 nf5p)) (x0 : D) :
    ∀ it ∈ ps.map Prod.fst, satParsedItem (modelOf I (Ab.sum (ps.map Prod.snd)).roles (Ab.sum (ps.map Prod.snd)).fills x0) it := by
  have hm3 : ∀ c ∈ nf3.map (fun x => ELCompletion.Clause.nf3 x.1 x.2.1 x.2.2) ++ nf5p.map .nf5,
      ELCompletion.satClause I c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact hI _ (mem_ont_nf3 hx)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact hI _ (mem_ont_nf5 (Or.inr hx))
  have hex := wit_exists hP hm3
  have hS : ∀ z ∈ (Ab.sum (ps.map Prod.snd)).nf2, ∀ x,
      I.concept z.1 x → I.concept z.2.1 x → I.concept z.2.2 x :=
    fun z hz x => hI _ (mem_ont_nf2 hz) x
  intro it hit
  have g1 := mem_sum_of hE s_nf1 rfl hit
  have g2 := mem_sum_of hE s_nf2 rfl hit
  have g4 := mem_sum_of hE s_nf4 rfl hit
  have g5 := mem_sum_of hE s_nf5 rfl hit
  have g6 := mem_sum_of hE s_nf6 rfl hit
  have g7 := mem_sum_of hE s_nf7 rfl hit
  have gr := mem_sum_of hE s_refl rfl hit
  have gro := mem_sum_of hE s_roles rfl hit
  have gfi := mem_sum_of hE s_fills rfl hit
  cases it with
  | topCand a =>
      obtain ⟨d, rfl, h⟩ := g1
      intro x; exact hI _ (mem_ont_nf1 (h (0, a) (by simp))) x (I.top_true x)
  | nf5 a =>
      obtain ⟨d, rfl, h⟩ := g5
      intro x; exact hI _ (mem_ont_nf5 (Or.inl (h a (by simp)))) x
  | nf1 a b =>
      obtain ⟨d, rfl, h⟩ := g1
      intro x; exact hI _ (mem_ont_nf1 (h (a, b) (by simp))) x
  | nf2 a b c =>
      obtain ⟨d, rfl, h⟩ := g2
      intro x; exact hI _ (mem_ont_nf2 (h (a, b, c) (by simp))) x
  | nf2Bottom a b =>
      obtain ⟨d, ⟨p, hp, rfl⟩, h⟩ := g2
      intro x ha hb
      exact I.bottom_false x (chain_holds I _ hS p (chain_len hp (by simp)) 1 x h
        (fun e he => by
          rcases List.mem_cons.mp (hp.mem_iff.mp he) with rfl | he
          · exact ha
          · simp at he; subst he; exact hb))
  | naryConj a1 a2 a3 rest t =>
      obtain ⟨d, ⟨p, hp, rfl⟩, h⟩ := g2
      intro x h1 h2 h3 hr
      exact chain_holds I _ hS p (chain_len hp (by simp)) t x h
        (fun e he => by
          rcases List.mem_cons.mp (hp.mem_iff.mp he) with rfl | he
          · exact h1
          rcases List.mem_cons.mp he with rfl | he
          · exact h2
          rcases List.mem_cons.mp he with rfl | he
          · exact h3
          · exact hr e he)
  | naryConjBottom a1 a2 a3 rest =>
      obtain ⟨d, ⟨p, hp, rfl⟩, h⟩ := g2
      intro x h1 h2 h3 hr
      exact I.bottom_false x (chain_holds I _ hS p (chain_len hp (by simp)) 1 x h
        (fun e he => by
          rcases List.mem_cons.mp (hp.mem_iff.mp he) with rfl | he
          · exact h1
          rcases List.mem_cons.mp he with rfl | he
          · exact h2
          rcases List.mem_cons.mp he with rfl | he
          · exact h3
          · exact hr e he))
  | nf3Role a r f =>
      obtain ⟨d, rfl, h⟩ := gro
      have hr : (f, a, r) ∈ (Ab.sum (ps.map Prod.snd)).roles := h (f, a, r) (by simp)
      intro x hx
      have hw := fn_wit x0 hex f x
      rcases hP.emit hr with ⟨b, hb, _, _⟩ | ⟨hn, _⟩
      · exact (hw a r b hr (Or.inl hb) hx).1
      · exact (hw a r 0 hr (Or.inr ⟨rfl, hn⟩) hx).1
  | nf3Filler a b f =>
      obtain ⟨d, rfl, h⟩ := gfi
      have hb : (f, a, b) ∈ (Ab.sum (ps.map Prod.snd)).fills := h (f, a, b) (by simp)
      obtain ⟨r, hr⟩ := hP.fhas hb
      intro x hx
      exact (fn_wit x0 hex f x a r b hr (Or.inl hb) hx).2
  | nf4 r b c =>
      obtain ⟨d, rfl, h⟩ := g4
      intro x hx; exact hI _ (mem_ont_nf4 (h (r, b, c) (by simp))) x hx
  | nf4Top r c =>
      obtain ⟨d, rfl, h⟩ := g4
      intro x ⟨y, hy⟩
      exact hI _ (mem_ont_nf4 (h (r, 0, c) (by simp))) x ⟨y, hy, I.top_true y⟩
  | nf6 r s =>
      obtain ⟨d, rfl, h⟩ := g6
      exact hI _ (mem_ont_nf6 (h (r, s) (by simp)))
  | nf7 r s t =>
      obtain ⟨d, rfl, h⟩ := g7
      exact hI _ (mem_ont_nf7 (h (r, s, t) (by simp)))
  | reflexive r =>
      obtain ⟨d, rfl, h⟩ := gr
      exact hI _ (mem_ont_refl (h r (by simp)))

/-! ### Which item a list entry comes from -/

section emit
variable {it : ParsedItem} {d : Ab}

theorem emit_nf1 (he : Emit A it d) {z : Nat × Nat} (hz : z ∈ d.nf1) :
    (it = .topCand z.2 ∧ z.1 = 0) ∨ it = .nf1 z.1 z.2 := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_nf4 (he : Emit A it d) {z : T3} (hz : z ∈ d.nf4) :
    it = .nf4 z.1 z.2.1 z.2.2 ∨ (it = .nf4Top z.1 z.2.2 ∧ z.2.1 = 0) := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_nf5 (he : Emit A it d) {z : Nat} (hz : z ∈ d.nf5) : it = .nf5 z := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_nf6 (he : Emit A it d) {z : Nat × Nat} (hz : z ∈ d.nf6) : it = .nf6 z.1 z.2 := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_nf7 (he : Emit A it d) {z : T3} (hz : z ∈ d.nf7) : it = .nf7 z.1 z.2.1 z.2.2 := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_refl (he : Emit A it d) {z : Nat} (hz : z ∈ d.refl) : it = .reflexive z := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_roles (he : Emit A it d) {z : T3} (hz : z ∈ d.roles) :
    it = .nf3Role z.2.1 z.2.2 z.1 := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

theorem emit_fills (he : Emit A it d) {z : T3} (hz : z ∈ d.fills) :
    it = .nf3Filler z.2.1 z.2.2 z.1 := by
  cases it <;> simp only [Emit] at he
  all_goals (try (obtain ⟨p, -, rfl⟩ := he))
  all_goals (try subst he)
  all_goals (simp at hz)
  all_goals (subst hz; simp)

/-- An NF2 entry is a direct NF2 item or a link of a conjunction chain. -/
theorem emit_nf2 (he : Emit A it d) {z : T3} (hz : z ∈ d.nf2) :
    it = .nf2 z.1 z.2.1 z.2.2 ∨
    (∃ a b, it = .nf2Bottom a b ∧ ∃ p, p.Perm [a, b] ∧ z ∈ chain A p 1) ∨
    (∃ a1 a2 a3 rest, it = .naryConjBottom a1 a2 a3 rest ∧
      ∃ p, p.Perm (a1 :: a2 :: a3 :: rest) ∧ z ∈ chain A p 1) ∨
    (∃ a1 a2 a3 rest t, it = .naryConj a1 a2 a3 rest t ∧
      ∃ p, p.Perm (a1 :: a2 :: a3 :: rest) ∧ z ∈ chain A p t) := by
  cases it <;> simp only [Emit] at he
  case nf2Bottom a b =>
    obtain ⟨p, hp, rfl⟩ := he
    exact Or.inr (Or.inl ⟨a, b, rfl, p, hp, hz⟩)
  case naryConjBottom a1 a2 a3 rest =>
    obtain ⟨p, hp, rfl⟩ := he
    exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, rest, rfl, p, hp, hz⟩))
  case naryConj a1 a2 a3 rest t =>
    obtain ⟨p, hp, rfl⟩ := he
    exact Or.inr (Or.inr (Or.inr ⟨a1, a2, a3, rest, t, rfl, p, hp, hz⟩))
  all_goals (subst he; simp at hz)
  subst hz; simp

end emit

theorem named_of_item {it : ParsedItem} (hN : ∀ c ∈ itemConcepts it, Named A c)
    {c : Nat} (hc : c ∈ itemConcepts it) : Named A c := hN c hc

/-- A source model of every item gives the EL model `interpOf A M` of `ont`. -/
theorem sem_interp (hA : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p)
    (hE : ∀ q ∈ ps, Emit A q.1 q.2)
    (hP : PairOK (Ab.sum (ps.map Prod.snd)).roles (Ab.sum (ps.map Prod.snd)).fills nf3 nf5p)
    (hN : ∀ it ∈ ps.map Prod.fst, ∀ c ∈ itemConcepts it, Named A c)
    {D : Type} (M : TModel D) (hM : ∀ it ∈ ps.map Prod.fst, satParsedItem M it) :
    ELCompletion.models (interpOf A M) (ont (Ab.sum (ps.map Prod.snd)) nf3 nf5p) := by
  have nm : ∀ {it c}, it ∈ ps.map Prod.fst → c ∈ itemConcepts it → ∀ x,
      (interpOf A M).concept c x ↔ M.conc c x := fun hit hc x => interp_named (hN _ hit _ hc) x
  -- the roles and fillers come from their items
  have hro : ∀ {f a r}, (f, a, r) ∈ (Ab.sum (ps.map Prod.snd)).roles →
      ParsedItem.nf3Role a r f ∈ ps.map Prod.fst := by
    intro f a r h
    obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_roles rfl h
    rw [emit_roles he hz] at hit; exact hit
  have hfi : ∀ {f a b}, (f, a, b) ∈ (Ab.sum (ps.map Prod.snd)).fills →
      ParsedItem.nf3Filler a b f ∈ ps.map Prod.fst := by
    intro f a b h
    obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_fills rfl h
    rw [emit_fills he hz] at hit; exact hit
  intro cl hcl
  simp only [ont, List.mem_append, List.mem_map] at hcl
  rcases hcl with ((((((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) |
    ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
  · -- NF1
    obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_nf1 rfl hz
    rcases emit_nf1 he hz with ⟨rfl, h0⟩ | rfl
    · intro x _
      exact (nm hit (by simp [itemConcepts]) x).mpr (hM _ hit x)
    · intro x hx
      exact (nm hit (by simp [itemConcepts]) x).mpr
        (hM _ hit x ((nm hit (by simp [itemConcepts]) x).mp hx))
  · -- NF2: direct or a chain
    obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_nf2 rfl hz
    have hsat := hM _ hit
    rcases emit_nf2 he hz with rfl | ⟨a, b, rfl, p, hp, hzc⟩ |
      ⟨a1, a2, a3, rest, rfl, p, hp, hzc⟩ | ⟨a1, a2, a3, rest, t, rfl, p, hp, hzc⟩
    · intro x h1 h2
      exact (nm hit (by simp [itemConcepts]) x).mpr (hsat x
        ((nm hit (by simp [itemConcepts]) x).mp h1) ((nm hit (by simp [itemConcepts]) x).mp h2))
    · refine chain_valid hA hA2 p 1 (fun e he => hN _ hit e ?_) ?_ z hzc
      · rcases List.mem_cons.mp (hp.mem_iff.mp he) with rfl | he
        · simp [itemConcepts]
        · simp at he; subst he; simp [itemConcepts]
      · intro x hx
        exact (hsat x (hx _ (hp.mem_iff.mpr (by simp))) (hx _ (hp.mem_iff.mpr (by simp)))).elim
    · refine chain_valid hA hA2 p 1 (fun e he => hN _ hit e ?_) ?_ z hzc
      · simpa [itemConcepts] using hp.mem_iff.mp he
      · intro x hx
        exact (hsat x (hx _ (hp.mem_iff.mpr (by simp))) (hx _ (hp.mem_iff.mpr (by simp)))
          (hx _ (hp.mem_iff.mpr (by simp)))
          (fun e he => hx _ (hp.mem_iff.mpr (by simp [he])))).elim
    · refine chain_valid hA hA2 p t (fun e he => hN _ hit e ?_) ?_ z hzc
      · have := hp.mem_iff.mp he
        simp only [List.mem_cons] at this
        simp only [itemConcepts, List.mem_cons]
        rcases this with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · intro x hx
        exact (nm hit (by simp [itemConcepts]) x).mpr
          (hsat x (hx _ (hp.mem_iff.mpr (by simp))) (hx _ (hp.mem_iff.mpr (by simp)))
          (hx _ (hp.mem_iff.mpr (by simp))) (fun e he => hx _ (hp.mem_iff.mpr (by simp [he]))))
  · -- NF3 from the pairing
    obtain ⟨f, hr, hb⟩ := hP.snd3 hz
    have hitr := hro hr
    intro x hx
    have hax := (nm hitr (by simp [itemConcepts]) x).mp hx
    refine ⟨M.fn f x, hM _ hitr x hax, ?_⟩
    rcases hb with hb | hb
    · have hitf := hfi hb
      exact (nm hitf (by simp [itemConcepts]) _).mpr (hM _ hitf x hax)
    · simp only [hb]; exact interp_top _
  · -- NF4
    obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_nf4 rfl hz
    rcases emit_nf4 he hz with rfl | ⟨rfl, h0⟩
    · intro x ⟨y, hy, hby⟩
      exact (nm hit (by simp [itemConcepts]) x).mpr
        (hM _ hit x ⟨y, hy, (nm hit (by simp [itemConcepts]) y).mp hby⟩)
    · intro x ⟨y, hy, _⟩
      exact (nm hit (by simp [itemConcepts]) x).mpr (hM _ hit x ⟨y, hy⟩)
  · -- NF5: direct, or from a `⊥` filler (impossible for named fillers)
    rcases hz with hz | hz
    · obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_nf5 rfl hz
      rw [emit_nf5 he hz] at hit
      intro x hx; exact hM _ hit x ((nm hit (by simp [itemConcepts]) x).mp hx)
    · obtain ⟨f, r, _, hb⟩ := hP.snd5 hz
      have := (hN _ (hfi hb) 1 (by simp [itemConcepts])).1
      omega
  · obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_nf6 rfl hz
    rw [emit_nf6 he hz] at hit; exact hM _ hit
  · obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_nf7 rfl hz
    rw [emit_nf7 he hz] at hit; exact hM _ hit
  · obtain ⟨it, hit, d, he, hz⟩ := of_mem_sum hE s_refl rfl hz
    rw [emit_refl he hz] at hit; exact hM _ hit

end NfCore
