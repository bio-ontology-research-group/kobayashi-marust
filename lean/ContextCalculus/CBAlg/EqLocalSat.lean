import ContextCalculus.CBAlg.EqGlobal

/-!
# One element of any interpretation, from the local model of its context

`EqGlobal.modelE_sat` proves the ontology at every node of one unfolding.
The argument is local: at a node it needs the node's local model (its
facts), the values of the node's local normal forms in the interpretation
(`x` the element itself, `y` its predecessor, `f_i(x)` its successors), and
agreement of the local model with the interpretation on atoms between the
element and those values.  `local_sat` states the argument for any
interpretation `I` and element `d`, so that the joined model of H5 (ground
elements and the trees below them, docs/CB-ALGORITHM-PROOF.md section 4.56)
can use it at every tree node.

Data: `δ n` is the element a local normal form denotes (`none`: no node,
no true atom over it), `gv` a total version used for Skolem terms
(`I.fn i d = gv (nf (f_i))`).
-/

namespace ContextCalculus.CBAlg.EqGlobal

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg.EqPred

set_option linter.unusedSectionVars false

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- A local predicate atom read between `d` and the value `e` of its term. -/
def gq {D : Type} (I : Interp F Con Rol D) (d e : D) : PS Con Rol → Prop
  | .c B => I.conc B e
  | .o R => I.role R d e
  | .i R => I.role R e d

theorem term_of_hasF {a : OA F Con Rol} {i : F} (hi : a.term? = some (.f i)) (σ : ℕ → NT F) :
    tOf σ a = some (.f i) := by
  cases a with
  | cx B => cases hi
  | cn B t => simp only [OA.term?, Option.some.injEq] at hi; subst hi; rfl
  | out R t => simp only [OA.term?, Option.some.injEq] at hi; subst hi; rfl
  | inn R t => simp only [OA.term?, Option.some.injEq] at hi; subst hi; rfl

/-- **The ontology at one element, from the local model of its context.** -/
theorem local_sat [Fintype F] {O : List (OClauseE F Con Rol)} {st : CS F Con Rol Ctx} {fr : F → ℕ}
    {lr : Ctx → Bool × GA F Con Rol → ℕ} (hcl : ClosedE O st fr lr)
    (hg : ∀ oc ∈ O, GuardedE oc) (hineq : IneqOK O)
    {D : Type} (I : Interp F Con Rol D) (d : D) {v : Ctx} {nf : LT F → LT F}
    {J : PS Con Rol → LT F → Prop}
    (hsat : ∀ c ∈ st.S v, c.sat (val nf J)) (hsupp : AllSupp st lr v nf J)
    (hidem : ∀ u, nf (nf u) = nf u) (hnfx : nf none = none) (hnfy : nf (some .y) = some .y)
    (hnfF : ∀ i, nf (some (.f i)) ≠ none)
    (δ : LT F → Option D) (gv : LT F → D) (hx : δ none = some d)
    (hgv : ∀ n e, δ n = some e → gv n = e)
    (hfn : ∀ i, I.fn i d = gv (nf (some (.f i))))
    (hagree : ∀ q n e, nf n = n → δ n = some e → ¬ SelfP q n → (J q n ↔ gq I d e q))
    (halive : ∀ q n, nf n = n → J q n → δ n ≠ none)
    (hnb : ∀ e', (∃ R, I.role R d e' ∨ I.role R e' d) →
      ∃ n : NT F, nf (some n) = some n ∧ δ (some n) = some e')
    (hinj : ∀ a b, nf a = a → nf b = b → δ a ≠ none → δ a = δ b → a = b) :
    ∀ oc ∈ O, ∀ e : ℕ → D, (∀ a ∈ oc.body, holdsO I d e a) →
      (∃ a ∈ oc.head, holdsO I d e a) ∨ (∃ q ∈ oc.heq, evalO I d e q.1 = evalO I d e q.2) ∨
        (∃ q ∈ oc.hne, evalO I d e q.1 ≠ evalO I d e q.2) := by
  classical
  intro oc hoc e hbody
  obtain ⟨hnoF, hguard, hguardE⟩ := hg oc hoc
  -- the local name of a neighbour
  have hnbz : ∀ j, (∃ g ∈ oc.body, g.guards j) →
      ∃ n : NT F, nf (some n) = some n ∧ δ (some n) = some (e j) := by
    rintro j ⟨g, hgb, hgj⟩
    apply hnb
    have hh := hbody g hgb
    cases g with
    | cx _ => exact hgj.elim
    | cn _ _ => exact hgj.elim
    | out R t =>
      cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk; exact ⟨R, Or.inl hh⟩
    | inn R t =>
      cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk; exact ⟨R, Or.inr hh⟩
  let σ : ℕ → NT F := fun j =>
    if h : ∃ n : NT F, nf (some n) = some n ∧ δ (some n) = some (e j) then Classical.choose h
    else .y
  have hσ : ∀ j, (∃ g ∈ oc.body, g.guards j) →
      nf (some (σ j)) = some (σ j) ∧ δ (some (σ j)) = some (e j) := by
    intro j hj
    have h := hnbz j hj
    simp only [σ, dif_pos h]
    exact Classical.choose_spec h
  -- the value of an ontology term
  have hval : ∀ t : OT F, (∀ j, t = .z j → ∃ g ∈ oc.body, g.guards j) →
      evalO I d e t = gv (nf (some (instT σ t))) := by
    intro t ht
    cases t with
    | z j =>
      obtain ⟨hn, hd⟩ := hσ j (ht j rfl)
      show e j = gv (nf (some (σ j)))
      rw [hn, hgv _ _ hd]
    | f i => exact hfn i
  -- atoms without Skolem terms: a normal form with a value
  have hnoFt : ∀ a ∈ oc.body ++ oc.head, (∀ i, a.term? ≠ some (.f i)) →
      nf (tOf σ a) = tOf σ a ∧ ∃ e', δ (tOf σ a) = some e' ∧
        (holdsO I d e a ↔ gq I d e' (qOf a)) := by
    intro a ha hnf
    cases a with
    | cx B => exact ⟨hnfx, d, hx, Iff.rfl⟩
    | cn B t =>
      cases t with
      | z j =>
        obtain ⟨hn, hd⟩ := hσ j (hguard _ ha j rfl)
        exact ⟨hn, e j, hd, Iff.rfl⟩
      | f i => exact absurd rfl (hnf i)
    | out R t =>
      cases t with
      | z j =>
        obtain ⟨hn, hd⟩ := hσ j (hguard _ ha j rfl)
        exact ⟨hn, e j, hd, Iff.rfl⟩
      | f i => exact absurd rfl (hnf i)
    | inn R t =>
      cases t with
      | z j =>
        obtain ⟨hn, hd⟩ := hσ j (hguard _ ha j rfl)
        exact ⟨hn, e j, hd, Iff.rfl⟩
      | f i => exact absurd rfl (hnf i)
  have hbodyF : ∀ a ∈ oc.body, ∀ i, a.term? ≠ some (.f i) := by
    intro a ha i hi
    have := hnoF a ha
    simp [OA.hasF, hi] at this
  have hbodyL : ∀ a ∈ oc.body, val nf J (instA σ a) := by
    intro a ha
    have hab : a ∈ oc.body ++ oc.head := List.mem_append_left _ ha
    obtain ⟨hn, e', hd, hiff⟩ := hnoFt a hab (hbodyF a ha)
    rw [instA_eq]
    show J (qOf a) (nf (tOf σ a))
    rw [hn, hagree _ _ _ hn hd (not_self_of σ a)]
    exact hiff.1 (hbody a ha)
  have hloc : ∀ oc' ∈ O, (∀ a ∈ oc'.body, a ∈ oc.body) →
      (∃ a ∈ oc'.head, val nf J (instA σ a)) ∨ (∃ p ∈ oc'.heq, val nf J (instQ fr σ p)) ∨
        (∃ p ∈ oc'.hne, ¬ val nf J (instQ fr σ p)) := by
    intro oc' hoc' hsub
    refine hyper_local (hcl.hyper v) (fun a => rfl) hsat hoc' σ (fun b hb => ?_) (fun b hb => ?_)
    · simp only [bodyA, List.mem_toFinset, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have ha' := hsub a ha
      obtain ⟨hn, -⟩ := hnoFt a (List.mem_append_left _ ha') (hbodyF a ha')
      have hV := hbodyL a ha'
      rw [instA_eq] at hV ⊢
      have hJ : J (qOf a) (tOf σ a) := by
        have : J (qOf a) (nf (tOf σ a)) := hV
        rwa [hn] at this
      exact hsupp _ _ hn (not_self_of σ a) hJ
    · simp only [bodyA, List.mem_toFinset, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact hbodyL a (hsub a ha)
  have hterm : ∀ p ∈ oc.heq ++ oc.hne, ∀ t, (t = p.1 ∨ t = p.2) →
      evalO I d e t = gv (nf (some (instT σ t))) := by
    intro p hp t ht
    refine hval t (fun j hj => hguardE p hp j ?_)
    rcases ht with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  have hnfsome : ∀ n : NT F, nf (some n) ≠ none := by
    intro n; cases n
    · rw [hnfy]; simp
    · exact hnfF _
  rcases hloc oc hoc (fun a ha => ha) with ⟨a, ha, hV⟩ | ⟨p, hp, hV⟩ | ⟨p, hp, hV⟩
  · -- a head atom
    left
    refine ⟨a, ha, ?_⟩
    have hab : a ∈ oc.body ++ oc.head := List.mem_append_right _ ha
    rw [instA_eq] at hV
    have hJ : J (qOf a) (nf (tOf σ a)) := hV
    by_cases hF : ∃ i, a.term? = some (.f i)
    · obtain ⟨i, hi⟩ := hF
      have ht := term_of_hasF hi σ
      rw [ht] at hJ
      set n := nf (some (.f i)) with hn
      have hnn : nf n = n := hidem _
      obtain ⟨e', hd⟩ := Option.ne_none_iff_exists'.1 (halive _ _ hnn hJ)
      obtain ⟨n', hn'⟩ := Option.ne_none_iff_exists'.1 (hnfsome (.f i))
      have hns : ¬ SelfP (qOf a) n := by rw [hn, hn']; exact selfP_some _ _
      have hg := (hagree _ _ _ hnn hd hns).1 hJ
      have hfe : I.fn i d = e' := by rw [hfn i, hgv _ _ hd]
      cases a with
      | cx B => cases hi
      | cn B t =>
        simp only [OA.term?, Option.some.injEq] at hi; subst hi
        show I.conc B (I.fn i d) ; rw [hfe]; exact hg
      | out R t =>
        simp only [OA.term?, Option.some.injEq] at hi; subst hi
        show I.role R d (I.fn i d); rw [hfe]; exact hg
      | inn R t =>
        simp only [OA.term?, Option.some.injEq] at hi; subst hi
        show I.role R (I.fn i d) d; rw [hfe]; exact hg
    · push Not at hF
      obtain ⟨hn, e', hd, hiff⟩ := hnoFt a hab hF
      rw [hn] at hJ
      exact hiff.2 ((hagree _ _ _ hn hd (not_self_of σ a)).1 hJ)
  · -- a head equation
    right; left
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_left _ hp
    rw [hterm p hp' p.1 (Or.inl rfl), hterm p hp' p.2 (Or.inr rfl)]
    rw [(val_instQ fr σ p).1 hV]
  · -- a head inequation
    right; right
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_right _ hp
    rw [hterm p hp' p.1 (Or.inl rfl), hterm p hp' p.2 (Or.inr rfl)]
    have hne : nf (some (instT σ p.1)) ≠ nf (some (instT σ p.2)) :=
      fun h => hV ((val_instQ fr σ p).2 h)
    have hside : ∀ t, (t = p.1 ∨ t = p.2) → δ (nf (some (instT σ t))) ≠ none := by
      intro t ht
      have hcr : Creates O oc t := by
        rcases ht with rfl | rfl
        · exact (hineq oc hoc p hp).1
        · exact (hineq oc hoc p hp).2
      cases t with
      | z j =>
        obtain ⟨hn, hd⟩ := hσ j (hguardE p hp' j (ht.elim (fun h => Or.inl h.symm)
          (fun h => Or.inr h.symm)))
        simp only [instT]
        rw [hn, hd]; simp
      | f i =>
        obtain ⟨oc', hoc', hsub, hheq, hhne, a', hhead, hterm'⟩ := hcr
        rcases hloc oc' hoc' hsub with ⟨a, ha, hV'⟩ | ⟨p', hp'', -⟩ | ⟨p', hp'', -⟩
        · rw [hhead, List.mem_singleton] at ha
          subst ha
          rw [instA_eq, term_of_hasF hterm' σ] at hV'
          exact halive _ _ (hidem _) hV'
        · rw [hheq] at hp''; cases hp''
        · rw [hhne] at hp''; cases hp''
    intro heq
    have h1 := hside p.1 (Or.inl rfl)
    have h2 := hside p.2 (Or.inr rfl)
    obtain ⟨e1, hd1⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨e2, hd2⟩ := Option.ne_none_iff_exists'.1 h2
    rw [hgv _ _ hd1, hgv _ _ hd2] at heq
    subst heq
    exact hne (hinj _ _ (hidem _) (hidem _) h1 (hd1.trans hd2.symm))

end ContextCalculus.CBAlg.EqGlobal
