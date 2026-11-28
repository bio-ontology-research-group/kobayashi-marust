import ContextCalculus.KoncludeHT.Graph

/-!
# Soundness of refutation for the Konclude-port calculus

Every rule application preserves realizability: if a model of the
terminology realizes the graph, it realizes one of the alternatives.  Hence
a closed search (`Closes`) proves that the initial label is unsatisfiable.
This is the direction that justifies every *positive* published answer of
the bridge: an unsatisfiable class, a subsumption `A ⊑ B` from a closed
`A ⊓ ¬B` test, and an inconsistent ontology.
-/

namespace ContextCalculus.KoncludeHT

variable {D : Type}

namespace Graph

/-- `f` maps the nodes of `G` into a model so that every label and every
edge holds. -/
def Realizes (G : Graph) (I : Interp D) (f : Node → D) : Prop :=
  (∀ x ∈ G.nodes, ∀ s ∈ G.label x, I.satSC s (f x)) ∧
  (∀ x k, x ++ [k] ∈ G.nodes → ∀ r ∈ G.edge (x ++ [k]), I.rel r (f x) (f (x ++ [k])))

theorem Realizes.nbr {G : Graph} {I : Interp D} {f : Node → D} {H : List RIA}
    (hH : ∀ a ∈ H, I.modelsRIA a) (hR : G.Realizes I f) {x y : Node} {r : Role}
    (hn : G.Nbr H x r y) : I.rel r (f x) (f y) := by
  rcases hn with ⟨_, hy, ⟨k, rfl, r', hr', hsub⟩ | ⟨k, rfl, r', hr', hsub⟩⟩
  · exact SubRole.sound I hH hsub _ _ (hR.2 x k hy r' hr')
  · rename_i hx
    have h := hR.2 y k hx r' hr'
    exact SubRole.sound I hH hsub _ _ ((I.rel_inverse r' _ _).2 h)

theorem Realizes.addLabel {G : Graph} {I : Interp D} {f : Node → D} (hR : G.Realizes I f)
    {x : Node} {s : SC} (hs : I.satSC s (f x)) : (G.addLabel x s).Realizes I f := by
  refine ⟨?_, hR.2⟩
  intro y hy t ht
  rw [addLabel_label] at ht
  split_ifs at ht with h
  · subst h
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hs
    · exact hR.1 y hy t ht
  · exact hR.1 y hy t ht

theorem Realizes.newChild {G : Graph} {I : Interp D} {f : Node → D} (hR : G.Realizes I f)
    (hT : G.Tree) {x : Node} {k : Nat} {r : Role} {fl : SC} {w : D}
    (hfresh : x ++ [k] ∉ G.nodes) (hrel : I.rel r (f x) w) (hw : I.satSC fl w) :
    (G.newChild x k r fl).Realizes I (Function.update f (x ++ [k]) w) := by
  classical
  refine ⟨?_, ?_⟩
  · intro y hy t ht
    simp only [Graph.newChild, Finset.mem_insert] at hy ht
    by_cases hyc : y = x ++ [k]
    · subst hyc
      simp at ht
      subst ht
      simpa using hw
    · rcases hy with hy | hy
      · exact absurd hy hyc
      · rw [Function.update_of_ne hyc] at ht
        rw [Function.update_of_ne hyc]
        exact hR.1 y hy t ht
  · intro z j hz t ht
    simp only [Graph.newChild, Finset.mem_insert] at hz ht
    have hxc : x ≠ x ++ [k] := by
      intro h; have := congrArg List.length h; simp at this
    by_cases hzc : z ++ [j] = x ++ [k]
    · rw [hzc] at ht
      simp at ht
      subst ht
      have hzx : z = x := (List.append_inj' hzc rfl).1
      subst hzx
      rw [hzc, Function.update_self, Function.update_of_ne hxc]
      exact hrel
    · rcases hz with hz | hz
      · exact absurd hz hzc
      · rw [Function.update_of_ne hzc] at ht
        have hzn : z ∈ G.nodes := hT.2 z j hz
        have hz' : z ≠ x ++ [k] := fun h => hfresh (h ▸ hzn)
        rw [Function.update_of_ne hzc, Function.update_of_ne hz']
        exact hR.2 z j hz t ht

end Graph

/-! ## Descriptor semantics -/

theorem SC.notPart_sound (I : Interp D) {s p : SC} (h : s.notPart = some p) {x : D}
    (hs : I.satSC s x) : I.satSC p x := by
  rcases s with ⟨c, b⟩
  cases c <;> simp [SC.notPart] at h
  subst h
  cases b <;> simp_all [Interp.sat]

theorem SC.andParts_sound (I : Interp D) {s p q : SC} (h : s.andParts = some (p, q)) {x : D}
    (hs : I.satSC s x) : I.satSC p x ∧ I.satSC q x := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.andParts] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [Interp.sat, not_or]

theorem SC.orParts_sound (I : Interp D) {s p q : SC} (h : s.orParts = some (p, q)) {x : D}
    (hs : I.satSC s x) : I.satSC p x ∨ I.satSC q x := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.orParts] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    (simp_all [Interp.sat]; try tauto)

theorem SC.exFiller_sound (I : Interp D) {s f : SC} {r : Role} (h : s.exFiller = some (r, f))
    {x : D} (hs : I.satSC s x) : ∃ y, I.rel r x y ∧ I.satSC f y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.exFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [Interp.sat]

theorem SC.allFiller_sound (I : Interp D) {s f : SC} {r : Role} (h : s.allFiller = some (r, f))
    {x y : D} (hs : I.satSC s x) (hxy : I.rel r x y) : I.satSC f y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.allFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [Interp.sat]

theorem SC.retarget_sound (I : Interp D) {H : List RIA} (hH : ∀ a ∈ H, I.modelsRIA a)
    {s f : SC} {S R : Role} (h : s.allFiller = some (S, f)) (htr : I.TransRole R.name)
    (hsub : SubRole H R S) {x y : D} (hs : I.satSC s x) (hxy : I.rel R x y) :
    I.satSC (s.retarget R) y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.allFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [SC.retarget, Interp.satSC, Interp.sat, if_true, if_false,
      Bool.false_eq_true] at hs ⊢
  · rintro ⟨z, hz, hc⟩
    exact hs ⟨z, SubRole.sound I hH hsub _ _ (I.rel_trans htr hxy hz), hc⟩
  · intro z hz
    exact hs z (SubRole.sound I hH hsub _ _ (I.rel_trans htr hxy hz))

/-! ## Local soundness -/

theorem Graph.newChild_tree {G : Graph} (hT : G.Tree) {x : Node} (hx : x ∈ G.nodes)
    (k : Nat) (r : Role) (f : SC) : (G.newChild x k r f).Tree := by
  refine ⟨Finset.mem_insert_of_mem hT.1, ?_⟩
  intro z j hz
  simp only [Graph.newChild, Finset.mem_insert] at hz ⊢
  rcases hz with hz | hz
  · right
    rw [(List.append_inj' hz rfl).1]; exact hx
  · exact Or.inr (hT.2 z j hz)

theorem Step.tree {bm : BlockMode} {T : Terminology} {cl : List SC} {G : Graph}
    {Gs : List Graph} (h : Step bm T cl G Gs) (hT : G.Tree) : ∀ G' ∈ Gs, G'.Tree := by
  intro G' hG'
  cases h with
  | some hx _ _ _ _ _ =>
      simp only [List.mem_singleton] at hG'; subst hG'
      exact Graph.newChild_tree hT hx _ _ _
  | or => simp at hG'; rcases hG' with rfl | rfl <;> exact hT
  | _ => simp only [List.mem_singleton] at hG'; subst hG'; exact hT

theorem Step.sound {bm : BlockMode} {T : Terminology} {cl : List SC} {G : Graph}
    {Gs : List Graph} (h : Step bm T cl G Gs) (I : Interp D) (hI : I.modelsTerm T)
    (hT : G.Tree) {f : Node → D} (hR : G.Realizes I f) :
    ∃ G' ∈ Gs, ∃ f' : Node → D, G'.Realizes I f' ∧ f' [] = f [] := by
  cases h with
  | not hx _ hs hp _ =>
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (SC.notPart_sound I hp (hR.1 _ hx _ hs)), rfl⟩
  | and hx _ hs hp _ =>
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (SC.andParts_sound I hp (hR.1 _ hx _ hs)).1, rfl⟩
  | and₂ hx _ hs hp _ =>
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (SC.andParts_sound I hp (hR.1 _ hx _ hs)).2, rfl⟩
  | or hx _ hs hp _ _ =>
      rcases SC.orParts_sound I hp (hR.1 _ hx _ hs) with h | h
      · exact ⟨_, by simp, f, hR.addLabel h, rfl⟩
      · exact ⟨_, by simp, f, hR.addLabel h, rfl⟩
  | some hx _ hs hf _ hfresh =>
      rcases SC.exFiller_sound I hf (hR.1 _ hx _ hs) with ⟨w, hw, hfw⟩
      refine ⟨_, List.mem_singleton_self _, _, hR.newChild hT hfresh hw hfw, ?_⟩
      exact Function.update_of_ne (by simp) _ _
  | all hx _ hs hf hn _ =>
      have hrel := hR.nbr hI.2.2.1 hn
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (SC.allFiller_sound I hf (hR.1 _ hx _ hs) hrel), rfl⟩
  | rule hx _ hρ htrig _ =>
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (hI.1 _ hρ _ fun t ht => hR.1 _ hx _ (htrig t ht)), rfl⟩
  | domain hx _ hδ hn _ =>
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (hI.2.1 _ hδ _ _ (hR.nbr hI.2.2.1 hn)), rfl⟩
  | allTrans hx _ hs hf htr hsub hn _ =>
      exact ⟨_, List.mem_singleton_self _, f,
        hR.addLabel (SC.retarget_sound I hI.2.2.1 hf (hI.2.2.2 _ htr) hsub (hR.1 _ hx _ hs)
          (hR.nbr hI.2.2.1 hn)), rfl⟩

theorem Graph.Realizes.not_clash {G : Graph} {I : Interp D} {f : Node → D}
    (hR : G.Realizes I f) : ¬ G.Clash := by
  rintro ⟨x, hx, ⟨c, h1, h2⟩ | h | h⟩
  · have a := hR.1 x hx _ h1
    have b := hR.1 x hx _ h2
    simp at a b; exact b a
  · have := hR.1 x hx _ h; simp [Interp.sat] at this
  · have := hR.1 x hx _ h; simp [Interp.sat] at this

/-- **Soundness of refutation.**  A closed search tree has no realization in
any model of the terminology. -/
theorem Closes.no_realization {bm : BlockMode} {T : Terminology} {cl : List SC}
    {G : Graph} (h : Closes bm T cl G) (I : Interp D) (hI : I.modelsTerm T) (hT : G.Tree)
    (f : Node → D) : ¬ G.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hc
  | step hs _ ih =>
      intro hR
      rcases hs.sound I hI hT hR with ⟨G', hG', f', hR', _⟩
      exact ih G' hG' (hs.tree hT G' hG') f' hR'

theorem Graph.init_realizes {S : Finset SC} {I : Interp D} {x : D}
    (hx : ∀ t ∈ S, I.satSC t x) : (Graph.init S).Realizes I (fun _ => x) := by
  refine ⟨?_, ?_⟩
  · intro y hy t ht
    simp [Graph.init] at hy; subst hy
    simp [Graph.init] at ht
    exact hx t ht
  · intro z j hz
    simp [Graph.init] at hz

/-- **Soundness of the published unsatisfiability answer.**  If the
exhaustive search closes the initial graph with root label `S`, then `S` is
unsatisfiable with respect to every TBox the terminology is faithful to. -/
theorem unsat_of_closes {bm : BlockMode} {T : Terminology} {O : TBox} {cl : List SC}
    (hF : Faithful T O) {S : Finset SC} (h : Closes bm T cl (Graph.init S)) :
    ¬ ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ t ∈ S, I.satSC t x := by
  rintro ⟨D, I, hO, x, hx⟩
  exact h.no_realization I (hF.sound D I hO) (Graph.init_tree S) _ (Graph.init_realizes hx)

end ContextCalculus.KoncludeHT
