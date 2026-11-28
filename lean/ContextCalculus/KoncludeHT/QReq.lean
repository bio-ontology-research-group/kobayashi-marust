import ContextCalculus.KoncludeHT.QTerm

/-!
# The requirement invariant of the SHIQ search

Once a generating rule has fired at `x` for a descriptor, its requirement
(`Req`: enough pairwise unequal neighbours with the filler) holds forever
while `x` is alive: label additions and new nodes only add, and a merge of
`y` into `z` keeps the requirement of the parent of `y` by replacing `y`
with `z`, which inherits the label, the edge roles and the inequalities of
`y` (`ReqInv`).  This is what makes "positions are never reused" compatible
with completeness.
-/

namespace ContextCalculus.KoncludeHT

open QS

variable {T : XTerm} {cl : List XS} {S : QS}

/-- Bookkeeping for created positions: created positions are closed under
parents, and every created child position was generated for a descriptor of
the parent's label. -/
structure CInv (cl : List XS) (S : QS) : Prop where
  ctree : ∀ x k, x ++ [k] ∈ S.created → x ∈ S.created
  cgen : ∀ x k i, x ++ [Nat.pair k i] ∈ S.created → ∃ s ∈ S.label x, s ∈ cl ∧ cl.idxOf s = k

def ReqInv (H : List RIA) (cl : List XS) (S : QS) : Prop :=
  ∀ x ∈ S.alive, ∀ s ∈ S.label x, ∀ n r f, s.genPart = some (n, r, f) →
    (∃ v ∈ QS.genPos x (cl.idxOf s) n, v ∈ S.created) → S.Req H x n r f

theorem idxOf_inj {s t : XS} (hs : s ∈ cl) (ht : t ∈ cl) (h : cl.idxOf s = cl.idxOf t) : s = t := by
  have h1 := List.getElem?_idxOf hs
  have h2 := List.getElem?_idxOf ht
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

theorem alive_prefix (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.alive) : ∀ {a}, a <+: x → a ∈ S.alive := by
  induction x using List.reverseRecOn with
  | nil => intro a ha; rw [List.prefix_nil] at ha; subst ha; exact hx
  | append_singleton x k ih =>
      intro a ha
      rcases (List.prefix_concat_iff).1 ha with ha | ha
      · subst ha; exact hx
      · exact ih (h0.tree x k hx) ha

/-- `Req` is monotone. -/
theorem Req.mono {H : List RIA} {S S' : QS} (ha : S.alive ⊆ S'.alive)
    (he : ∀ v ∈ S.alive, S.erole v ⊆ S'.erole v) (hl : ∀ v ∈ S.alive, S.label v ⊆ S'.label v)
    (hn : S.neq ⊆ S'.neq) {x : QNode} {n : Nat} {r : Role} {f : XS} (h : S.Req H x n r f) :
    S'.Req H x n r f := by
  obtain ⟨zs, hnd, hlen, hall, hneq⟩ := h
  refine ⟨zs, hnd, hlen, fun z hz => ?_, fun a ha' b hb hab => ?_⟩
  · obtain ⟨⟨hx, hz', hc⟩, hf⟩ := hall z hz
    refine ⟨⟨ha hx, ha hz', ?_⟩, hl z hz' hf⟩
    rcases hc with ⟨k, h1, r', h2, h3⟩ | ⟨k, h1, r', h2, h3⟩
    · exact Or.inl ⟨k, h1, r', he z hz' h2, h3⟩
    · exact Or.inr ⟨k, h1, r', he x hx h2, h3⟩
  · rcases hneq a ha' b hb hab with h | h
    · exact Or.inl (hn h)
    · exact Or.inr (hn h)

theorem genPos_cgen {x v : QNode} {k n : Nat} (hv : v ∈ QS.genPos x k n) :
    ∃ i, v = x ++ [Nat.pair k i] := by
  obtain ⟨i, _, h⟩ := QS.genPos_mem.1 hv; exact ⟨i, h⟩

/-! ## Label additions -/

theorem CInv.addLabel (hc : CInv cl S) (x : QNode) (s : XS) : CInv cl (S.addLabel x s) where
  ctree := hc.ctree
  cgen := by
    intro u k i hv
    obtain ⟨t, ht, htc, hk⟩ := hc.cgen u k i hv
    refine ⟨t, ?_, htc, hk⟩
    by_cases h : u = x
    · subst h; simp [QS.addLabel, ht]
    · simp [QS.addLabel, Function.update_of_ne h, ht]

theorem addLabel_sub (S : QS) (x : QNode) (s : XS) (v : QNode) :
    S.label v ⊆ (S.addLabel x s).label v := by
  by_cases h : v = x
  · subst h; simp only [QS.addLabel, Function.update_self]; exact Finset.subset_insert _ _
  · simp only [QS.addLabel, Function.update_of_ne h]; exact Finset.Subset.refl _

theorem ReqInv.addLabel {H : List RIA} (hI : QInv cl S) (hc : CInv cl S) (hr : ReqInv H cl S)
    {x : QNode} {s : XS} (hs : s ∈ cl) : ReqInv H cl (S.addLabel x s) := by
  intro x' hx' s' hs' n r f hp ⟨v, hv, hvc⟩
  have hs'c : s' ∈ cl := by
    by_cases h : x' = x
    · subst h
      simp only [QS.addLabel, Function.update_self, Finset.mem_insert] at hs'
      rcases hs' with rfl | h
      · exact hs
      · exact hI.labels _ _ h
    · simp only [QS.addLabel, Function.update_of_ne h] at hs'; exact hI.labels _ _ hs'
  obtain ⟨i, rfl⟩ := genPos_cgen hv
  obtain ⟨t, ht, htc, hk⟩ := hc.cgen x' _ i hvc
  have := idxOf_inj htc hs'c hk
  subst this
  exact Req.mono (S := S) (S' := S.addLabel x s) (fun _ h => h) (fun _ _ => Finset.Subset.refl _)
    (fun v _ => addLabel_sub S x s v) (Finset.Subset.refl _)
    (hr x' hx' t ht n r f hp ⟨_, hv, hvc⟩)

/-! ## Generation -/

theorem pos_inj {x x' : QNode} {k k' i i' : Nat}
    (h : x ++ [Nat.pair k i] = x' ++ [Nat.pair k' i']) : x = x' ∧ k = k' ∧ i = i' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem CInv.gen (hI : QInv cl S) (hc : CInv cl S) {x : QNode} (hx : x ∈ S.alive) {s : XS}
    (hs : s ∈ S.label x) (n : Nat) (r : Role) (f : XS)
    (hfresh : ∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) :
    CInv cl (S.gen x (cl.idxOf s) n r f) where
  ctree := by
    intro u k hv
    simp only [QS.gen, Finset.mem_union, List.mem_toFinset] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl (hc.ctree u k hv)
    · obtain ⟨i, _, hi⟩ := QS.genPos_mem.1 hv
      rw [(List.append_inj' hi rfl).1]; exact Or.inl (hI.aliveC hx)
  cgen := by
    intro u k i hv
    have hxn : x ∉ QS.genPos x (cl.idxOf s) n := QS.not_mem_genPos_self _ _ _
    simp only [QS.gen, Finset.mem_union, List.mem_toFinset] at hv ⊢
    rcases hv with hv | hv
    · obtain ⟨t, ht, htc, hk⟩ := hc.cgen u k i hv
      have hun : u ∉ QS.genPos x (cl.idxOf s) n := fun h => hfresh u h (hc.ctree u _ hv)
      exact ⟨t, by rw [if_neg hun]; exact ht, htc, hk⟩
    · obtain ⟨i', _, hi'⟩ := QS.genPos_mem.1 hv
      obtain ⟨rfl, rfl, rfl⟩ := pos_inj hi'
      exact ⟨s, by rw [if_neg hxn]; exact hs, hI.labels _ _ hs, rfl⟩

theorem ReqInv.gen {H : List RIA} (hI : QInv cl S) (hc : CInv cl S) (hr : ReqInv H cl S)
    {x : QNode} (hx : x ∈ S.alive) {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role} {f : XS}
    (hp : s.genPart = some (n, r, f))
    (hfresh : ∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) :
    ReqInv H cl (S.gen x (cl.idxOf s) n r f) := by
  classical
  set ys := QS.genPos x (cl.idxOf s) n with hys
  have hxn : x ∉ ys := QS.not_mem_genPos_self _ _ _
  have holdA : ∀ v ∈ S.alive, v ∉ ys := fun v hv h => hfresh v h (hI.aliveC hv)
  have hmono : ∀ {x' n' r' f'}, S.Req H x' n' r' f' → (S.gen x (cl.idxOf s) n r f).Req H x' n' r' f' :=
    fun h => Req.mono (S := S) (fun v hv => Finset.mem_union_left _ hv)
      (fun v hv => by simp only [QS.gen]; rw [if_neg (holdA v hv)])
      (fun v hv => by simp only [QS.gen]; rw [if_neg (holdA v hv)])
      (fun p hp => Finset.mem_union_left _ hp) h
  intro x' hx' s' hs' n' r' f' hp' ⟨v, hv, hvc⟩
  simp only [QS.gen, Finset.mem_union, List.mem_toFinset] at hx' hvc
  obtain ⟨i, rfl⟩ := genPos_cgen hv
  rcases hx' with hx' | hx'
  · have hs'o : s' ∈ S.label x' := by
      simp only [QS.gen] at hs'; rwa [if_neg (holdA x' hx')] at hs'
    rcases hvc with hvc | hvc
    · exact hmono (hr x' hx' s' hs'o n' r' f' hp' ⟨_, hv, hvc⟩)
    · obtain ⟨i', _, hi'⟩ := QS.genPos_mem.1 hvc
      obtain ⟨rfl, hk, rfl⟩ := pos_inj hi'
      have := idxOf_inj (hI.labels _ _ hs'o) (hI.labels _ _ hs) hk
      subst this
      rw [hp] at hp'; cases hp'
      refine ⟨ys, QS.genPos_nodup _ _ _, QS.genPos_length _ _ _, fun z hz => ?_, ?_⟩
      · rw [hys] at hz
        refine ⟨⟨Finset.mem_union_left _ hx', by simp [QS.gen, hz], Or.inl ?_⟩, by simp [QS.gen, hz]⟩
        obtain ⟨j, _, hj⟩ := QS.genPos_mem.1 hz
        exact ⟨_, hj, r, by simp [QS.gen, hz], .refl _⟩
      · intro a ha b hb hab
        rw [hys] at ha hb
        left; simp [QS.gen, ha, hb, hab]
  · exfalso
    obtain ⟨j, _, hj⟩ := QS.genPos_mem.1 hx'
    rcases hvc with hvc | hvc
    · exact hfresh _ hx' (hc.ctree _ _ hvc)
    · obtain ⟨i', _, hi'⟩ := QS.genPos_mem.1 hvc
      have := (pos_inj hi').1
      rw [hj] at this
      have := congrArg List.length this; simp at this

end ContextCalculus.KoncludeHT
