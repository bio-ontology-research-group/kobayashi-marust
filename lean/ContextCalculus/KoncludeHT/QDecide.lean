import ContextCalculus.KoncludeHT.QReq
import ContextCalculus.KoncludeHT.QOpt

/-!
# The exact SHIQ decision

* `QStep.qall` — every rule keeps the full invariant (`QAll`).
* `q_decide` — the search from an invariant state either closes or reaches
  a state where no rule applies and there is no clash.
* `qsat_of_complete`, `ofinal_of_complete` — such a state is a finished graph in the sense of
  `QFinal` (pairwise blocking, saturation of every rule incl. `≥`, choose and
  the `≤` bound).
* `q_closes_iff_unsat` — the SHIQ search closes exactly on unsatisfiable root
  labels.
-/

namespace ContextCalculus.KoncludeHT

open QS

variable {T : XTerm} {cl : List XS} {S : QS}

structure QAll (T : XTerm) (cl : List XS) (S : QS) : Prop where
  inv : QInv cl S
  cinv : CInv cl S
  req : ReqInv T.rias cl S

theorem label_mem_of_qinv {x : QNode} {s : XS} (h : QInv cl (S.addLabel x s)) : s ∈ cl :=
  h.labels x s (by simp [QS.addLabel])

theorem QAll.addLabel (h : QAll T cl S) {x : QNode} {s : XS} (h' : QInv cl (S.addLabel x s)) :
    QAll T cl (S.addLabel x s) :=
  ⟨h', h.cinv.addLabel x s, h.req.addLabel h.inv h.cinv (label_mem_of_qinv h')⟩

theorem QStep.qall (hcl : XClosed T cl) {Gs : List QS} (hs : QStep T cl S Gs) (h : QAll T cl S) :
    ∀ S' ∈ Gs, QAll T cl S' := by
  intro S' hS'
  have hinv := (hs.qinv_measure hcl h.inv S' hS').1
  cases hs with
  | or => simp at hS'; rcases hS' with rfl | rfl <;> exact h.addLabel hinv
  | choose => simp at hS'; rcases hS' with rfl | rfl <;> exact h.addLabel hinv
  | @gen x s n r f hx _ hs' hp _ hfresh =>
      simp at hS'; subst hS'
      exact ⟨hinv, h.cinv.gen h.inv hx hs' n r f hfresh, h.req.gen h.inv h.cinv hx hs' hp hfresh⟩
  | @merge x s n r c ys Gs hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, hyz, hnq, ⟨k, hk⟩, rfl⟩ := honly S' hS'
      exact ⟨hinv, h.cinv.merge x y z, h.req.merge h.inv h.cinv hk hyz hnq (hall z hz).1⟩
  | not => simp at hS'; subst hS'; exact h.addLabel hinv
  | and => simp at hS'; subst hS'; exact h.addLabel hinv
  | and₂ => simp at hS'; subst hS'; exact h.addLabel hinv
  | all => simp at hS'; subst hS'; exact h.addLabel hinv
  | allTrans => simp at hS'; subst hS'; exact h.addLabel hinv
  | rule => simp at hS'; subst hS'; exact h.addLabel hinv
  | domain => simp at hS'; subst hS'; exact h.addLabel hinv

theorem QAll.init {L : Finset XS} (hL : ∀ s ∈ L, s ∈ cl) : QAll T cl (QS.init L) where
  inv :=
    { toInv0 := Inv0.init L
      labels := by
        intro v s hs
        simp only [QS.init] at hs
        split_ifs at hs
        · exact hL s hs
        · simp at hs
      eroles := by intro v r hr; simp [QS.init] at hr
      univ := by
        intro v hv; simp [QS.init] at hv; subst hv
        exact mem_paths.2 ⟨by simp, by simp⟩ }
  cinv :=
    { ctree := by intro x k h; simp [QS.init] at h
      cgen := by intro x k i h; simp [QS.init] at h }
  req := by
    intro x _ s _ n r f _ ⟨v, hv, hvc⟩
    simp [QS.init] at hvc; subst hvc
    obtain ⟨i, _, hi⟩ := QS.genPos_mem.1 hv
    have := congrArg List.length hi; simp at this

def QComplete (T : XTerm) (cl : List XS) (S : QS) : Prop := ¬ ∃ Gs, QStep T cl S Gs

def QOpens (T : XTerm) (cl : List XS) (S : QS) : Prop :=
  ∃ S', Relation.ReflTransGen (QNext T cl) S S' ∧ QComplete T cl S' ∧ ¬ S'.Clash T.rias ∧
    QAll T cl S'

/-- **Dichotomy of the SHIQ search.** -/
theorem q_decide (hcl : XClosed T cl) (h : QAll T cl S) : QCloses T cl S ∨ QOpens T cl S := by
  induction S using (qnext_wellFounded (T := T) hcl).induction with
  | _ S ih =>
    by_cases hc : S.Clash T.rias
    · exact Or.inl (.clash hc)
    by_cases hcomp : QComplete T cl S
    · exact Or.inr ⟨S, .refl, hcomp, hc, h⟩
    simp only [QComplete, not_not] at hcomp
    obtain ⟨Gs, hs⟩ := hcomp
    by_cases hall : ∀ S' ∈ Gs, QCloses T cl S'
    · exact Or.inl (.step hs hall)
    push Not at hall
    obtain ⟨S', hS', hnc⟩ := hall
    have hnext : QNext T cl S S' := ⟨Gs, hs, hS'⟩
    rcases ih S' ⟨h.inv, hnext⟩ (hs.qall hcl h S' hS') with h' | ⟨S'', hr, hc'', hcl'', hq''⟩
    · exact absurd h' hnc
    · exact Or.inr ⟨S'', .head hnext hr, hc'', hcl'', hq''⟩

/-! ## Extraction of a finished graph -/

noncomputable def QS.toQG (S : QS) (T : XTerm) : QGraph := ⟨S.alive, S.label, S.erole, S.Blk T, S.rep T⟩

theorem QS.blk_prefix {S : QS} {a x : QNode} (h : a <+: x) (ha : S.Blk T a) : S.Blk T x := by
  obtain ⟨z, hz, hd⟩ := ha; exact ⟨z, hz.trans h, hd⟩

theorem QS.blk_child {S : QS} {x : QNode} {k : Nat} (hx : ¬ S.Blk T x) :
    S.Blk T (x ++ [k]) ↔ S.DBlk T (x ++ [k]) := by
  constructor
  · rintro ⟨z, hz, hd⟩
    rcases (List.prefix_concat_iff).1 hz with h | h
    · subst h; exact hd
    · exact absurd ⟨z, h, hd⟩ hx
  · intro h; exact ⟨_, List.prefix_refl _, h⟩

theorem QS.rep_spec {S : QS} {y : QNode} (h : S.DBlk T y) : S.BlockedBy T y (S.rep T y) := by
  classical
  have : S.rep T y = Classical.choose h := by simp [QS.rep, h]
  rw [this]; exact Classical.choose_spec h

theorem QS.not_ind_of_active {S : QS} {x : QNode} (h : (S.toQG T).Active x) : ¬ S.Ind T x := by
  rintro ⟨z, hz, hne, hd⟩
  rcases h.2 with h | ⟨z', k, rfl, hz'⟩
  · exact h ⟨z, hz, hd⟩
  · rcases (List.prefix_concat_iff).1 hz with h | h
    · exact hne h
    · exact hz' ⟨z, h, hd⟩


theorem req_of_complete (h : QAll T cl S) (hcomp : QComplete T cl S) {x : QNode}
    (hx : x ∈ S.alive) (hb : ¬ S.Blk T x) {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role}
    {f : XS} (hp : s.genPart = some (n, r, f)) : S.Req T.rias x n r f := by
  by_contra hreq
  by_cases hc : ∃ v ∈ QS.genPos x (cl.idxOf s) n, v ∈ S.created
  · exact hreq (h.req x hx s hs n r f hp hc)
  · push Not at hc
    exact hcomp ⟨_, .gen hx hb hs hp hreq hc⟩

open Classical in
/-- The alternatives of the at-most merge for a list of candidates. -/
noncomputable def mergeAlts (S : QS) (x : QNode) (ys : List QNode) : List QS :=
  ys.flatMap fun y => ys.filterMap fun z =>
    if y ≠ z ∧ ¬ S.Neq y z ∧ (∃ k, y = x ++ [k]) then some (S.merge x y z) else none

theorem merge_applicable (hx : x ∈ S.alive) (hi : ¬ S.Ind T x) {s : XS} (hs : s ∈ S.label x)
    {n : Nat} {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c)) {ys : List QNode}
    (hnd : ys.Nodup) (hlen : ys.length = n + 1)
    (hall : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)
    (hpair : ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) : ∃ Gs, QStep T cl S Gs := by
  classical
  refine ⟨mergeAlts S x ys, .merge hx hi hs hp hnd hlen hall hpair ?_ ?_⟩
  · intro y hy z hz hyz hnq hk
    simp only [mergeAlts, List.mem_flatMap, List.mem_filterMap]
    exact ⟨y, hy, z, hz, by rw [if_pos ⟨hyz, hnq, hk⟩]⟩
  · intro S' hS'
    simp only [mergeAlts, List.mem_flatMap, List.mem_filterMap] at hS'
    obtain ⟨y, hy, z, hz, hif⟩ := hS'
    split_ifs at hif with hc
    · cases hif; exact ⟨y, hy, z, hz, hc.1, hc.2.1, hc.2.2, rfl⟩

/-- **A complete clash-free state is a finished SHIQ graph.** -/
theorem qsat_of_complete (h : QAll T cl S) (hcomp : QComplete T cl S) (hnc : ¬ S.Clash T.rias)
    (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r) :
    QSat T (S.toQG T) := by
  classical
  have h0 := h.inv.toInv0
  have act : ∀ x, (S.toQG T).Active x → x ∈ S.alive ∧ ¬ S.Ind T x := fun x hx =>
    ⟨hx.1, QS.not_ind_of_active hx⟩
  have nclash : ∀ x ∈ S.alive, _ := fun x hx => fun hcx => hnc ⟨x, hx, hcx⟩
  refine
    { root := h0.root
      tree := h0.tree
      root_unb := ?_
      down := fun x k hb => QS.blk_prefix (List.prefix_append _ _) hb
      rep_node := ?_
      rep_self := ?_
      shiq := fun x _ s hs => hshiq s (h.inv.labels x s hs)
      clash := ?_
      not := ?_
      and := ?_
      or := ?_
      rule := ?_
      domain := ?_
      all := ?_
      allTrans := ?_
      ex := ?_
      atLeast := ?_
      atMost := ?_ }
  · rintro ⟨z, hz, w, hb⟩
    rw [List.prefix_nil] at hz; subst hz
    exact hb.2.2.1 rfl
  · intro x k hx hy
    show S.rep T (x ++ [k]) ∈ S.alive ∧ ¬ S.Blk T (S.rep T (x ++ [k])) ∧ S.rep T (x ++ [k]) ≠ []
    have hxa : x ∈ S.alive := h0.tree x k hy
    by_cases hd : S.DBlk T (x ++ [k])
    · have hb := QS.rep_spec hd
      unfold QS.BlockedBy at hb
      rw [List.dropLast_concat] at hb
      exact ⟨alive_prefix h0 hxa hb.1, fun h' => hx (QS.blk_prefix hb.1 h'), hb.2.1⟩
    · have : S.rep T (x ++ [k]) = x ++ [k] := by simp [QS.rep, hd]
      rw [this]
      exact ⟨hy, fun h' => hd ((QS.blk_child hx).1 h'), by simp⟩
  · intro y hy
    show S.rep T y = y
    have : ¬ S.DBlk T y := fun h' => hy ⟨y, List.prefix_refl _, h'⟩
    simp [QS.rep, this]
  · intro x hx
    have hxa := (act x hx).1
    refine ⟨fun c hc => nclash x hxa (Or.inl ⟨c, hc⟩), fun hc => nclash x hxa (Or.inr (Or.inl hc)),
      fun hc => nclash x hxa (Or.inr (Or.inr (Or.inl hc))),
      fun r c hc => nclash x hxa (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, c, hc⟩))))⟩
  · intro x hx s hs p hp
    by_contra hn; exact hcomp ⟨_, .not (act x hx).1 (act x hx).2 hs hp hn⟩
  · intro x hx s hs p q hp
    constructor
    · by_contra hn; exact hcomp ⟨_, .and (act x hx).1 (act x hx).2 hs hp hn⟩
    · by_contra hn; exact hcomp ⟨_, .and₂ (act x hx).1 (act x hx).2 hs hp hn⟩
  · intro x hx s hs p q hp
    by_contra hn; push Not at hn
    exact hcomp ⟨_, .or (act x hx).1 (act x hx).2 hs hp hn.1 hn.2⟩
  · intro x hx ρ hρ _ ht
    by_contra hn; exact hcomp ⟨_, .rule (act x hx).1 (act x hx).2 hρ ht hn⟩
  · intro x hx δ hδ y hn'
    by_contra hn; exact hcomp ⟨_, .domain (act x hx).1 (act x hx).2 hδ hn' hn⟩
  · intro x hx s hs r f hf y hn'
    by_contra hn; exact hcomp ⟨_, .all (act x hx).1 (act x hx).2 hs hf hn' hn⟩
  · intro x hx s hs Q f hf R htr hsub y hn'
    by_contra hn; exact hcomp ⟨_, .allTrans (act x hx).1 (act x hx).2 hs hf htr hsub hn' hn⟩
  · intro x hx hb s hs r f hf
    obtain ⟨zs, _, hlen, hall, _⟩ := req_of_complete h hcomp hx hb hs (XS.genPart_ex hf)
    match zs, hlen with
    | [z], _ => exact ⟨z, (hall z (by simp)).1, (hall z (by simp)).2⟩
  · intro x hx hb s hs n r f hp
    obtain ⟨zs, hnd, hlen, hall, _⟩ := req_of_complete h hcomp hx hb hs (XS.genPart_atLeast hp)
    exact ⟨zs, hnd, hlen, hall⟩
  · intro x hx hb s hs n r c hp
    have hi : ¬ S.Ind T x := fun hi => hb (by
      obtain ⟨z, hz, _, hd⟩ := hi; exact ⟨z, hz, hd⟩)
    refine ⟨hsimple s (h.inv.labels x s hs) n r c hp, ?_, ?_⟩
    · intro y hn'
      by_contra hn; push Not at hn
      exact hcomp ⟨_, .choose hx hi hs hp hn' hn.1 hn.2⟩
    · intro ys hnd hall
      by_contra hlen; push Not at hlen
      set ys' := ys.take (n + 1)
      have hnd' : ys'.Nodup := hnd.sublist (List.take_sublist _ _)
      have hlen' : ys'.length = n + 1 := by simp [ys']; omega
      have hall' : ∀ y ∈ ys', S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y :=
        fun y hy => hall y (List.mem_of_mem_take hy)
      by_cases hpair : ∃ y ∈ ys', ∃ z ∈ ys', y ≠ z ∧ ¬ S.Neq y z
      · exact hcomp (merge_applicable hx hi hs hp hnd' hlen' hall' hpair)
      · push Not at hpair
        exact nclash x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨s, hs, n, r, c, hp, ys', hnd', hlen', hpair, hall'⟩)))))

/-- The finished graph of a complete clash-free state passes Konclude's
optimized blocking conditions (pairwise-blocked nodes by `pw_apath`, the
others by the test the search blocked them with). -/
theorem ofinal_of_complete (h : QAll T cl S) (hcomp : QComplete T cl S) (hnc : ¬ S.Clash T.rias)
    (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r) :
    OFinal T (S.toQG T) (fun y => S.Blk T y ∧
      KCPath T (S.toQG T) y.dropLast (y.getLast?.getD 0) (S.rep T y)) := by
  have hQ := qsat_of_complete h hcomp hnc hshiq hsimple
  refine OFinal.of_qsat hQ (fun y h => h.1) ?_
  intro x k hdb
  have hd : S.DBlk T (x ++ [k]) := (QS.blk_child hdb.1).1 hdb.2.2
  have hs := QS.rep_spec hd
  have e1 : (x ++ [k]).dropLast = x := List.dropLast_concat
  have e2 : (x ++ [k]).getLast?.getD 0 = k := by simp
  obtain ⟨-, -, -, hpw | hkt⟩ := hs
  · rw [e1] at hpw
    have := pw_apath hQ hdb ⟨hpw.1, hpw.2.1, hpw.2.2⟩
    refine ⟨this.1, this.2.1, fun hc => ?_, fun _ => this.2.2⟩
    have h2 := hc.2; rw [e1, e2] at h2; exact h2
  · rw [e1, e2] at hkt
    obtain ⟨h1, h2, h3⟩ := hkt
    refine ⟨h1, h2, fun hc => ?_, fun hc => h3.resolve_left fun hcp => hc ⟨hdb.2.2, ?_⟩⟩
    · have h4 := hc.2; rw [e1, e2] at h4; exact h4
    · rw [e1, e2]; exact hcp

/-- **Model existence for a complete clash-free state** (Konclude's blocking
or pairwise blocking). -/
theorem qmodel_of_complete {O : XTBox} (h : QAll T cl S) (hcomp : QComplete T cl S)
    (hnc : ¬ S.Clash T.rias) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hch : T.chains = [])
    (hc : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ S.label [], I.satS s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : XS) ∈ S.label []) :=
  opt_model (ofinal_of_complete h hcomp hnc hshiq hsimple) hch hc

/-! ## The exact decision -/

theorem QStep.root_label {Gs : List QS} (hs : QStep T cl S Gs) (_h0 : S.Inv0) :
    ∀ S' ∈ Gs, S.label [] ⊆ S'.label [] := by
  intro S' hS'
  cases hs with
  | gen =>
      simp at hS'; subst hS'
      simp only [QS.gen]
      have : ∀ x k n, ([] : QNode) ∉ QS.genPos x k n := by
        intro x k n h; obtain ⟨i, _, hi⟩ := QS.genPos_mem.1 h; have := congrArg List.length hi; simp at this
      rw [if_neg (this _ _ _)]
  | merge _ _ _ _ _ _ _ _ _ honly =>
      obtain ⟨y, _, z, _, _, _, _, rfl⟩ := honly S' hS'
      exact merge_label_sub S _ _ _ _
  | or => simp at hS'; rcases hS' with rfl | rfl <;> exact addLabel_sub S _ _ _
  | choose => simp at hS'; rcases hS' with rfl | rfl <;> exact addLabel_sub S _ _ _
  | _ => simp at hS'; subst hS'; exact addLabel_sub S _ _ _

theorem QReach.root_label (hcl : XClosed T cl) {S S' : QS}
    (h : Relation.ReflTransGen (QNext T cl) S S') (hq : QAll T cl S) :
    S.label [] ⊆ S'.label [] ∧ QAll T cl S' := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, hq⟩
  | tail _ hn ih =>
      obtain ⟨Gs, hs, hS'⟩ := hn
      exact ⟨ih.1.trans (hs.root_label ih.2.inv.toInv0 _ hS'), hs.qall hcl ih.2 _ hS'⟩

/-- **Exact SHIQ satisfiability decision.**  For a terminology that is sound
and complete for the TBox, without role chains, and a closure satisfying the
SHIQ conditions, the SHIQ search (any strategy, merging and pruning
included) closes on the root label `L` exactly when `L` is unsatisfiable. -/
theorem q_closes_iff_unsat {O : XTBox} (hT : XSound T O)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hch : T.chains = []) (hcl : XClosed T cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    {L : Finset XS} (hL : ∀ s ∈ L, s ∈ cl) :
    QCloses T cl (QS.init L) ↔
      ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ L, I.satS s x := by
  constructor
  · exact q_unsat_of_closes hT
  · intro hunsat
    rcases q_decide hcl (QAll.init (T := T) hL) with h | ⟨S', hr, hc', hnc, hq⟩
    · exact h
    · obtain ⟨D, I, hO, x, hx, _⟩ := qmodel_of_complete hq hc' hnc hshiq hsimple hch hcomp
      have hroot := (QReach.root_label hcl hr (QAll.init hL)).1
      exact absurd ⟨D, I, hO, x, fun s hs => hx s (hroot (by simp [QS.init, hs]))⟩ hunsat

/-- **Exact SHIQ subsumption test.** -/
theorem q_subsumption_exact {O : XTBox} (hT : XSound T O)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hch : T.chains = []) (hcl : XClosed T cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    {a b : Nat} (ha : (⟨.atom a, false⟩ : XS) ∈ cl) (hb : (⟨.atom b, true⟩ : XS) ∈ cl) :
    QCloses T cl (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.sat (.atom a) x → I.sat (.atom b) x := by
  rw [q_closes_iff_unsat hT hcomp hch hcl hshiq hsimple (by
    intro s hs; simp at hs; rcases hs with rfl | rfl <;> assumption)]
  constructor
  · intro h D I hO x hx
    by_contra hnb
    exact h ⟨D, I, hO, x, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> simpa⟩
  · rintro h ⟨D, I, hO, x, hx⟩
    have h1 := hx ⟨.atom a, false⟩ (by simp)
    have h2 := hx ⟨.atom b, true⟩ (by simp)
    simp at h1 h2
    exact h2 (h D I hO x h1)

end ContextCalculus.KoncludeHT
