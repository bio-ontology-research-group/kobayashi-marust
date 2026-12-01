import ContextCalculus.KoncludeHT.KPrio

/-!
# The priority search with anywhere blockers

The port searches blockers anywhere (the linked-candidate hash), not only
among ancestors.  Here the direct blocking `B` of `KPStep` is arbitrary,
subject to two conditions the port's blocker search is meant to meet:

* `BAnc B T`: every node that Konclude's test blocks against an ancestor is
  directly blocked (the candidate bucket contains the ancestors with a
  superset label; section 6, eighth pass, the flag map);
* `BValid B T`: the root is never blocked, and a directly blocked node whose
  parent is unblocked has a *valid* blocker: an alive, non-root, unblocked
  node passing `KTest` (`is_individual_node_valid_blocker` rejects nominal
  and blocked candidates, then `is_label_concept_optimized_blocking`).

Then the search terminates (`pnext_wellFounded`, from `BAnc` alone) and a
final clash-free state gives a model (`pa_model_of_final`: the state is a
finished graph `QSat` whose directly blocked nodes pass `KTest` against
their chosen blocker, so `OFinal` holds and `opt_model` applies).  Results:
`pa_closes_iff_unsat`, `pa_subsumption_owl`.  Witness: the ancestor blocking
`kB T` meets both conditions (`kB_valid`, `pa_nonvacuous`).
-/

namespace ContextCalculus.KoncludeHT

open QS

/-- Valid blockers: never the root, and a directly blocked node with an
unblocked parent has an alive, unblocked, non-root blocker passing `KTest`. -/
def BValid (B : QS → QNode → Prop) (T : XTerm) : Prop :=
  (∀ S, ¬ B S []) ∧
  ∀ S, S.Inv0 → ∀ y, y ∈ S.alive → B S y → ¬ BBlk B S y.dropLast →
    ∃ w, w ∈ S.alive ∧ ¬ BBlk B S w ∧ w ≠ [] ∧ KTest T S.toQG0 y.dropLast (y.getLast?.getD 0) w

variable {B : QS → QNode → Prop} {T : XTerm} {cl : List XS} {S : QS}

/-- The good blockers of `y`. -/
def GoodB (B : QS → QNode → Prop) (T : XTerm) (S : QS) (y w : QNode) : Prop :=
  w ∈ S.alive ∧ ¬ BBlk B S w ∧ w ≠ [] ∧ KTest T S.toQG0 y.dropLast (y.getLast?.getD 0) w

open Classical in
noncomputable def repB (B : QS → QNode → Prop) (T : XTerm) (S : QS) (y : QNode) : QNode :=
  if h : B S y ∧ ∃ w, GoodB B T S y w then Classical.choose h.2 else y

theorem repB_spec {y : QNode} (h : B S y ∧ ∃ w, GoodB B T S y w) : GoodB B T S y (repB B T S y) := by
  classical
  have : repB B T S y = Classical.choose h.2 := by simp [repB, h]
  rw [this]; exact Classical.choose_spec h.2

theorem repB_self {y : QNode} (h : ¬ B S y) : repB B T S y = y := by
  classical
  simp [repB, h]

/-- The finished graph of a state. -/
noncomputable def QS.toBG (S : QS) (B : QS → QNode → Prop) (T : XTerm) : QGraph :=
  ⟨S.alive, S.label, S.erole, BBlk B S, repB B T S⟩

theorem bblk_child {x : QNode} {k : Nat} (hx : ¬ BBlk B S x) :
    BBlk B S (x ++ [k]) ↔ B S (x ++ [k]) := by
  constructor
  · rintro ⟨z, hz, hd⟩
    rcases (List.prefix_concat_iff).1 hz with h | h
    · subst h; exact hd
    · exact absurd ⟨z, h, hd⟩ hx
  · intro h; exact ⟨_, List.prefix_refl _, h⟩

theorem not_bind_of_active {x : QNode} (h : (S.toBG B T).Active x) : ¬ BInd B S x := by
  rintro ⟨z, hz, hne, hd⟩
  rcases h.2 with h | ⟨z', k, rfl, hz'⟩
  · exact h ⟨z, hz, hd⟩
  · rcases (List.prefix_concat_iff).1 hz with h | h
    · exact hne h
    · exact hz' ⟨z, h, hd⟩

/-- A generating descriptor at an unblocked node of a final state has its
witnesses. -/
theorem req_of_final (h : QAll T cl S) (hnc : ¬ S.Clash T.rias)
    (hfin : ¬ ∃ Gs, KPStep B T cl S Gs) {x : QNode} (hx : x ∈ S.alive) (hb : ¬ BBlk B S x)
    {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role} {f : XS} (hp : s.genPart = some (n, r, f)) :
    S.Req T.rias x n r f := by
  classical
  by_contra hreq
  by_cases hc : ∃ v ∈ QS.genPos x (cl.idxOf s) n, v ∈ S.created
  · exact hreq (h.req x hx s hs n r f hp hc)
  push Not at hc
  have hpl : ¬ ∃ Gs, PLStep B T cl S Gs := fun ⟨Gs, h⟩ => hfin ⟨Gs, .lab h⟩
  have hex : ∃ m, ∃ v, GenApp B T cl S v ∧ v.length = m :=
    ⟨_, x, ⟨hx, hb, s, hs, n, r, f, hp, hreq, hc⟩, rfl⟩
  obtain ⟨v, ⟨hva, hkb, s', hs', n', r', f', hp', hreq', hfresh'⟩, hvl⟩ := Nat.find_spec hex
  refine hfin ⟨_, KPStep.gen_old hnc hpl ?_ hva hkb hs' hp' hreq' hfresh'⟩
  intro u hu hne hg
  have hlt : u.length < v.length := by
    rcases Nat.lt_or_ge u.length v.length with h | h
    · exact h
    · exact absurd (hu.eq_of_length (le_antisymm hu.length_le h)) hne
  have := Nat.find_min' hex ⟨u, hg, rfl⟩
  omega

/-- **A final clash-free state of the priority search with valid blockers is
a finished graph.** -/
theorem bsat_of_final (hV : BValid B T) (h : QAll T cl S) (hnc : ¬ S.Clash T.rias)
    (hfin : ¬ ∃ Gs, KPStep B T cl S Gs) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r) :
    QSat T (S.toBG B T) := by
  classical
  have h0 := h.inv.toInv0
  have hpl : ¬ ∃ Gs, PLStep B T cl S Gs := fun ⟨Gs, h⟩ => hfin ⟨Gs, .lab h⟩
  have act : ∀ x, (S.toBG B T).Active x → x ∈ S.alive ∧ ¬ BInd B S x := fun x hx =>
    ⟨hx.1, not_bind_of_active hx⟩
  have nclash : ∀ x ∈ S.alive, _ := fun x hx => fun hcx => hnc ⟨x, hx, hcx⟩
  refine
    { root := h0.root
      tree := h0.tree
      root_unb := ?_
      down := fun x k ⟨z, hz, hd⟩ => ⟨z, hz.trans (List.prefix_append _ _), hd⟩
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
  · rintro ⟨z, hz, hd⟩
    rw [List.prefix_nil] at hz; subst hz
    exact hV.1 S hd
  · intro x k hx hy
    show repB B T S (x ++ [k]) ∈ S.alive ∧ ¬ BBlk B S (repB B T S (x ++ [k])) ∧
      repB B T S (x ++ [k]) ≠ []
    by_cases hd : B S (x ++ [k])
    · have hdl : (x ++ [k]).dropLast = x := List.dropLast_concat
      obtain ⟨w, hw⟩ := hV.2 S h0 _ hy hd (by rw [hdl]; exact hx)
      have hg := repB_spec (B := B) (T := T) (S := S) ⟨hd, w, hw⟩
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    · rw [repB_self hd]
      exact ⟨hy, fun h' => hd ((bblk_child hx).1 h'), by simp⟩
  · intro y hy
    show repB B T S y = y
    exact repB_self fun h' => hy ⟨y, List.prefix_refl _, h'⟩
  · intro x hx
    have hxa := (act x hx).1
    refine ⟨fun c hc => nclash x hxa (Or.inl ⟨c, hc⟩), fun hc => nclash x hxa (Or.inr (Or.inl hc)),
      fun hc => nclash x hxa (Or.inr (Or.inr (Or.inl hc))),
      fun r c hc => nclash x hxa (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, c, hc⟩))))⟩
  · intro x hx s hs p hp
    by_contra hn; exact hpl ⟨_, .not (act x hx).1 (act x hx).2 hs hp hn⟩
  · intro x hx s hs p q hp
    constructor
    · by_contra hn; exact hpl ⟨_, .and (act x hx).1 (act x hx).2 hs hp hn⟩
    · by_contra hn; exact hpl ⟨_, .and₂ (act x hx).1 (act x hx).2 hs hp hn⟩
  · intro x hx s hs p q hp
    by_contra hn; push Not at hn
    exact hpl ⟨_, .or (act x hx).1 (act x hx).2 hs hp hn.1 hn.2⟩
  · intro x hx ρ hρ _ ht
    by_contra hn; exact hpl ⟨_, .rule (act x hx).1 (act x hx).2 hρ ht hn⟩
  · intro x hx δ hδ y hn'
    by_contra hn; exact hpl ⟨_, .domain (act x hx).1 (act x hx).2 hδ hn' hn⟩
  · intro x hx s hs r f hf y hn'
    by_contra hn; exact hpl ⟨_, .all (act x hx).1 (act x hx).2 hs hf hn' hn⟩
  · intro x hx s hs Q f hf R htr hsub y hn'
    by_contra hn; exact hpl ⟨_, .allTrans (act x hx).1 (act x hx).2 hs hf htr hsub hn' hn⟩
  · intro x hx hb s hs r f hf
    obtain ⟨zs, _, hlen, hall, _⟩ := req_of_final h hnc hfin hx hb hs (XS.genPart_ex hf)
    match zs, hlen with
    | [z], _ => exact ⟨z, (hall z (by simp)).1, (hall z (by simp)).2⟩
  · intro x hx hb s hs n r f hp
    obtain ⟨zs, hnd, hlen, hall, _⟩ := req_of_final h hnc hfin hx hb hs (XS.genPart_atLeast hp)
    exact ⟨zs, hnd, hlen, hall⟩
  · intro x hx hb s hs n r c hp
    have hi : ¬ BInd B S x := fun ⟨z, hz, _, hd⟩ => hb ⟨z, hz, hd⟩
    refine ⟨hsimple s (h.inv.labels x s hs) n r c hp, ?_, ?_⟩
    · intro y hn'
      by_contra hn; push Not at hn
      exact hpl ⟨_, .choose hx hi hs hp hn' hn.1 hn.2⟩
    · intro ys hnd hall
      by_contra hlen; push Not at hlen
      set ys' := ys.take (n + 1)
      have hnd' : ys'.Nodup := hnd.sublist (List.take_sublist _ _)
      have hlen' : ys'.length = n + 1 := by simp [ys']; omega
      have hall' : ∀ y ∈ ys', S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y :=
        fun y hy => hall y (List.mem_of_mem_take hy)
      by_cases hpair : ∃ y ∈ ys', ∃ z ∈ ys', y ≠ z ∧ ¬ S.Neq y z
      · exact hpl (plmerge_applicable hx hi hs hp hnd' hlen' hall' hpair)
      · push Not at hpair
        exact nclash x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨s, hs, n, r, c, hp, ys', hnd', hlen', hpair, hall'⟩)))))

/-- The finished graph passes Konclude's conditions with the chosen blockers. -/
theorem bfinal_of_final (hV : BValid B T) (h : QAll T cl S) (hnc : ¬ S.Clash T.rias)
    (hfin : ¬ ∃ Gs, KPStep B T cl S Gs) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r) :
    OFinal T (S.toBG B T) (fun y => BBlk B S y ∧
      KCPath T (S.toBG B T) y.dropLast (y.getLast?.getD 0) (repB B T S y)) := by
  have hQ := bsat_of_final hV h hnc hfin hshiq hsimple
  refine OFinal.of_qsat hQ (fun y h => h.1) ?_
  intro x k hdb
  have hd : B S (x ++ [k]) := (bblk_child hdb.1).1 hdb.2.2
  have hdl : (x ++ [k]).dropLast = x := List.dropLast_concat
  have e2 : (x ++ [k]).getLast?.getD 0 = k := by simp
  obtain ⟨w, hw⟩ := hV.2 S h.inv.toInv0 _ hdb.2.1 hd (by rw [hdl]; exact hdb.1)
  have hg := repB_spec (B := B) (T := T) (S := S) ⟨hd, w, hw⟩
  obtain ⟨-, -, -, hkt⟩ := hg
  rw [hdl, e2] at hkt
  obtain ⟨h1, h2, h3⟩ := hkt
  refine ⟨h1, h2, fun hc => ?_, fun hc => h3.resolve_left fun hcp => hc ⟨hdb.2.2, ?_⟩⟩
  · have h4 := hc.2; rw [hdl, e2] at h4; exact h4
  · rw [hdl, e2]; exact hcp

/-- **Model existence at the final states of the anywhere priority search.** -/
theorem pa_model_of_final {O : XTBox} (hV : BValid B T) (h : QAll T cl S)
    (hnc : ¬ S.Clash T.rias) (hfin : ¬ ∃ Gs, KPStep B T cl S Gs) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hch : T.chains = [])
    (hc : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ S.label [], I.satS s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : XS) ∈ S.label []) :=
  opt_model (bfinal_of_final hV h hnc hfin hshiq hsimple) hch hc

/-- **Exact SHIQ satisfiability for the priority search with anywhere
blockers.** -/
theorem pa_closes_iff_unsat (hB : BAnc B T) (hV : BValid B T) {O : XTBox} (hT : XSound T O)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hch : T.chains = []) (hcl : XClosed T cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    {L : Finset XS} (hL : ∀ s ∈ L, s ∈ cl) :
    KPCloses B T cl (QS.init L) ↔
      ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ L, I.satS s x := by
  constructor
  · exact p_unsat_of_closes hT
  · intro hunsat
    rcases kp_decide hB hcl (QAll.init (T := T) hL) with h | ⟨S', hr, hf, hnc, hq⟩
    · exact h
    · obtain ⟨D, I, hO, x, hx, _⟩ := pa_model_of_final hV hq hnc hf hshiq hsimple hch hcomp
      have hroot := (PReach.root_label hB hcl hr (QAll.init hL)).1
      exact absurd ⟨D, I, hO, x, fun s hs => hx s (hroot (by simp [QS.init, hs]))⟩ hunsat

/-- **The port's blocking on SHIQ with anywhere blockers, against OWL.**  For
every SHIQ TBox and every direct blocking `B` that blocks at least what the
ancestor test blocks and always has valid blockers, the priority search on
`A ⊓ ¬B` terminates and closes exactly when `A ⊑ B` is OWL-entailed. -/
theorem pa_subsumption_owl {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox}
    (hO : O.ShiqFrag) {B : QS → QNode → Prop} (hB : BAnc B (xtop O)) (hV : BValid B (xtop O))
    (a b : Nat) :
    WellFounded (fun S' S => QAll (xtop O) (xcl (xtop O) [.atom a, .atom b]) S ∧
      KPNext B (xtop O) (xcl (xtop O) [.atom a, .atom b]) S S') ∧
    (KPCloses B (xtop O) (xcl (xtop O) [.atom a, .atom b])
        (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) := by
  obtain ⟨h1, h2⟩ := shiq_frag_cl hO a b
  have ha : (⟨.atom a, false⟩ : XS) ∈ xcl (xtop O) [.atom a, .atom b] := xcl_base (by simp [xbase]) _
  have hb : (⟨.atom b, true⟩ : XS) ∈ xcl (xtop O) [.atom a, .atom b] := xcl_base (by simp [xbase]) _
  refine ⟨pnext_wellFounded hB (xcl_closed _ _), ?_⟩
  rw [← x_entails_iff_owl hcn hrn hinm O a b]
  rw [pa_closes_iff_unsat hB hV (xtop_sound O) (xtop_complete O) (by simp [xtop, hO.1])
    (xcl_closed _ _) h1 h2 (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> assumption)]
  constructor
  · intro h D I hO' x hx
    by_contra hnb
    exact h ⟨D, I, hO', x, by intro s hs; simp at hs; rcases hs with rfl | rfl <;> simpa⟩
  · rintro h ⟨D, I, hO', x, hx⟩
    have h1 := hx ⟨.atom a, false⟩ (by simp)
    have h2 := hx ⟨.atom b, true⟩ (by simp)
    simp at h1 h2
    exact h2 (h D I hO' x h1)

/-- **Non-vacuity**: ancestor blocking by Konclude's test meets both
conditions. -/
theorem kB_valid (T : XTerm) : BValid (kB T) T := by
  refine ⟨fun S ⟨w, _, _, h, _⟩ => h rfl, ?_⟩
  intro S h0 y hy ⟨w, hwp, hw0, _, hkt⟩ hpar
  exact ⟨w, alive_prefix h0 (alive_prefix h0 hy (List.dropLast_prefix y)) hwp,
    fun hb => hpar (kblk_prefix hwp hb), hw0, hkt⟩

theorem pa_nonvacuous {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox}
    (hO : O.ShiqFrag) (a b : Nat) :
    WellFounded (fun S' S => QAll (xtop O) (xcl (xtop O) [.atom a, .atom b]) S ∧
      KPNext (kB (xtop O)) (xtop O) (xcl (xtop O) [.atom a, .atom b]) S S') ∧
    (KPCloses (kB (xtop O)) (xtop O) (xcl (xtop O) [.atom a, .atom b])
        (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) :=
  pa_subsumption_owl hcn hrn hinm hO (kB_anc _) (kB_valid _) a b

/-- **A genuine anywhere blocking meeting both conditions**: Konclude's test
against an ancestor, or against any alive node at depth one (a non-ancestor
in general). -/
def bDepth1 (T : XTerm) : QS → QNode → Prop := fun S y =>
  S.KDBlk T y ∨ (2 ≤ y.length ∧ ∃ w, w ∈ S.alive ∧ w.length = 1 ∧
    KTest T S.toQG0 y.dropLast (y.getLast?.getD 0) w)

theorem bDepth1_anc (T : XTerm) : BAnc (bDepth1 T) T := fun _ _ w h => Or.inl ⟨w, h⟩

theorem bDepth1_unb {T : XTerm} {S : QS} {w : QNode} (hw : w.length = 1) :
    ¬ BBlk (bDepth1 T) S w := by
  rintro ⟨z, hz, hd⟩
  have hl := hz.length_le
  rcases hd with ⟨w', hwp, hw0, _, _⟩ | ⟨h2, _⟩
  · have : z.dropLast = [] := by
      apply List.length_eq_zero_iff.1; simp; omega
    rw [this, List.prefix_nil] at hwp; exact hw0 hwp
  · omega

theorem bDepth1_valid (T : XTerm) : BValid (bDepth1 T) T := by
  refine ⟨fun S h => ?_, ?_⟩
  · rcases h with ⟨w, _, _, h, _⟩ | ⟨h, _⟩
    · exact h rfl
    · simp at h
  intro S h0 y hy hd hpar
  rcases hd with ⟨w, hwp, hw0, _, hkt⟩ | ⟨_, w, hwa, hwl, hkt⟩
  · exact ⟨w, alive_prefix h0 (alive_prefix h0 hy (List.dropLast_prefix y)) hwp,
      fun ⟨z, hz, hdz⟩ => hpar ⟨z, hz.trans hwp, hdz⟩, hw0, hkt⟩
  · exact ⟨w, hwa, bDepth1_unb hwl, fun h => by simp [h] at hwl, hkt⟩

theorem pa_nonvacuous_any {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox}
    (hO : O.ShiqFrag) (a b : Nat) :
    WellFounded (fun S' S => QAll (xtop O) (xcl (xtop O) [.atom a, .atom b]) S ∧
      KPNext (bDepth1 (xtop O)) (xtop O) (xcl (xtop O) [.atom a, .atom b]) S S') ∧
    (KPCloses (bDepth1 (xtop O)) (xtop O) (xcl (xtop O) [.atom a, .atom b])
        (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) :=
  pa_subsumption_owl hcn hrn hinm hO (bDepth1_anc _) (bDepth1_valid _) a b

end ContextCalculus.KoncludeHT
