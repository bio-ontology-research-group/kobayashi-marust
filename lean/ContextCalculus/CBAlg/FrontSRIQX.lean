import ContextCalculus.CBAlg.FrontSelfE
import ContextCalculus.CBAlg.FrontSRIQG

/-!
# SRIQ with Self, reflexive and irreflexive roles, end to end

`FrontSRIQG`'s source (ALCHI, number restrictions with inverse roles and
complex fillers, an RBox with chains and transitivity, KM's marker
encoding) together with the Self axioms of `FrontSelf` (`A ⊑ ∃R.Self`,
`∃R.Self ⊑ A`, `A ⊑ ¬∃R.Self`, `Reflexive(R)`, `Irreflexive(R)`) on
**simple** roles (OWL 2 DL's restriction; KM refuses Self on a non-simple
role).

KM's clause set with loop atoms (`kmSGX`) is `kmSG`'s clauses and the loop
clauses `selfClG`; the loop atoms are then eliminated as in `FrontSelfE`.

* **`sriqgx_entails_iff`**, `sriqgx_unsat_iff`, `sriqgx_consistent_iff`:
  the clause set with loop atoms has exactly the source's answers.  The
  RBox closure `closeR` keeps the loop clauses because a simple role's
  closure is the role itself (`role_closeR_simple`).
* **`km_sriqgx_entails_iff`** (and `unsat`, `consistent`): one run of the
  engine instance with equality on the loop-free clause set gives the
  source's answers, under the loop-role condition `LoopOK Lr` for the
  clause set.
* The condition holds on its own in two cases: without number restrictions
  (`loopOK_noCard`, `Lr` every role: `km_srix_entails_iff`) and when every
  Self axiom is negative (`∃R.Self ⊑ A`, `A ⊑ ¬∃R.Self`, `Irreflexive(R)`;
  `loopOK_neg`, `Lr` empty: `km_sriqgx_neg_entails_iff`).
-/

namespace ContextCalculus.CBAlg.FrontSRIQX

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard
  EqGlobal FrontSRIQ FrontQG FrontSRIQG FrontSelf FrontSelfE

/-! ## Lifting clauses with equality -/

section Lift

variable {F Con Rol : Type} {D : Type}

def liftE (oc : OClauseE F Con Rol) : SClauseE F Con Rol :=
  ⟨oc.body.map .o, oc.head.map .o, oc.heq, oc.hne⟩

theorem sModelE_liftE {I : Interp F Con Rol D} {L : List (OClauseE F Con Rol)} :
    SModelE I (L.map liftE) ↔ ModelE I L := by
  constructor
  · intro h oc hoc d e hb
    rcases h (liftE oc) (List.mem_map.2 ⟨oc, hoc, rfl⟩) d e (fun a' ha' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'; exact hb a ha) with ⟨a', ha', hh⟩ | h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact Or.inl ⟨a, ha, hh⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h oc' hoc' d e hb
    obtain ⟨oc, hoc, rfl⟩ := List.mem_map.1 hoc'
    rcases h oc hoc d e (fun a ha => hb (.o a) (List.mem_map.2 ⟨a, ha, rfl⟩)) with ⟨a, ha, hh⟩ | h | h
    · exact Or.inl ⟨.o a, List.mem_map.2 ⟨a, ha, rfl⟩, hh⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem var_o {a : OA F Con Rol} {j : ℕ} (h : (SAt.o a : SAt F Con Rol).var? = some j) :
    a.term? = some (.z j) := by
  simp only [SAt.var?] at h; split at h <;> simp_all

theorem liftE_guarded {oc : OClauseE F Con Rol} (h : GuardedE oc) : (liftE oc).Guarded := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a' ha' => ?_, fun a ha j hj => ?_, fun q hq j hj => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'; exact h1 a ha
  · have ha' : a ∈ (oc.body ++ oc.head).map SAt.o := by simpa [liftE] using ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨g, hg, hgj⟩ := h2 a0 ha0 j (var_o hj)
    exact ⟨.o g, List.mem_map.2 ⟨g, hg, rfl⟩, hgj⟩
  · obtain ⟨g, hg, hgj⟩ := h3 q hq j hj
    exact ⟨.o g, List.mem_map.2 ⟨g, hg, rfl⟩, hgj⟩

theorem creates_liftE {L : List (OClauseE F Con Rol)} {M : List (SClauseE F Con Rol)} {oc : OClauseE F Con Rol} {t : OT F}
    (h : Creates L oc t) : CreatesS (L.map liftE ++ M) (liftE oc) t := by
  rcases t with j | i
  · trivial
  · obtain ⟨oc', hoc', hsub, he, hn, a, hh, ha⟩ := h
    refine ⟨liftE oc', List.mem_append_left _ (List.mem_map.2 ⟨oc', hoc', rfl⟩), fun b' hb' => ?_,
      he, hn, a, by simp [liftE, hh], ha⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact List.mem_map.2 ⟨b, hsub b hb, rfl⟩

/-- `j` is guarded by a role atom: the atom names a role at `j`. -/
theorem roleAt_of_guards {g : SAt F Con Rol} {j : ℕ} (h : g.guards j) : ∃ R, g.roleAt j = some R := by
  rcases g with (B | ⟨B, (k | i)⟩ | ⟨S, (k | i)⟩ | ⟨S, (k | i)⟩) | S <;>
    simp only [SAt.guards, OA.guards] at h <;> simp [SAt.roleAt, h]

/-- **No loop roles**: a guarded clause without loop atoms in its head meets
the loop-role condition for the empty set of loop roles. -/
theorem loopOK_neg {oc : SClauseE F Con Rol} (hg : oc.Guarded) (hs : ∀ R, SAt.self R ∉ oc.head) :
    LoopOK (fun _ => False) oc := by
  obtain ⟨-, h2, h3⟩ := hg
  have ng : ∀ g ∈ oc.body, ∀ j, g.guards j → NGuard (fun _ => False) oc j := fun g hg j hj => by
    obtain ⟨R, hR⟩ := roleAt_of_guards hj
    exact ⟨g, hg, R, hR, id⟩
  refine ⟨fun j hj => ?_, fun a ha j R hR _ => ?_, fun R hR => absurd hR (hs R)⟩
  · obtain ⟨q, hq, hjq⟩ := List.mem_flatMap.1 hj
    have : q.1 = .z j ∨ q.2 = .z j := by
      simp only [List.filterMap_cons, List.filterMap_nil] at hjq
      rcases h1 : q.1 with k | i <;> rcases h2 : q.2 with k' | i' <;>
        simp_all [tvar] <;> omega
    obtain ⟨g, hg, hgj⟩ := h3 q hq j this
    exact ng g hg j hgj
  · obtain ⟨g, hg, hgj⟩ := h2 a ha j (roleAt_var hR)
    exact ng g hg j hgj

/-- **Every role a loop role**: a clause without equations meets the
loop-role condition for the set of all roles. -/
theorem loopOK_noEq {oc : SClauseE F Con Rol} (he : oc.heq = []) (hn : oc.hne = []) :
    LoopOK (fun _ => True) oc :=
  ⟨fun j hj => by simp [eqVars, he, hn] at hj, fun _ _ _ _ _ h => absurd trivial h, fun _ _ => trivial⟩

end Lift

/-! ## The source and KM's clause set with loop atoms -/

section Source

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]

def SModelGX {D : Type} (I : DInterp CN RN D) (O : List (Axiom CN RN)) (X : List (CAxG CN RN))
    (Rb : RBox (RSym RN)) (Xs : List (SelfAx CN RN)) : Prop :=
  SModelG I O X Rb ∧ ∀ x ∈ Xs, SelfHolds I x

def SGXEntails (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN))
    (Xs : List (SelfAx CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), SModelGX I O X Rb Xs → ∀ d, I.conc A d → I.conc B d

def SGXUnsat (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN))
    (Xs : List (SelfAx CN RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), SModelGX I O X Rb Xs → ∀ d, ¬ I.conc A d

def SGXConsistent (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN))
    (Xs : List (SelfAx CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ SModelGX I O X Rb Xs

local notation "SCG" => SClauseE (FQ CN RN) (CM CN RN MK) (RSym RN)

/-- KM's loop clause of a Self axiom over the marker signature. -/
def selfClG : SelfAx CN RN → SCG
  | .sub A R => ⟨[.o (.cx (.inl (.inl A)))], [.self (rsym R)], [], []⟩
  | .sup R A => ⟨[.self (rsym R)], [.o (.cx (.inl (.inl A)))], [], []⟩
  | .neg A R => ⟨[.o (.cx (.inl (.inl A))), .self (rsym R)], [], [], []⟩
  | .refl R => ⟨[], [.self (rsym R)], [], []⟩
  | .irr R => ⟨[.self (rsym R)], [], [], []⟩

/-- A negative Self axiom: the loop only in the body. -/
def _root_.ContextCalculus.CBAlg.FrontSelf.SelfAx.Neg : SelfAx CN RN → Prop
  | .sup .. | .neg .. | .irr .. => True
  | _ => False

variable (intro : Concept CN RN → Bool)

/-- **KM's clause set for SRIQ with Self**, with loop atoms. -/
def kmSGX (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN))
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) (Xs : List (SelfAx CN RN)) : List SCG :=
  (kmSG intro O rs X Mk).map liftE ++ Xs.map selfClG

variable {intro}

/-- The loop clause holds in `J` iff the Self axiom holds in `I`, when `I`
and `J` agree on the class names and on the loops of the axiom's role. -/
theorem selfClG_iff {D : Type} (I : DInterp CN RN D) (J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D)
    (x : SelfAx CN RN) (hc : ∀ A d, I.conc A d ↔ J.conc (.inl (.inl A)) d)
    (hr : ∀ d, evalR I x.role d d ↔ J.role (rsym x.role) d d) :
    SelfHolds I x ↔ SModelE J [selfClG x] := by
  have one : SModelE J [selfClG x] ↔ ∀ (d : D) (e : ℕ → D), (∀ a ∈ (selfClG x).body, holdsS J d e a) →
      ∃ a ∈ (selfClG x).head, holdsS J d e a := by
    constructor
    · intro h d e hb
      rcases h _ (List.mem_singleton_self _) d e hb with h | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
      · exact h
      · cases x <;> simp [selfClG] at hq
      · cases x <;> simp [selfClG] at hq
    · intro h oc hoc d e hb
      rw [List.mem_singleton] at hoc; subst hoc
      exact Or.inl (h d e hb)
  rw [one]
  cases x with
  | sub A R =>
    simp only [SelfAx.role] at hr
    simp only [SelfHolds, selfClG, List.mem_singleton, forall_eq, exists_eq_left, holdsS, holdsO, hr, hc]
    exact ⟨fun h d _ => h d, fun h d => h d (fun _ => d)⟩
  | sup R A =>
    simp only [SelfAx.role] at hr
    simp only [SelfHolds, selfClG, List.mem_singleton, forall_eq, exists_eq_left, holdsS, holdsO, hr, hc]
    exact ⟨fun h d _ => h d, fun h d => h d (fun _ => d)⟩
  | neg A R =>
    simp only [SelfAx.role] at hr
    simp only [SelfHolds, selfClG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      holdsS, holdsO, hr, hc, false_and, exists_false, imp_false, not_and]
    exact ⟨fun h d _ => h d, fun h d => h d (fun _ => d)⟩
  | refl R =>
    simp only [SelfAx.role] at hr
    simp only [SelfHolds, selfClG, List.mem_singleton, forall_eq, exists_eq_left, holdsS, hr,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_const]
    exact ⟨fun h d _ => h d, fun h d => h d (fun _ => d)⟩
  | irr R =>
    simp only [SelfAx.role] at hr
    simp only [SelfHolds, selfClG, List.mem_singleton, forall_eq, holdsS, hr, List.not_mem_nil,
      false_and, exists_false, imp_false]
    exact ⟨fun h d _ => h d, fun h d => h d (fun _ => d)⟩

theorem sModelE_kmSGX {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D}
    {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)}
    {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))} {Xs : List (SelfAx CN RN)} :
    SModelE J (kmSGX intro O rs X Mk Xs) ↔
      ModelE J (kmSG intro O rs X Mk) ∧ ∀ x ∈ Xs, SModelE J [selfClG x] := by
  constructor
  · intro h
    refine ⟨sModelE_liftE.1 (fun oc hoc => h oc (List.mem_append_left _ hoc)), fun x hx oc hoc => ?_⟩
    rw [List.mem_singleton] at hoc; subst hoc
    exact h _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  · rintro ⟨h1, h2⟩ oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact sModelE_liftE.2 h1 oc h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact h2 x hx _ (List.mem_singleton_self _)

variable {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))} {Xs : List (SelfAx CN RN)}

/-- Self axioms on simple roles with bridges for their inverse roles. -/
def SelfOK (Rb : RBox (RSym RN)) (rs : List RN) (Xs : List (SelfAx CN RN)) : Prop :=
  ∀ x ∈ Xs, RoleOK rs x.role ∧ Simple Rb (rsym x.role)

variable (intro)

theorem src_of_kmGX (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) {D : Type}
    {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D}
    (hJ : SModelE J (kmSGX intro O rs X Mk Xs)) :
    ∃ I : DInterp CN RN D, SModelGX I O X Rb Xs ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨hJ0, hJs⟩ := sModelE_kmSGX.1 hJ
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ0
  have hfr : Model J (frB (trG intro O rs X) Mk) := model_embE.1 h1
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hfr
  have hsubJ : SubModel J Rb := subModel_of hsubO hfr
  have hK2 := closeR_modelE hsubJ (cardG_simple hX) h2
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have htr : Model (resI K') (trG intro O rs X) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have hQ : ModelE K' (trQG intro O rs X) :=
    modelE_app.2 ⟨(modelE_embed K' _).2 htr, (modelE_push_iff id Sum.inl id).2 hK2⟩
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI K') oc := fun r hr oc hoc =>
    htr oc (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)))
  refine ⟨red (resI K'), ⟨⟨red_gmodel hcov hneg hcg hng hQ, ?_⟩, fun x hx => ?_⟩, fun A => rfl⟩
  · exact rmodel_congr (fun U hU => rI_red (fun oc h => htr oc (List.mem_append_left _ h)) hinv U hU) hKR
  · refine (selfClG_iff _ J x (fun A d => Iff.rfl) (fun d => ?_)).2 (hJs x hx)
    exact (evalR_red hb (hXs x hx).1 d d).trans (role_closeR_simple hsubJ (hXs x hx).2)

theorem km_of_srcGX (hms : MarkSound (trG intro O rs X) Rb Mk) {D : Type} {I : DInterp CN RN D}
    (hI : SModelGX I O X Rb Xs) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D, SModelE J (kmSGX intro O rs X Mk Xs) ∧
      ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQG_model intro I X hI.1.1 rs
  obtain ⟨hq1, hq2⟩ := modelE_app.1 hQ
  have htr : Model (resI (skQG I X)) (trG intro O rs X) := (modelE_embed _ _).1 hq1
  obtain ⟨m, hm⟩ := hms D (skQG I X) htr hI.1.2
  refine ⟨extM (skQG I X) m, sModelE_kmSGX.2 ⟨modelE_app.2 ⟨model_embE.2 ?_, ?_⟩, fun x hx => ?_⟩,
    fun A => rfl⟩
  · intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQG I X) m)).1 htr oc h
    · exact hm oc h
  · exact (modelE_push_iff id Sum.inl id (J := extM (skQG I X) m)).1 hq2
  · exact (selfClG_iff I _ x (fun A d => Iff.rfl) (fun d => (sk_role I x.role d d).symm)).1 (hI.2 x hx)

variable {intro}

theorem sriqgx_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (hms : MarkSound (trG intro O rs X) Rb Mk)
    (A B : CN) :
    SEntailsE (kmSGX intro O rs X Mk Xs) (.inl (.inl A)) (.inl (.inl B)) ↔ SGXEntails O X Rb Xs A B := by
  constructor
  · intro h D I hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_srcGX intro hms hI
    have := h D J hJ d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D J hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmGX intro hcov hneg hcg hng hadm hsubO hX hinv hXs hJ
    have := h D I hI d (by rw [hc]; exact hA)
    rwa [hc] at this

theorem sriqgx_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (hms : MarkSound (trG intro O rs X) Rb Mk)
    (A : CN) :
    SUnsatE (kmSGX intro O rs X Mk Xs) (.inl (.inl A)) ↔ SGXUnsat O X Rb Xs A := by
  constructor
  · intro h D I hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_srcGX intro hms hI
    exact h D J hJ d (by rw [hc]; exact hA)
  · intro h D J hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmGX intro hcov hneg hcg hng hadm hsubO hX hinv hXs hJ
    exact h D I hI d (by rw [hc]; exact hA)

theorem sriqgx_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (hms : MarkSound (trG intro O rs X) Rb Mk) :
    SConsistentE (kmSGX intro O rs X Mk Xs) ↔ SGXConsistent O X Rb Xs := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    obtain ⟨I, hI, -⟩ := src_of_kmGX intro hcov hneg hcg hng hadm hsubO hX hinv hXs hJ
    exact ⟨D, I, hne, hI⟩
  · rintro ⟨D, I, hne, hI⟩
    obtain ⟨J, hJ, -⟩ := km_of_srcGX intro hms hI
    exact ⟨D, J, hJ, hne⟩

/-! ### Shape conditions of the clause set with loop atoms -/

theorem selfClG_guarded (x : SelfAx CN RN) : (selfClG x : SCG).Guarded := by
  refine ⟨?_, ?_, ?_⟩ <;> cases x <;> simp [selfClG, SAt.hasF, OA.hasF, OA.term?, SAt.var?]

theorem kmSGX_guarded (hmg : ∀ oc ∈ Mk, oc.Guarded) :
    ∀ oc ∈ kmSGX intro O rs X Mk Xs, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact liftE_guarded (kmSG_guarded hmg oc0 h0)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact selfClG_guarded x

theorem kmSGX_ineq : IneqOKS (kmSGX intro O rs X Mk Xs) := by
  intro oc hoc q hq
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    obtain ⟨c1, c2⟩ := kmSG_ineq oc0 h0 q hq
    exact ⟨creates_liftE c1, creates_liftE c2⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    cases x <;> simp [selfClG] at hq

/-- **Without number restrictions every role may have loops.** -/
theorem loopOK_noCard : ∀ oc ∈ kmSGX intro O rs [] Mk Xs, LoopOK (fun _ => True) oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    rcases List.mem_append.1 h0 with h1 | h1
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1
      exact loopOK_noEq rfl rfl
    · simp [cardG] at h1
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    cases x <;> exact loopOK_noEq rfl rfl

/-- **Negative Self axioms need no loop role.** -/
theorem loopOK_negX (hmg : ∀ oc ∈ Mk, oc.Guarded) (hn : ∀ x ∈ Xs, x.Neg) :
    ∀ oc ∈ kmSGX intro O rs X Mk Xs, LoopOK (fun _ => False) oc := by
  intro oc hoc
  refine loopOK_neg (kmSGX_guarded hmg oc hoc) (fun R hR => ?_)
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨a, -, ha⟩ := List.mem_map.1 hR
    cases ha
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := hn x hx
    cases x <;> simp_all [selfClG, SelfAx.Neg]

end Source

/-! ## One run of the engine instance with equality -/

section EndToEnd

open EqRust EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)} {encs : List (Enc CN RN)} {Xs : List (SelfAx CN RN)}

instance instDecMX : DecidableEq (MCon CN RN ⊕ RSym RN) := inferInstance

variable (intro O rs X encs Xs) in
/-- The loop-free clause set of SRIQ with Self. -/
abbrev elimGX := elimSE (kmSGX intro O rs X (mkS encs) Xs)

variable (intro O rs X encs Xs) in
def symsGX : Finset (MCon CN RN ⊕ RSym RN) :=
  symsCE (elimGX intro O rs X encs Xs) ∪ Finset.univ.image (fun A => .inl (.inl (.inl A)))

variable (intro O rs X encs Xs) in
def gxname (A : CN) : FinOf (symsGX intro O rs X encs Xs) := pull _ (.inl (.inl (.inl A)))

theorem mem_symsGX (A : CN) : (.inl (.inl (.inl A)) : MCon CN RN ⊕ RSym RN) ∈ symsGX intro O rs X encs Xs :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

attribute [local irreducible] saturateE runE

variable {fr : GF (elimGX intro O rs X encs Xs) → ℕ} {rid : GR (elimGX intro O rs X encs Xs) → ℕ}

local notation "RGX" => rustSetupE (finLE (elimGX intro O rs X encs Xs) (symsGX intro O rs X encs Xs)) fr rid

/-- **SRIQ with Self, end to end, subsumption for every pair**: under the
loop-role condition, one run of the engine instance with equality on the
loop-free clause set reads off exactly the source's subsumptions. -/
theorem km_sriqgx_entails_iff {Lr : RSym RN → Prop}
    (hL : ∀ oc ∈ kmSGX intro O rs X (mkS encs) Xs, LoopOK Lr oc)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A B : CN) :
    (PClause.bot ∈ saturateE RGX (.inl (some (gxname intro O rs X encs Xs A))) ∨
      unitG (.p (.c (gxname intro O rs X encs Xs B)) none) ∈
        saturateE RGX (.inl (some (gxname intro O rs X encs Xs A)))) ↔ SGXEntails O X Rb Xs A B :=
  (km_selfE_entails_iff hL (kmSGX_guarded (mkS_guarded encs)) kmSGX_ineq Finset.subset_union_left
    hfr hrid (mem_symsGX A) (mem_symsGX B)).trans
    (sriqgx_entails_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv hXs (markSound_mkS (fun e he => (henc e he).1)) A B)

theorem km_sriqgx_unsat_iff {Lr : RSym RN → Prop}
    (hL : ∀ oc ∈ kmSGX intro O rs X (mkS encs) Xs, LoopOK Lr oc)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A : CN) :
    PClause.bot ∈ saturateE RGX (.inl (some (gxname intro O rs X encs Xs A))) ↔ SGXUnsat O X Rb Xs A :=
  (km_selfE_unsat_iff hL (kmSGX_guarded (mkS_guarded encs)) kmSGX_ineq Finset.subset_union_left
    hfr hrid (mem_symsGX A)).trans
    (sriqgx_unsat_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv hXs (markSound_mkS (fun e he => (henc e he).1)) A)

theorem km_sriqgx_consistent_iff {Lr : RSym RN → Prop}
    (hL : ∀ oc ∈ kmSGX intro O rs X (mkS encs) Xs, LoopOK Lr oc)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) :
    PClause.bot ∉ saturateE RGX (.inl none) ↔ SGXConsistent O X Rb Xs :=
  (km_selfE_consistent_iff hL (kmSGX_guarded (mkS_guarded encs)) kmSGX_ineq Finset.subset_union_left
    hfr hrid).trans
    (sriqgx_consistent_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv hXs (markSound_mkS (fun e he => (henc e he).1)))

/-- **SRI with Self (no number restrictions), end to end**: no side
condition on loops. -/
theorem km_srix_entails_iff
    {fr : GF (elimGX intro O rs [] encs Xs) → ℕ} {rid : GR (elimGX intro O rs [] encs Xs) → ℕ}
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ trG intro O rs [], TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs []) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A B : CN) :
    (PClause.bot ∈ saturateE (rustSetupE (finLE (elimGX intro O rs [] encs Xs)
        (symsGX intro O rs [] encs Xs)) fr rid) (.inl (some (gxname intro O rs [] encs Xs A))) ∨
      unitG (.p (.c (gxname intro O rs [] encs Xs B)) none) ∈
        saturateE (rustSetupE (finLE (elimGX intro O rs [] encs Xs) (symsGX intro O rs [] encs Xs)) fr rid)
          (.inl (some (gxname intro O rs [] encs Xs A)))) ↔ SGXEntails O [] Rb Xs A B :=
  km_sriqgx_entails_iff loopOK_noCard hfr hrid hcov hneg (fun _ h => by cases h)
    (fun _ h => by cases h) htr henc hmir hsubT (fun _ h => by cases h) hinv hXs A B

theorem km_srix_unsat_iff
    {fr : GF (elimGX intro O rs [] encs Xs) → ℕ} {rid : GR (elimGX intro O rs [] encs Xs) → ℕ}
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ trG intro O rs [], TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs []) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A : CN) :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimGX intro O rs [] encs Xs)
        (symsGX intro O rs [] encs Xs)) fr rid) (.inl (some (gxname intro O rs [] encs Xs A))) ↔
      SGXUnsat O [] Rb Xs A :=
  km_sriqgx_unsat_iff loopOK_noCard hfr hrid hcov hneg (fun _ h => by cases h)
    (fun _ h => by cases h) htr henc hmir hsubT (fun _ h => by cases h) hinv hXs A

/-- **SRIQ with negative Self axioms, end to end**: no side condition on
loops. -/
theorem km_sriqgx_neg_entails_iff (hn : ∀ x ∈ Xs, x.Neg)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A B : CN) :
    (PClause.bot ∈ saturateE RGX (.inl (some (gxname intro O rs X encs Xs A))) ∨
      unitG (.p (.c (gxname intro O rs X encs Xs B)) none) ∈
        saturateE RGX (.inl (some (gxname intro O rs X encs Xs A)))) ↔ SGXEntails O X Rb Xs A B :=
  km_sriqgx_entails_iff (loopOK_negX (mkS_guarded encs) hn) hfr hrid hcov hneg hcg hng htr henc hmir
    hsubT hX hinv hXs A B

theorem km_sriqgx_neg_unsat_iff (hn : ∀ x ∈ Xs, x.Neg)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A : CN) :
    PClause.bot ∈ saturateE RGX (.inl (some (gxname intro O rs X encs Xs A))) ↔ SGXUnsat O X Rb Xs A :=
  km_sriqgx_unsat_iff (loopOK_negX (mkS_guarded encs) hn) hfr hrid hcov hneg hcg hng htr henc hmir
    hsubT hX hinv hXs A

end EndToEnd

end ContextCalculus.CBAlg.FrontSRIQX
