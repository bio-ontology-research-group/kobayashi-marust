import ContextCalculus.KoncludeHT.NRExact

/-!
# Role disjointness, asymmetry and irreflexivity

The bridge admits `DisjointObjectProperties(R S)`, `AsymmetricObjectProperty(R)`
(Konclude makes `R` disjoint from `R⁻`) and `IrreflexiveObjectProperty(R)`
(Konclude builds the GCI `⊤ ⊑ ¬∃R.Self`) (`bridge.rs`, role-clause pass).
Irreflexivity is already a GCI of the object language.  Disjointness is a
list `dj` of role pairs with the semantics `R ∩ S = ∅` (`modelsDisj`);
asymmetry is the pair `(R, R⁻)`.

Konclude checks disjoint roles when it installs a link and when it merges
nodes (`createIndividualNodeDisjointRolesLinks`,
`areIndividualNodesDisjointRolesMergeable`); in the model this is one more
clash condition: two nodes that are `R`- and `S`-neighbours of each other
(`NS.DClash`, over the neighbour relation `Nbr` that the `∀` rule uses, so it
covers tree edges, lateral edges, `Self` loops and the role hierarchy).  The
search `RNextD` is the restricted search `RNextC` stopped at such clashes
too; it is a subrelation, so termination carries over (`rnextD_acc`).
Soundness is direct (`rd_inconsistent_of_closes`).  Completeness: the model
built from a complete state (`ntab`) relates two elements only along one
graph pair (`dkey`, `ne_dkey`), so for simple roles (OWL's global restriction
on disjoint properties) a disjointness violation in the model is one in the
state (`ntab_disj`, `nmodel_of_complete_disj`).

Main results: `owl_rdisj_exact` (termination, dichotomy and exact OWL
consistency for SHOIQ + Self + ABox + role disjointness),
`owl_rdisj_subsumption` (the same for subsumption with respect to TBox and
ABox; classification is this statement for every pair of names), and the
OWL readings of asymmetry and irreflexivity (`owl_asym_iff`, `owl_irr_iff`).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

/-- Role disjointness axioms hold: no pair is in both roles. -/
def XInterp.modelsDisj {D : Type} (I : XInterp D) (dj : List (Role × Role)) : Prop :=
  ∀ p ∈ dj, ∀ x y, ¬ (I.rel p.1 x y ∧ I.rel p.2 x y)

/-- The disjointness clash: two nodes that are `R`- and `S`-neighbours. -/
def NS.DClash (H : List RIA) (dj : List (Role × Role)) (S : NS) : Prop :=
  ∃ p ∈ dj, ∃ x y, S.Nbr H x p.1 y ∧ S.Nbr H x p.2 y

/-- The restricted search, stopped at disjointness clashes too. -/
def RNextD (T : XTerm) (cl : List XS) (dj : List (Role × Role)) (S S' : NS) : Prop :=
  ¬ S.DClash T.rias dj ∧ RNextC T cl S S'

inductive RClosesD (T : XTerm) (cl : List XS) (dj : List (Role × Role)) : NS → Prop
  | clash {S : NS} : S.Clash T.rias ∨ S.DClash T.rias dj → RClosesD T cl dj S
  | step {S : NS} {Gs : List NS} : RStep T cl S Gs → (∀ S' ∈ Gs, RClosesD T cl dj S') →
      RClosesD T cl dj S

variable {T : XTerm} {cl : List XS} {dj : List (Role × Role)} {S : NS}

/-! ## Soundness, termination, dichotomy -/

theorem NS.Realizes.not_dclash {D : Type} {I : XInterp D} {f : QNode → D} {H : List RIA}
    (hH : ∀ a ∈ H, I.modelsRIA a) (hdj : I.modelsDisj dj) (hR : S.Realizes I f) :
    ¬ S.DClash H dj := by
  rintro ⟨p, hp, x, y, h1, h2⟩
  exact hdj p hp (f x) (f y) ⟨hR.nbr hH h1, hR.nbr hH h2⟩

theorem RClosesD.no_realization {D : Type} (h : RClosesD T cl dj S) (h0 : S.Inv0)
    (I : XInterp D) (hI : I.modelsTerm T) (hdj : I.modelsDisj dj) (f : QNode → D) :
    ¬ S.Realizes I f := by
  induction h generalizing f with
  | clash hc =>
      intro hR
      rcases hc with hc | hc
      · exact hR.not_clash hI.2.2.1 hc
      · exact hR.not_dclash hI.2.2.1 hdj hc
  | step hs _ ih =>
      intro hR
      obtain ⟨S', hS', f', hR'⟩ := hs.sound h0 I hI hR
      exact ih S' hS' (hs.inv0 h0 S' hS') f' hR'

/-- **Soundness of the search with role disjointness.** -/
theorem rd_inconsistent_of_closes {O : XTBox} {A : XABox} {inds : List Nat} (hT : XSound T O)
    (h : RClosesD T cl dj (NS.init A inds)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ I.modelsDisj dj := by
  rintro ⟨D, I, hO, hA, hdj⟩
  exact h.no_realization (NS.Inv0.init A inds) I (hT D I hO) hdj _ (NS.init_realizes hA)

/-- Termination carries over: `RNextD` is a subrelation of `RNextC`. -/
theorem rnextD_acc (h : Acc (fun S' S => RNextC T cl S S') S) :
    Acc (fun S' S => RNextD T cl dj S S') S :=
  Subrelation.accessible (fun h => h.2) h

theorem rd_decide (h : Acc (fun S' S => RNextD T cl dj S S') S) :
    RClosesD T cl dj S ∨ ∃ S', Relation.ReflTransGen (RNextD T cl dj) S S' ∧
      RComplete T cl S' ∧ ¬ S'.Clash T.rias ∧ ¬ S'.DClash T.rias dj := by
  induction h with
  | intro S _ ih =>
      by_cases hc : S.Clash T.rias
      · exact Or.inl (RClosesD.clash (Or.inl hc))
      by_cases hd : S.DClash T.rias dj
      · exact Or.inl (RClosesD.clash (Or.inr hd))
      by_cases hcomp : RComplete T cl S
      · exact Or.inr ⟨S, Relation.ReflTransGen.refl, hcomp, hc, hd⟩
      obtain ⟨Gs, hs⟩ := not_not.1 hcomp
      by_cases hall : ∀ S' ∈ Gs, RClosesD T cl dj S'
      · exact Or.inl (RClosesD.step hs hall)
      push Not at hall
      obtain ⟨S', hS', hno⟩ := hall
      rcases ih S' ⟨hd, hc, Gs, hs, hS'⟩ with h' | ⟨S'', hr, hcomp', hc', hd'⟩
      · exact absurd h' hno
      · exact Or.inr ⟨S'', Relation.ReflTransGen.head ⟨hd, hc, Gs, hs, hS'⟩ hr, hcomp', hc', hd'⟩

theorem rnextD_reach {S S' : NS} (h : Relation.ReflTransGen (RNextD T cl dj) S S') :
    Relation.ReflTransGen (RNextC T cl) S S' :=
  Relation.ReflTransGen.mono (fun _ _ h => h.2) h

/-! ## The model of a finished graph respects disjointness -/

section Model

variable {G : NGraph}

/-- The graph pair a model edge `p → q` stands for, seen from `tl p`. -/
def dkey (p q : NDom G) : QNode :=
  if (tl p.1).length = 1 ∧ 2 ≤ (tl q.1).length then tl q.1 else back p q

/-- Every model edge from `p` to `q`, for any role, is a graph neighbour
from `tl p` to the one node `dkey p q`. -/
theorem ne_dkey (hG : NFinal T G) {p q : NDom G} {r : Role} (h : NE T.rias G p r q) :
    G.NNbr T.rias (tl p.1) r (dkey p q) := by
  have hpsp := p.2.tl_spec hG
  have hqsp := q.2.tl_spec hG
  rcases ne_back hG h with ⟨⟨r', h3, h4⟩, h2⟩ | ⟨h1, -, hcase⟩
  · have hl := (hG.lat_node _ _ _ h3).2.2.2.2
    have hp1 : (tl p.1).length = 1 := by omega
    rw [dkey, if_pos ⟨hp1, h2⟩]
    exact Or.inr (Or.inl ⟨r', h3, h4⟩)
  · unfold dkey
    split_ifs with hc
    · obtain ⟨hp1, hq2⟩ := hc
      have hpe := p.2.nom_of_len hG hp1
      rcases hcase with ⟨he, -⟩ | ⟨-, ⟨k, hk, hb⟩ | ⟨-, -, hl1, -⟩ | ⟨hqp, -⟩⟩
      · exfalso
        rw [hpe] at he
        exact q.2.ne_nil (by simpa using he)
      · have hy : tl p.1 ++ [k] ∈ G.nodes := by
          have := hqsp.2.2.2.1; rw [hk] at this; simpa [tl'] using this
        have hnb : ¬ G.blk (tl p.1 ++ [k]) := fun hb' => by
          have := (hG.pairwise _ k hpsp.2.1 hy hb').2.2.2; omega
        have htq : tl q.1 = tl p.1 ++ [k] := by
          rw [hk]; simp only [tl, List.headD_cons]; exact hG.rep_self _ hnb
        rw [htq, ← hb]; exact h1
      · omega
      · subst hqp; omega
    · exact h1

theorem tc_simple {D : Type} {U : QTab T D} {p q : D} {r : Role} (hs : Simple T r)
    (h : U.TC p r q) : U.E p r q := by
  rcases h with h | ⟨R, hR, hsub, _⟩
  · exact h
  · exact absurd hsub (hs R hR)

/-- **The model of a finished graph satisfies the disjointness axioms**
when no node is an `R`- and `S`-neighbour of another and both roles are
simple. -/
theorem ntab_disj (hG : NFinal T G)
    (hsimp : ∀ p ∈ dj, Simple T p.1 ∧ Simple T p.2)
    (hgd : ∀ p ∈ dj, ∀ x ∈ G.nodes, ∀ y, ¬ (G.NNbr T.rias x p.1 y ∧ G.NNbr T.rias x p.2 y))
    (p₀ : NDom G) : ((ntab hG).interp p₀).modelsDisj dj := by
  rintro pr hpr x y ⟨h1, h2⟩
  rw [QTab.interp_rel] at h1 h2
  have e1 : NE T.rias G x pr.1 y := tc_simple (hsimp pr hpr).1 h1
  have e2 : NE T.rias G x pr.2 y := tc_simple (hsimp pr hpr).2 h2
  exact hgd pr hpr _ (x.2.tl_spec hG).1 _ ⟨ne_dkey hG e1, ne_dkey hG e2⟩

/-- **Model existence for SHOIQ + Self with an ABox and role
disjointness.** -/
theorem nmodel_of_final_disj {O : XTBox} {A : XABox} (hG : NFinal T G) (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (htypes : ∀ p ∈ A.types, (⟨p.2, false⟩ : XS) ∈ G.label (G.ind p.1))
    (hroles : ∀ p ∈ A.roles, p.1 ∈ G.lat (G.ind p.2.1) (G.ind p.2.2))
    (hdiff : ∀ p ∈ A.diff, G.ind p.1 ≠ G.ind p.2)
    (hsimp : ∀ p ∈ dj, Simple T p.1 ∧ Simple T p.2)
    (hgd : ∀ p ∈ dj, ∀ x ∈ G.nodes, ∀ y, ¬ (G.NNbr T.rias x p.1 y ∧ G.NNbr T.rias x p.2 y)) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ I.modelsDisj dj ∧
      ∀ x ∈ G.nodes, ¬ G.blk x → ∃ d : D, (∀ s ∈ G.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ G.label x := by
  have hi0 := (hG.ind_node 0).1
  obtain ⟨p₀, hp₀, -⟩ := exists_npath hG _ _ rfl hi0 (hG.nom_unb _ hi0 (hG.ind_node 0).2)
  obtain ⟨hI, hA, hsat⟩ := qtab_abox_model (ntab hG) hch hcomp (A := A)
    (fun p hp => by
      show (⟨p.2, false⟩ : XS) ∈ G.label (tl [(G.ind p.1, G.ind p.1)])
      exact htypes p hp)
    (fun p hp => Or.inr (Or.inr (Or.inl ⟨p.1, hroles p hp, .refl _⟩)))
    (fun p hp h => hdiff p hp (by
      have := congrArg (fun q : NDom G => tl q.1) h
      simpa [nomEl, tl] using this))
    ⟨p₀, hp₀⟩
  refine ⟨_, _, hI, hA, ntab_disj hG hsimp hgd _, fun x hx hb => ?_⟩
  obtain ⟨q, hq, htl, -⟩ := exists_npath hG _ x rfl hx hb
  refine ⟨⟨q, hq⟩, fun s hs => hsat _ s (by show s ∈ G.label (tl q); rw [htl]; exact hs), ?_⟩
  intro a
  show (⟨.atom a, false⟩ : XS) ∈ G.label (tl q) ↔ _
  rw [htl]

end Model

/-- **A complete clash-free state without disjointness clash has a model
of TBox, ABox and the disjointness axioms.** -/
theorem nmodel_of_complete_disj {O : XTBox} {inds : List Nat} {A : XABox}
    (hI : NInv cl inds A S) (hcomp : NComplete T cl S)
    (hnc : ¬ S.Clash T.rias) (hnd : ¬ S.DClash T.rias dj) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hnoW : ∀ s ∈ cl, s.NoW) (hselfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hnom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds) (hch : T.chains = [])
    (hpos : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hAt : ∀ p ∈ A.types, p.1 ∈ inds) (hAr : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hAd : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)
    (hsimp : ∀ p ∈ dj, Simple T p.1 ∧ Simple T p.2) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ I.modelsDisj dj ∧
      ∀ x ∈ S.alive, ¬ S.Blk x → ∃ d : D, (∀ s ∈ S.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ S.label x := by
  have hG := nfinal_of_complete hI hcomp hnc hi₀ hnoW hselfS hsimple hnom
  refine nmodel_of_final_disj hG hch hpos ?_ ?_ ?_ hsimp ?_
  · intro p hp
    rw [toNG_ind (hAt p hp)]; exact hI.types p hp (hAt p hp)
  · intro p hp
    rw [toNG_ind (hAr p hp).1, toNG_ind (hAr p hp).2]
    have h1 := hI.indA _ (hAr p hp).1
    have h2 := hI.indA _ (hAr p hp).2
    exact toNG_lat.2 ⟨⟨h1.1, h2.1, NS.not_blk_short (by omega), NS.not_blk_short (by omega)⟩,
      hI.roles p hp (hAr p hp).1 (hAr p hp).2⟩
  · intro p hp heq
    rw [toNG_ind (hAd p hp).1, toNG_ind (hAd p hp).2] at heq
    have h := hI.diff p hp (hAd p hp).1 (hAd p hp).2
    rw [heq] at h
    exact hnc ⟨_, (hI.indA _ (hAd p hp).2).1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  · rintro pr hpr x hx y ⟨h1, h2⟩
    exact hnd ⟨pr, hpr, x, y, toNG_nnbr hx h1, toNG_nnbr hx h2⟩

/-! ## Against OWL -/

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

variable (cn rn inm) in
/-- The OWL translation with `DisjointObjectProperties(R S)` for every pair. -/
def XTBox.toOWLRD (O : XTBox) (A : XABox) (dj : List (Role × Role)) : OWL.Ontology :=
  ⟨(O.toOWL cn rn inm A).axioms ++
    dj.map fun p => .disjointObjectProperties [p.1.toOWL rn, p.2.toOWL rn]⟩

theorem toOWLRD_inds {O : XTBox} {A : XABox} :
    (O.toOWLRD cn rn inm A dj).namedIndividuals = (O.toOWL cn rn inm A).namedIndividuals := by
  simp [XTBox.toOWLRD, OWL.Ontology.namedIndividuals, List.flatMap_append,
    OWL.Axiom.namedIndividuals]
  intro ax r s _ h
  subst h
  rfl

theorem toOWLRD_model {O : XTBox} {A : XABox} {Dm : OWL.DatatypeMap} {Domain : Type}
    (J : OWL.Interp Dm Domain) :
    OWL.Model (O.toOWLRD cn rn inm A dj) J ↔ OWL.Model (O.toOWL cn rn inm A) J ∧
      ∀ p ∈ dj, ∀ x y, ¬ (J.prop (p.1.toOWL rn) x y ∧ J.prop (p.2.toOWL rn) x y) := by
  unfold OWL.Model
  rw [toOWLRD_inds]
  simp only [XTBox.toOWLRD, List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun ax hax => h ax (Or.inl hax), fun p hp x y => ?_⟩
    have := h _ (Or.inr ⟨p, hp, rfl⟩)
    simp only [OWL.Interp.sat, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at this
    exact this x y
  · rintro ⟨h1, h2⟩ ax (hax | ⟨p, hp, rfl⟩)
    · exact h1 ax hax
    · simp only [OWL.Interp.sat, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact h2 p hp

theorem xofOWL_disj {O : XTBox} {A : XABox} {Dm : OWL.DatatypeMap} {Domain : Type}
    (J : OWL.Interp Dm Domain) (hJ : OWL.Model (O.toOWLRD cn rn inm A dj) J) :
    (xofOWL (cn := cn) (rn := rn) (inm := inm) J).modelsTBox O ∧
      (xofOWL (cn := cn) (rn := rn) (inm := inm) J).modelsABox A ∧
      (xofOWL (cn := cn) (rn := rn) (inm := inm) J).modelsDisj dj := by
  obtain ⟨h1, h2⟩ := (toOWLRD_model J).1 hJ
  obtain ⟨hO, hA⟩ := xofOWL_models J h1
  refine ⟨hO, hA, fun p hp x y ⟨hx, hy⟩ => h2 p hp x y ⟨?_, ?_⟩⟩
  · exact (xofOWL_rel J _ x y).1 hx
  · exact (xofOWL_rel J _ x y).1 hy

include hcn hrn hinm in
theorem xtoOWL_modelRD {O : XTBox} {A : XABox} {D : Type} (I : XInterp D) (x₀ : D)
    (hI : I.modelsTBox O) (hA : I.modelsABox A) (hdj : I.modelsDisj dj) :
    OWL.Model (O.toOWLRD cn rn inm A dj) (xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀) := by
  refine (toOWLRD_model _).2 ⟨xtoOWL_modelA hcn hrn hinm I x₀ hI hA, fun p hp x y ⟨hx, hy⟩ => ?_⟩
  have hJ := xtoOWLInterp_ofOWL hcn hrn hinm I x₀
  have hrel := fun r y z => xofOWL_rel (cn := cn) (rn := rn) (inm := inm)
    (xtoOWLInterp (cn := cn) (rn := rn) (inm := inm) I x₀) r y z
  rw [hJ] at hrel
  exact hdj p hp x y ⟨(hrel _ x y).2 hx, (hrel _ x y).2 hy⟩

/-- No model of TBox, ABox and disjointness iff the OWL translation is
inconsistent. -/
theorem rd_inconsistent_iff_owl (hcn' : Function.Injective cn) (hrn' : Function.Injective rn)
    (hinm' : Function.Injective inm) {O : XTBox} {A : XABox} :
    (¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ I.modelsDisj dj) ↔
      OWL.Inconsistent (O.toOWLRD cn rn inm A dj) := by
  constructor
  · intro h Dm Domain _ J hJ
    exact h ⟨Domain, _, xofOWL_disj J hJ⟩
  · rintro h ⟨D, I, hO, hA, hdj⟩
    by_cases hD : Nonempty D
    · obtain ⟨d⟩ := hD
      exact @h OWL.DatatypeMap.trivial D ⟨d⟩ _ (xtoOWL_modelRD hcn' hrn' hinm' I d hO hA hdj)
    · -- an XInterp needs elements for its individuals; `ind 0` is one
      exact hD ⟨I.ind 0⟩

/-- Subsumption with respect to TBox, ABox and disjointness iff OWL
subsumption. -/
theorem rd_sub_iff_owl (hcn' : Function.Injective cn) (hrn' : Function.Injective rn)
    (hinm' : Function.Injective inm) {O : XTBox} {A : XABox} {a b : Nat} :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A → I.modelsDisj dj →
        ∀ x, I.atom a x → I.atom b x) ↔
      OWL.EntailsSub (O.toOWLRD cn rn inm A dj) (cn a) (cn b) := by
  constructor
  · intro hX DM Domain _ J hJ x hxa
    obtain ⟨h1, h2, h3⟩ := xofOWL_disj J hJ
    have ha := (xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J (.atom a) x).2
      (by simpa [XC.toOWL, OWL.Interp.ext] using hxa)
    have hb := (xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J (.atom b) x).1
      (hX Domain _ h1 h2 h3 x ha)
    simpa [XC.toOWL, OWL.Interp.ext] using hb
  · intro hent D I hI hA hdj x hxa
    have hm := xtoOWL_modelRD hcn' hrn' hinm' I x hI hA hdj
    obtain ⟨b', hb', hdb⟩ := @hent OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hxa⟩
    rw [hcn' hb'] at hdb
    exact hdb

end ToOWL

/-! ## Exactness -/

section Exact

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

theorem rd_complete_model {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hsimp : ∀ p ∈ dj, Simple (xtop O) p.1 ∧ Simple (xtop O) p.2) {S : NS}
    (hr : Relation.ReflTransGen (RNextD (xtop O) (nclFrag O A inds E) dj) (NS.init A inds) S)
    (hc : RComplete (xtop O) (nclFrag O A inds E) S) (hnc : ¬ S.Clash (xtop O).rias)
    (hnd : ¬ S.DClash (xtop O).rias dj) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ I.modelsDisj dj ∧
      ∀ x ∈ S.alive, ¬ S.Blk x → ∃ d : D, (∀ s ∈ S.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ S.label x := by
  have hside := nside_frag hO hE htypes hroles hdiff
  have hI := RReach.ninv (inds := inds) (A := A) hside.closed (rnextD_reach hr)
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))
  exact nmodel_of_complete_disj hI (rcomplete_ncomplete hI hc) hnc hnd hi₀
    hside.noW hside.selfS hside.simple hside.nom hO.1 (xtop_complete O)
    (fun p hp => (hside.types p hp).1) (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩)
    hside.diff hsimp

include hcn hrn hinm in
/-- **Exact SHOIQ + Self consistency with role disjointness (and so
asymmetry), unconditionally.**  The search stopped at disjointness clashes
terminates, ends closed or in a complete state without either clash, and
closes exactly when the OWL translation with the
`DisjointObjectProperties` axioms is inconsistent. -/
theorem owl_rdisj_exact {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hsimp : ∀ p ∈ dj, Simple (xtop O) p.1 ∧ Simple (xtop O) p.2) :
    Acc (fun S' S => RNextD (xtop O) (nclFrag O A inds E) dj S S') (NS.init A inds) ∧
    (RClosesD (xtop O) (nclFrag O A inds E) dj (NS.init A inds) ∨
      ∃ S, Relation.ReflTransGen (RNextD (xtop O) (nclFrag O A inds E) dj) (NS.init A inds) S ∧
        RComplete (xtop O) (nclFrag O A inds E) S ∧ ¬ S.Clash (xtop O).rias ∧
        ¬ S.DClash (xtop O).rias dj) ∧
    (RClosesD (xtop O) (nclFrag O A inds E) dj (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWLRD cn rn inm A dj)) := by
  have hacc := rnextD_acc (dj := dj) (r_acc_side (nside_frag (E := E) hO hE htypes hroles hdiff))
  refine ⟨hacc, rd_decide hacc, ?_⟩
  rw [← rd_inconsistent_iff_owl hcn hrn hinm]
  constructor
  · exact rd_inconsistent_of_closes (xtop_sound O)
  · intro hno
    rcases rd_decide hacc with h | ⟨S, hr, hc, hnc, hnd⟩
    · exact h
    · obtain ⟨D, I, h1, h2, h3, -⟩ :=
        rd_complete_model hO hE htypes hroles hdiff hi₀ hsimp hr hc hnc hnd
      exact absurd ⟨D, I, h1, h2, h3⟩ hno

include hcn hrn hinm in
/-- **Exact OWL subsumption with respect to TBox, ABox and role
disjointness, unconditionally**, through a fresh individual `j`; with the
dichotomy, this is classification (one search per pair of names). -/
theorem owl_rdisj_subsumption {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)
    (hsimp : ∀ p ∈ dj, Simple (xtop O) p.1 ∧ Simple (xtop O) p.2) :
    Acc (fun S' S => RNextD (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) dj S S')
      (NS.init (aAdd A j (subT a b)) inds) ∧
    (RClosesD (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) dj
        (NS.init (aAdd A j (subT a b)) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextD (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) dj)
          (NS.init (aAdd A j (subT a b)) inds) S ∧
        RComplete (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S ∧
        ¬ S.Clash (xtop O).rias ∧ ¬ S.DClash (xtop O).rias dj) ∧
    (RClosesD (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) dj
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWLRD cn rn inm A dj) (cn a) (cn b)) := by
  have hE' : ∀ e ∈ (aAdd A j (subT a b)).types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans,
      d.ShoiqOK (xtop O) inds := by
    intro e he d hd
    simp only [aAdd, List.map_cons, List.cons_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact (subT_ok _ _ _ a b d hd).1
    · exact hE e he d hd
  have htypes' : ∀ p ∈ (aAdd A j (subT a b)).types, p.1 ∈ inds := by
    intro p hp; simp only [aAdd, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hjn
    · exact htypes p hp
  have hacc := rnextD_acc (dj := dj)
    (r_acc_side (nside_frag (E := E) hO hE' htypes' hroles hdiff))
  refine ⟨hacc, rd_decide hacc, ?_⟩
  rw [← rd_sub_iff_owl hcn hrn hinm]
  constructor
  · intro hcl D I hI hA hdj x hxa
    by_contra hxb
    apply rd_inconsistent_of_closes (xtop_sound O) hcl
    refine ⟨D, I.setInd j x, setInd_models I x hfresh hI, ?_, hdj⟩
    have hA' := setInd_modelsA I x hAj hA
    refine ⟨fun p hp => ?_, hA'.2.1, hA'.2.2⟩
    simp only [aAdd, List.mem_cons] at hp
    rcases hp with rfl | hp
    · show (I.setInd j x).sat (subT a b) ((I.setInd j x).ind j)
      rw [setInd_sat I j x _ (by simp [XC.NoNom])]
      simp only [XInterp.setInd, Function.update_self]
      exact ⟨hxa, hxb⟩
    · exact hA'.1 p hp
  · intro hall
    rcases rd_decide hacc with h | ⟨S, hr, hc, hnc, hnd⟩
    · exact h
    · exfalso
      obtain ⟨D, I, hOI, hA, hdj, -⟩ :=
        rd_complete_model hO hE' htypes' hroles hdiff hjn hsimp hr hc hnc hnd
      have hsub : I.modelsABox A :=
        ⟨fun p hp => hA.1 p (List.mem_cons_of_mem _ hp), hA.2.1, hA.2.2⟩
      have ht := hA.1 (j, subT a b) List.mem_cons_self
      exact ht.2 (hall D I hOI hsub hdj _ ht.1)

end Exact

/-! ## Asymmetry and irreflexivity in OWL -/

section Readings

variable {rn : Nat → OWL.IRI} {Dm : OWL.DatatypeMap} {Domain : Type}

theorem prop_inverse (J : OWL.Interp Dm Domain) (r : Role) (x y : Domain) :
    J.prop (r.inverse.toOWL rn) x y ↔ J.prop (r.toOWL rn) y x := by
  rcases r with ⟨n, b⟩
  cases b <;> simp [Role.inverse, Role.toOWL, OWL.Interp.prop]

/-- `AsymmetricObjectProperty(R)` is `DisjointObjectProperties(R R⁻)`. -/
theorem owl_asym_iff (J : OWL.Interp Dm Domain) (N : List OWL.IRI) (r : Role) :
    J.sat N (.asymmetric (r.toOWL rn)) ↔
      J.sat N (.disjointObjectProperties [r.toOWL rn, r.inverse.toOWL rn]) := by
  simp only [OWL.Interp.sat, List.pairwise_cons, List.mem_singleton, forall_eq,
    List.not_mem_nil, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, prop_inverse]
  constructor
  · intro h x y ⟨h1, h2⟩; exact h x y h1 h2
  · intro h x y h1 h2; exact h x y ⟨h1, h2⟩

/-- `IrreflexiveObjectProperty(R)` is the GCI `⊤ ⊑ ¬∃R.Self` of the
object language. -/
theorem owl_irr_iff {cn inm : Nat → OWL.IRI} (J : OWL.Interp Dm Domain) (N : List OWL.IRI)
    (r : Role) :
    J.sat N (.irreflexive (r.toOWL rn)) ↔
      J.sat N (.subClassOf (XC.top.toOWL cn rn inm) ((XC.not (.self r)).toOWL cn rn inm)) := by
  simp [OWL.Interp.sat, XC.toOWL, OWL.Interp.ext]

end Readings

end

end ContextCalculus.KoncludeHT
