import ContextCalculus.ELFrontCheckDefs
import ContextCalculus.ELKMClausify
import ContextCalculus.ELCommonSourceRecognizerCopy

/-!
# Per-run frontend check for KM's EL route: the proofs

`check d = true` (`ELFrontCheckDefs.lean`) gives, for the worker clause set
`Γ d = srcOf d.atoms d.cls` (the rows `nf_all` reads; the same `srcOf` as
`lean-aeneas/NfCore/All.lean`) and the OWL ontology `onto d` decoded from the
source part of the dump:

* `front_exact`: for named classes `k1`, `k2`, the clauses entail `k1 ⊑ k2`
  (`ELCommonSourceRecognizerCopy.Source.Entails`, the notion of
  `Join.route_setup_exact`) iff `onto d` entails `SubClassOf(k1 k2)` under the
  OWL 2 direct semantics (`OWL.EntailsSub`);
* `front_incons`: the clauses have no model iff `onto d` has none;
* `front_covers`: every concept of a clause is a named class or one of KM's
  own names (`isInternal`), so every row the route publishes is covered.

Method: soundness reads every model `I` of the source as a model `MI` of the
clauses (a concept is the union of its readings, a Skolem function picks
witnesses); completeness reads every model `M` of the clauses as an OWL
interpretation `J` (a class is its concept, a role is the closure `Cl` of its
relation under the source role axioms) and shows that `J` satisfies every
source axiom, by induction on `Cl` with the propagation table.
-/

namespace ContextCalculus.ELFrontCheck

open ContextCalculus ContextCalculus.OWL ContextCalculus.CheckerTerm
open ContextCalculus.ELKMClausify (ELExpr toCE ext_toCE_and ext_toCE_some)
open ContextCalculus.ELFlatDirect (ext_cls' ext_thing' ext_nothing' ext_and' ext_some')

/-! ## The source ontology of a dump -/

namespace Dump

variable (d : Dump)

def nm (i : Nat) : IRI := d.names.getD i ""
def nd (n : Nat) : Node := d.nodes.getD n .top

/-- The class expression of node `n` (children are earlier nodes). -/
def dec (n : Nat) : ELExpr :=
  match d.nd n with
  | .cls i => .cls (d.nm i)
  | .top => .thing
  | .bot => .nothing
  | .and cs => .and (cs.attach.map fun c => if _h : c.1 < n then dec c.1 else .thing)
  | .ex r c => .some (d.nm r) (if _h : c < n then dec c else .thing)
termination_by n

def ce (n : Nat) : ClassExpr := toCE (d.dec n)

def toAx : SAx → Axiom
  | .sub c e => .subClassOf (d.ce c) (d.ce e)
  | .equiv c e => .equivalentClasses [d.ce c, d.ce e]
  | .disj c e => .disjointClasses [d.ce c, d.ce e]
  | .dom r c => .domain (.named (d.nm r)) (d.ce c)
  | .rsub r s => .subObjectPropertyOf [.named (d.nm r)] (.named (d.nm s))
  | .chain r1 r2 s => .subObjectPropertyOf [.named (d.nm r1), .named (d.nm r2)] (.named (d.nm s))
  | .trans r => .transitive (.named (d.nm r))
  | .refl r => .reflexive (.named (d.nm r))
  | .sym r => .symmetric (.named (d.nm r))

/-- **The source**: the OWL ontology of the dump. -/
def onto : Ontology := ⟨d.axs.toList.map d.toAx⟩

/-- **The worker clauses** of the dump. -/
def Γ : List FCL := srcOf d.atoms.toList d.cls.toList

/-- Node `n` is well formed: its children come before it. -/
def WF : Prop := ∀ n < d.nodes.size, nodeWF d.names.size n (d.nd n) = true

end Dump

section Ext

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (d : Dump)

theorem nd_lt {n : Nat} (h : ¬ n < d.nodes.size) : d.nd n = .top := by
  simp [Dump.nd, Array.getD, h]

theorem wf_of {n : Nat} (hw : d.WF) : nodeWF d.names.size n (d.nd n) = true := by
  by_cases h : n < d.nodes.size
  · exact hw n h
  · rw [nd_lt d h]; rfl

theorem ext_cls {n i : Nat} (h : d.nd n = .cls i) (x : Dom) :
    I.ext (d.ce n) x ↔ I.cls (d.nm i) x := by
  unfold Dump.ce; rw [Dump.dec, h]; exact ext_cls' I _ x

theorem ext_top {n : Nat} (h : d.nd n = .top) (x : Dom) : I.ext (d.ce n) x := by
  unfold Dump.ce; rw [Dump.dec, h]; exact (ext_thing' I x).mpr trivial

theorem ext_bot {n : Nat} (h : d.nd n = .bot) (x : Dom) : ¬ I.ext (d.ce n) x := by
  unfold Dump.ce; rw [Dump.dec, h]; exact (ext_nothing' I x).mp

theorem ext_and {n : Nat} {cs : List Nat} (h : d.nd n = .and cs) (hc : ∀ c ∈ cs, c < n)
    (x : Dom) : I.ext (d.ce n) x ↔ ∀ c ∈ cs, I.ext (d.ce c) x := by
  unfold Dump.ce; rw [Dump.dec, h, ext_toCE_and]
  constructor
  · intro H c hcs
    have := H _ (List.mem_map.mpr ⟨⟨c, hcs⟩, List.mem_attach _ _, rfl⟩)
    simpa [hc c hcs] using this
  · intro H e he
    obtain ⟨⟨c, hcs⟩, _, rfl⟩ := List.mem_map.mp he
    simpa [hc c hcs] using H c hcs

theorem ext_ex {n r c : Nat} (h : d.nd n = .ex r c) (hc : c < n) (x : Dom) :
    I.ext (d.ce n) x ↔ ∃ y, I.role (d.nm r) x y ∧ I.ext (d.ce c) y := by
  unfold Dump.ce; rw [Dump.dec, h, ext_toCE_some]
  simp [hc]

end Ext

/-! ## The clause array of the context is the clause set -/

theorem readKA_eq (atoms cls : Array (List Nat)) (k : Nat) :
    readKA atoms cls k = readK atoms.toList cls.toList k := by
  simp [readKA, readK, readC, seg, Array.toList_extract, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD]

theorem mkCtx_cl (d : Dump) : (mkCtx d).cl.toList = d.Γ := by
  simp [mkCtx, Dump.Γ, srcOf, readKA_eq, List.map_toArray]


/-! ## Soundness: a model of the source is a model of the clauses -/

section Facts

variable (C : Ctx)

theorem nd_eq (n : Nat) : C.nd n = C.d.nd n := rfl

theorem hasAx_mem {a : SAx} (h : C.hasAx a = true) : a ∈ C.d.axs.toList := by
  unfold Ctx.hasAx at h
  split at h
  · rename_i i _
    have h' : C.d.axs[i]? = some a := by simpa using h
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h')
  · cases h

theorem findCl_mem {c : FCL} (h : C.findCl c = true) : c ∈ C.cl.toList := by
  unfold Ctx.findCl at h
  split at h
  · rename_i i _
    have h' : C.cl[i]? = some c := by simpa using h
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h')
  · cases h

theorem getCl_mem {i : Nat} {c : FCL} (h : C.cl[i]? = some c) : c ∈ C.cl.toList :=
  Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)

end Facts

section SatAx

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (d : Dump) (N : List IRI)

theorem prop_named (r : IRI) : I.prop (.named r) = I.role r := rfl

theorem sat_sub {c e : Nat} (h : I.sat N (d.toAx (.sub c e))) :
    ∀ x, I.ext (d.ce c) x → I.ext (d.ce e) x := by
  simpa [Dump.toAx, Interp.sat] using h

theorem sat_equiv {c e : Nat} (h : I.sat N (d.toAx (.equiv c e))) :
    (∀ x, I.ext (d.ce c) x → I.ext (d.ce e) x) ∧ (∀ x, I.ext (d.ce e) x → I.ext (d.ce c) x) := by
  simp only [Dump.toAx, Interp.sat] at h
  exact ⟨h _ (by simp) _ (by simp), h _ (by simp) _ (by simp)⟩

theorem sat_disj {c e : Nat} (h : I.sat N (d.toAx (.disj c e))) :
    ∀ x, ¬ (I.ext (d.ce c) x ∧ I.ext (d.ce e) x) := by
  simpa [Dump.toAx, Interp.sat] using h

theorem sat_dom {r c : Nat} (h : I.sat N (d.toAx (.dom r c))) :
    ∀ x y, I.role (d.nm r) x y → I.ext (d.ce c) x := by
  simpa [Dump.toAx, Interp.sat, prop_named] using h

theorem sat_rsub {r s : Nat} (h : I.sat N (d.toAx (.rsub r s))) :
    ∀ x y, I.role (d.nm r) x y → I.role (d.nm s) x y := by
  simpa [Dump.toAx, Interp.sat, Interp.chain, prop_named] using h

theorem sat_chain {r1 r2 s : Nat} (h : I.sat N (d.toAx (.chain r1 r2 s))) :
    ∀ x y z, I.role (d.nm r1) x y → I.role (d.nm r2) y z → I.role (d.nm s) x z := by
  simp only [Dump.toAx, Interp.sat, Interp.chain, prop_named] at h
  intro x y z h1 h2
  exact h x z ⟨y, h1, z, h2, rfl⟩

theorem sat_trans {r : Nat} (h : I.sat N (d.toAx (.trans r))) :
    ∀ x y z, I.role (d.nm r) x y → I.role (d.nm r) y z → I.role (d.nm r) x z := by
  simpa [Dump.toAx, Interp.sat, prop_named] using h

theorem sat_refl {r : Nat} (h : I.sat N (d.toAx (.refl r))) : ∀ x, I.role (d.nm r) x x := by
  simpa [Dump.toAx, Interp.sat, prop_named] using h

end SatAx

section Sound

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (C : Ctx) (N : List IRI)
  (hI : ∀ a ∈ C.d.axs.toList, I.sat N (C.d.toAx a)) (hw : C.d.WF)

include hI in
theorem rsF_sem : ∀ (fuel u t : Nat), C.rsF fuel u t = true → ∀ (x y : Dom),
    I.role (C.d.nm u) x y → I.role (C.d.nm t) x y
  | 0, u, t, h, x, y => by
      simp only [Ctx.rsF, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact id
      · exact sat_rsub I C.d N (hI _ (hasAx_mem C h)) x y
  | fuel + 1, u, t, h, x, y => by
      simp only [Ctx.rsF, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with (rfl | h) | ⟨v, -, hv, h⟩
      · exact id
      · exact sat_rsub I C.d N (hI _ (hasAx_mem C h)) x y
      · exact fun hr => rsF_sem fuel v t h x y (sat_rsub I C.d N (hI _ (hasAx_mem C hv)) x y hr)

include hI in
theorem rs_sem {u t : Nat} (h : C.rs u t = true) (x y : Dom) :
    I.role (C.d.nm u) x y → I.role (C.d.nm t) x y := by
  simp only [Ctx.rs, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (rfl | h) | ⟨-, h⟩
  · exact id
  · exact sat_rsub I C.d N (hI _ (hasAx_mem C h)) x y
  · exact rsF_sem I C N hI 6 u t h x y

include hI in
theorem chainF_sem {r1 r2 t : Nat} (h : C.chainF r1 r2 t = true) (x y z : Dom) :
    I.role (C.d.nm r1) x y → I.role (C.d.nm r2) y z → I.role (C.d.nm t) x z := by
  simp only [Ctx.chainF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨⟨rfl, rfl⟩, h⟩
  · exact sat_chain I C.d N (hI _ (hasAx_mem C h)) x y z
  · exact sat_trans I C.d N (hI _ (hasAx_mem C h)) x y z

include hI in
theorem disjF_sem {a b : Nat} (h : C.disjF a b = true) (x : Dom) :
    ¬ (I.ext (C.d.ce a) x ∧ I.ext (C.d.ce b) x) := by
  simp only [Ctx.disjF, Bool.or_eq_true] at h
  rcases h with h | h
  · exact sat_disj I C.d N (hI _ (hasAx_mem C h)) x
  · exact fun ⟨h1, h2⟩ => sat_disj I C.d N (hI _ (hasAx_mem C h)) x ⟨h2, h1⟩

variable (hrax : C.rax = C.d.axs.toList.filter isRoleAx)

include hI hrax in
theorem chainS_sem {s u t : Nat} (h : C.chainS s u t = true) (x y z : Dom) :
    I.role (C.d.nm s) x y → I.role (C.d.nm u) y z → I.role (C.d.nm t) x z := by
  intro h1 h2
  simp only [Ctx.chainS, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨ax, hax, h⟩
  · exact chainF_sem I C N hI h x y z h1 h2
  · have hmem : ax ∈ C.d.axs.toList := by
      rw [hrax] at hax; exact (List.mem_filter.mp hax).1
    split at h
    · rename_i a b c
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, hc⟩ := h
      exact rs_sem I C N hI hc x z (sat_chain I C.d N (hI _ hmem) x y z
        (rs_sem I C N hI ha x y h1) (rs_sem I C N hI hb y z h2))
    · rename_i a
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, hc⟩ := h
      exact rs_sem I C N hI hc x z (sat_trans I C.d N (hI _ hmem) x y z
        (rs_sem I C N hI ha x y h1) (rs_sem I C N hI hb y z h2))
    · cases h

include hI hw in
theorem botOK_sem {n : Nat} (h : C.botOK n = true) (x : Dom) : ¬ I.ext (C.d.ce n) x := by
  intro hx
  simp only [Ctx.botOK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hb | h
  · exact ext_bot I C.d hb x hx
  · rw [nd_eq] at h
    split at h
    · rename_i cs hcs
      have hwn := wf_of C.d (n := n) hw
      rw [hcs] at hwn
      have hlt : ∀ c ∈ cs, c < n := by simpa [nodeWF] using hwn
      have hall := (ext_and I C.d hcs hlt x).mp hx
      simp only [List.any_eq_true] at h
      obtain ⟨a, ha, b, hb, hab⟩ := h
      exact disjF_sem I C N hI hab x ⟨hall a ha, hall b hb⟩
    · cases h

include hI hw in
theorem impl1_sem {n m : Nat} (h : C.impl1 n m = true) (x : Dom) :
    I.ext (C.d.ce n) x → I.ext (C.d.ce m) x := by
  intro hx
  simp only [Ctx.impl1, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((rfl | hm) | hn) | hand) | hs) | he) | he') | hex) | hdom)
  · exact hx
  · exact ext_top I C.d hm x
  · exact absurd hx (botOK_sem I C N hI hw hn x)
  · rw [nd_eq] at hand
    split at hand
    · rename_i cs hcs
      have hwn := wf_of C.d (n := n) hw
      rw [hcs] at hwn
      have hlt : ∀ c ∈ cs, c < n := by simpa [nodeWF] using hwn
      exact (ext_and I C.d hcs hlt x).mp hx m (by simpa using hand)
    · cases hand
  · exact sat_sub I C.d N (hI _ (hasAx_mem C hs)) x hx
  · exact (sat_equiv I C.d N (hI _ (hasAx_mem C he))).1 x hx
  · exact (sat_equiv I C.d N (hI _ (hasAx_mem C he'))).2 x hx
  · rw [nd_eq, nd_eq] at hex
    split at hex
    · rename_i u c t c' hn hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hex
      obtain ⟨rfl, hr⟩ := hex
      have hwn := wf_of C.d (n := n) hw
      have hwm := wf_of C.d (n := m) hw
      rw [hn] at hwn; rw [hm] at hwm
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwn hwm
      obtain ⟨y, hy, hc⟩ := (ext_ex I C.d hn hwn.2 x).mp hx
      exact (ext_ex I C.d hm hwm.2 x).mpr ⟨y, rs_sem I C N hI hr x y hy, hc⟩
    · cases hex
  · rw [nd_eq] at hdom
    split at hdom
    · rename_i u c hn
      have hwn := wf_of C.d (n := n) hw
      rw [hn] at hwn
      simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwn
      obtain ⟨y, hy, _⟩ := (ext_ex I C.d hn hwn.2 x).mp hx
      exact sat_dom I C.d N (hI _ (hasAx_mem C hdom)) x y hy
    · cases hdom

theorem wf_ex {n r c : Nat} (hw : C.d.WF) (h : C.d.nd n = .ex r c) : c < n := by
  have hwn := wf_of C.d (n := n) hw
  rw [h] at hwn
  simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwn
  exact hwn.2

theorem wf_and {n : Nat} {cs : List Nat} (hw : C.d.WF) (h : C.d.nd n = .and cs) :
    ∀ c ∈ cs, c < n := by
  have hwn := wf_of C.d (n := n) hw
  rw [h] at hwn
  simpa [nodeWF] using hwn

include hI hw hrax in
theorem backOK_sem {s n m : Nat} (h : C.backOK s n m = true) (x y : Dom)
    (hr : I.role (C.d.nm s) x y) (hy : I.ext (C.d.ce n) y) : I.ext (C.d.ce m) x := by
  simp only [Ctx.backOK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | hd) | ht
  · rw [nd_eq] at h
    split at h
    · rename_i t c hm
      have hc := wf_ex C hw hm
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hst, htop | himp⟩ | h
      · exact (ext_ex I C.d hm hc x).mpr ⟨y, rs_sem I C N hI hst x y hr, ext_top I C.d htop y⟩
      · exact (ext_ex I C.d hm hc x).mpr
          ⟨y, rs_sem I C N hI hst x y hr, impl1_sem I C N hI hw himp y hy⟩
      · rw [nd_eq] at h
        split at h
        · rename_i u c' hn
          simp only [Bool.and_eq_true] at h
          obtain ⟨hch, himp⟩ := h
          obtain ⟨z, hz, hc'⟩ := (ext_ex I C.d hn (wf_ex C hw hn) y).mp hy
          exact (ext_ex I C.d hm hc x).mpr
            ⟨z, chainS_sem I C N hI hrax hch x y z hr hz, impl1_sem I C N hI hw himp z hc'⟩
        · cases h
    · cases h
  · exact sat_dom I C.d N (hI _ (hasAx_mem C hd)) x y hr
  · exact ext_top I C.d ht x

include hI hw in
theorem roleOnly_sem {s m : Nat} (h : C.roleOnly s m = true) (x y : Dom)
    (hr : I.role (C.d.nm s) x y) : I.ext (C.d.ce m) x := by
  simp only [Ctx.roleOnly, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | hd) | ht
  · rw [nd_eq] at h
    split at h
    · rename_i t c hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact (ext_ex I C.d hm (wf_ex C hw hm) x).mpr
        ⟨y, rs_sem I C N hI h.2 x y hr, ext_top I C.d h.1 y⟩
    · cases h
  · exact sat_dom I C.d N (hI _ (hasAx_mem C hd)) x y hr
  · exact ext_top I C.d ht x

end Sound

section Model

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (C : Ctx) (x0 : Dom)

open Classical in
/-- The Skolem witness of the existential node `w` at `v`. -/
noncomputable def sk (w : Nat) (v : Dom) : Dom :=
  match C.d.nd w with
  | .ex r c => if h : ∃ y, I.role (C.d.nm r) v y ∧ I.ext (C.d.ce c) y then h.choose else v
  | _ => v

theorem sk_spec {w r c : Nat} (hw : C.d.WF) (h : C.d.nd w = .ex r c) {v : Dom}
    (hv : I.ext (C.d.ce w) v) :
    I.role (C.d.nm r) v (sk I C w v) ∧ I.ext (C.d.ce c) (sk I C w v) := by
  have he := (ext_ex I C.d h (wf_ex C hw h) v).mp hv
  unfold sk; rw [h]; simp only [dif_pos he]
  exact he.choose_spec

/-- **The clause model of a source model**: a concept is the union of its
readings, a role is its name, a Skolem function picks witnesses. -/
noncomputable def MI : TModel Dom where
  conc k v := ∃ n ∈ C.crd k, I.ext (C.d.ce n) v
  rol k u v := I.role (C.d.nm k) u v
  const _ := x0
  fn f v := sk I C (C.frd f) v

end Model

section SoundClause

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (C : Ctx) (N : List IRI)
  (hI : ∀ a ∈ C.d.axs.toList, I.sat N (C.d.toAx a)) (hw : C.d.WF) (x0 : Dom)
  (hrax : C.rax = C.d.axs.toList.filter isRoleAx)

theorem evalC (ρ : Int → Dom) (k : Nat) (t : FTerm) :
    (MI I C x0).evalL ρ (.P (.concept k t)) ↔
      ∃ n ∈ C.crd k, I.ext (C.d.ce n) ((MI I C x0).evalT ρ t) := Iff.rfl

theorem evalR (ρ : Int → Dom) (k : Nat) (s t : FTerm) :
    (MI I C x0).evalL ρ (.P (.role k s t)) ↔
      I.role (C.d.nm k) ((MI I C x0).evalT ρ s) ((MI I C x0).evalT ρ t) := Iff.rfl

theorem evalApp (ρ : Int → Dom) (f : Nat) :
    (MI I C x0).evalT ρ (.app f (.var 0)) = sk I C (C.frd f) (ρ 0) := rfl

include hI hw hrax in
theorem headC_sem {B : List FLit} {a : Nat} {t : FTerm} (h : C.headC B a t = true)
    (ρ : Int → Dom) (hB : ∀ l ∈ B, (MI I C x0).evalL ρ l) :
    (MI I C x0).evalL ρ (.P (.concept a t)) := by
  rw [evalC]
  simp only [Ctx.headC, Bool.or_eq_true] at h
  rcases h with (((htop | hsub) | hand) | hback) | hsk
  · simp only [List.any_eq_true, beq_iff_eq] at htop
    obtain ⟨m, hm, ht⟩ := htop
    exact ⟨m, hm, ext_top I C.d ht _⟩
  · simp only [List.any_eq_true] at hsub
    obtain ⟨l, hl, hl'⟩ := hsub
    split at hl'
    · rename_i b t'
      simp only [Bool.and_eq_true, beq_iff_eq, Ctx.readImpl, List.all_eq_true,
        List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hl'
      obtain ⟨rfl, himp⟩ := hl'
      obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b t').mp (hB _ hl)
      rcases himp n hn with hmem | ⟨m, hm, hnm⟩
      · exact ⟨n, hmem, hx⟩
      · exact ⟨m, hm, impl1_sem I C N hI hw hnm _ hx⟩
    · cases hl'
  · split at hand
    · rename_i m hcr
      split at hand
      · rename_i cs hcs
        refine ⟨m, by simp [hcr], ?_⟩
        refine (ext_and I C.d hcs (wf_and C hw hcs) _).mpr fun c hc => ?_
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hand
        rcases hand c hc with ht | hbody
        · exact ext_top I C.d ht _
        · simp only [Ctx.bodyHas, List.any_eq_true] at hbody
          obtain ⟨l, hl, hl'⟩ := hbody
          split at hl'
          · rename_i b t'
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl'
            obtain ⟨rfl, himp⟩ := hl'
            obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b t').mp (hB _ hl)
            exact impl1_sem I C N hI hw (himp n hn) _ hx
          · cases hl'
      · cases hand
    · cases hand
  · simp only [List.any_eq_true] at hback
    obtain ⟨l, hl, hl'⟩ := hback
    split at hl'
    · rename_i s t1 t2
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        List.any_eq_true] at hl'
      obtain ⟨⟨rfl, -⟩, hro | ⟨l2, hl2, hl3⟩⟩ := hl'
      · obtain ⟨m, hm, hro⟩ := hro
        exact ⟨m, hm, roleOnly_sem I C N hI hw hro _ _ ((evalR I C x0 ρ s t1 t2).mp (hB _ hl))⟩
      · split at hl3
        · rename_i b t'
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at hl3
          obtain ⟨rfl, hall⟩ := hl3
          obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b t').mp (hB _ hl2)
          obtain ⟨m, hm, hbk⟩ := hall n hn
          exact ⟨m, hm, backOK_sem I C N hI hw hrax hbk _ _
            ((evalR I C x0 ρ s t1 t').mp (hB _ hl)) hx⟩
        · cases hl3
    · cases hl'
  · split at hsk
    · rename_i f
      split at hsk
      · rename_i r c hw'
        simp only [Bool.and_eq_true, List.any_eq_true] at hsk
        obtain ⟨⟨m, hm, himp⟩, l, hl, hl'⟩ := hsk
        split at hl'
        · rename_i b
          have hcrb : C.crd b = [C.frd f] := by simpa using hl'
          obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b (.var 0)).mp (hB _ hl)
          rw [hcrb, List.mem_singleton] at hn
          subst hn
          have := sk_spec I C hw hw' hx
          refine ⟨m, hm, ?_⟩
          rw [evalApp]
          exact impl1_sem I C N hI hw himp _ this.2
        · cases hl'
      · cases hsk
    · cases hsk

end SoundClause

section SoundClause2

variable {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (C : Ctx) (N : List IRI)
  (hI : ∀ a ∈ C.d.axs.toList, I.sat N (C.d.toAx a)) (hw : C.d.WF) (x0 : Dom)
  (hrax : C.rax = C.d.axs.toList.filter isRoleAx)

include hI hw in
theorem headR_sem {B : List FLit} {s : Nat} {t1 t2 : FTerm} (h : C.headR B s t1 t2 = true)
    (ρ : Int → Dom) (hB : ∀ l ∈ B, (MI I C x0).evalL ρ l) :
    (MI I C x0).evalL ρ (.P (.role s t1 t2)) := by
  rw [evalR]
  simp only [Ctx.headR, Bool.or_eq_true] at h
  rcases h with (hsub | hsk) | hrefl
  · simp only [List.any_eq_true] at hsub
    obtain ⟨l, hl, hl'⟩ := hsub
    split at hl'
    · rename_i r u1 u2
      simp only [Bool.and_eq_true, beq_iff_eq] at hl'
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := hl'
      exact rs_sem I C N hI hr _ _ ((evalR I C x0 ρ r u1 u2).mp (hB _ hl))
    · cases hl'
  · split at hsk
    · rename_i f
      split at hsk
      · rename_i r c hw'
        simp only [Bool.and_eq_true, List.any_eq_true] at hsk
        obtain ⟨hr, l, hl, hl'⟩ := hsk
        split at hl'
        · rename_i b
          have hcrb : C.crd b = [C.frd f] := by simpa using hl'
          obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b (.var 0)).mp (hB _ hl)
          rw [hcrb, List.mem_singleton] at hn
          subst hn
          have := sk_spec I C hw hw' hx
          rw [evalApp]
          exact rs_sem I C N hI hr _ _ this.1
        · cases hl'
      · cases hsk
    · cases hsk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hrefl
    obtain ⟨⟨⟨-, rfl⟩, rfl⟩, hr⟩ := hrefl
    exact sat_refl I C.d N (hI _ (hasAx_mem C hr)) _

include hI hw in
theorem headBot_sem {B : List FLit} (h : C.headBot B = true)
    (ρ : Int → Dom) (hB : ∀ l ∈ B, (MI I C x0).evalL ρ l) : False := by
  simp only [Ctx.headBot, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨l, hl, hl'⟩ | ⟨l, hl, hl'⟩
  · split at hl'
    · rename_i b t
      simp only [List.all_eq_true] at hl'
      obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b t).mp (hB _ hl)
      exact botOK_sem I C N hI hw (hl' n hn) _ hx
    · cases hl'
  · split at hl'
    · rename_i b t
      simp only [List.any_eq_true] at hl'
      obtain ⟨l2, hl2, hl3⟩ := hl'
      split at hl3
      · rename_i b' t'
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl3
        obtain ⟨rfl, hall⟩ := hl3
        obtain ⟨n, hn, hx⟩ := (evalC I C x0 ρ b t').mp (hB _ hl)
        obtain ⟨n', hn', hx'⟩ := (evalC I C x0 ρ b' t').mp (hB _ hl2)
        exact disjF_sem I C N hI (hall n hn n' hn') _ ⟨hx, hx'⟩
      · cases hl3
    · cases hl'

include hI hw hrax in
/-- **Every checked clause holds in the clause model of a source model.** -/
theorem sndOK_sem {c : FCL} (h : C.sndOK c = true) : valid (MI I C x0) c := by
  intro ρ hB
  simp only [Ctx.sndOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, hh⟩ | hch
  · split at hh
    · exact (headBot_sem I C N hI hw x0 hh ρ hB).elim
    · rename_i a t hhd
      exact ⟨_, by simp [hhd], headC_sem I C N hI hw x0 hrax hh ρ hB⟩
    · rename_i s t1 t2 hhd
      exact ⟨_, by simp [hhd], headR_sem I C N hI hw x0 hh ρ hB⟩
    · cases hh
  · split at hch
    · rename_i r t s
      have h1 := hB (.P (.role r (.var 0) (.var 1))) (by simp)
      have h2 := hB (.P (.role t (.var 1) (.var 2))) (by simp)
      exact ⟨.P (.role s (.var 0) (.var 2)), by simp, chainF_sem I C N hI hch _ _ _ h1 h2⟩
    · cases hch

end SoundClause2

/-! ## Completeness: a model of the clauses gives a model of the source -/

theorem dite_true {p : Prop} [Decidable p] {a : p → Bool}
    (h : (if hp : p then a hp else false) = true) : ∃ hp : p, a hp = true := by
  split at h
  · exact ⟨_, h⟩
  · cases h

/-- The closure of the clause model's roles under the source role axioms. -/
inductive Cl {D : Type} (d : Dump) (M : TModel D) : Nat → D → D → Prop
  | base {r x y} : M.rol r x y → Cl d M r x y
  | sub {r s x y} : SAx.rsub r s ∈ d.axs.toList → Cl d M r x y → Cl d M s x y
  | chain {r1 r2 s x y z} : SAx.chain r1 r2 s ∈ d.axs.toList → Cl d M r1 x y →
      Cl d M r2 y z → Cl d M s x z
  | trans {r x y z} : SAx.trans r ∈ d.axs.toList → Cl d M r x y → Cl d M r y z → Cl d M r x z
  | refl {r x} : SAx.refl r ∈ d.axs.toList → Cl d M r x x
  | sym {r x y} : SAx.sym r ∈ d.axs.toList → Cl d M r x y → Cl d M r y x

section Complete

variable {D : Type} (M : TModel D) (C : Ctx) (hM : ∀ c ∈ C.cl.toList, valid M c)

def condB (b : Option Nat) (y : D) : Prop :=
  match b with
  | none => True
  | some b => M.conc b y

include hM in
theorem eps_sem {a b : Nat} (h : C.eps a b = true) (x : D) : M.conc a x → M.conc b x := by
  simp only [Ctx.eps, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact id
  · intro hx
    have hv := hM _ (findCl_mem C h) (fun _ => x) (by simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hx)
    simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hv

include hM in
theorem epsR_sem : ∀ (fuel a b : Nat), C.epsR fuel a b = true → ∀ x, M.conc a x → M.conc b x
  | 0, a, b, h, x, hx => eps_sem M C hM (by simpa [Ctx.epsR] using h) x hx
  | fuel + 1, a, b, h, x, hx => by
      simp only [Ctx.epsR, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with h | ⟨i, -, hi⟩
      · exact eps_sem M C hM h x hx
      · split at hi
        · rename_i a' c hcl
          simp only [Bool.and_eq_true, beq_iff_eq] at hi
          obtain ⟨⟨rfl, -⟩, hr⟩ := hi
          have hv := hM _ (getCl_mem C hcl) (fun _ => x) (by simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hx)
          have : M.conc c x := by simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hv
          exact epsR_sem fuel c b hr x this
        · cases hi

include hM in
theorem backC_sem {b : Option Nat} {s a : Nat} (h : C.backC b s a = true) (x y : D)
    (hr : M.rol s x y) (hb : condB M b y) : M.conc a x := by
  cases b with
  | none =>
      have hv := hM _ (findCl_mem C h) (fun i => if i = 1 then y else x) (by simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hr)
      simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hv
  | some b =>
      simp only [Ctx.backC, Bool.or_eq_true] at h
      rcases h with h | h
      · have hv := hM _ (findCl_mem C h) (fun i => if i = 1 then x else y)
          (by simp [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB]; exact ⟨hb, hr⟩)
        simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hv
      · have hv := hM _ (findCl_mem C h) (fun i => if i = 1 then y else x)
          (by simp [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB]; exact ⟨hr, hb⟩)
        simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hv

include hM in
theorem baseOK_sem : ∀ (fuel s : Nat) (b : Option Nat) (a : Nat), C.baseOK fuel s b a = true →
    ∀ x y, M.rol s x y → condB M b y → M.conc a x
  | 0, s, b, a, h, x, y, hr, hb => backC_sem M C hM (by simpa [Ctx.baseOK] using h) x y hr hb
  | fuel + 1, s, b, a, h, x, y, hr, hb => by
      simp only [Ctx.baseOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨u, -, hc, hu⟩
      · exact backC_sem M C hM h x y hr hb
      · have hv := hM _ (findCl_mem C hc) (fun i => if i = 1 then y else x) (by simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hr)
        have : M.rol u x y := by simpa [sat, cA, rA, v0, v1, TModel.evalL, TModel.evalT, condB] using hv
        exact baseOK_sem fuel u b a hu x y this hb

/-- The motive of the table: entries of role `s` propagate along `s`-edges. -/
def Mot (s : Nat) (x y : D) : Prop :=
  ∀ e ∈ C.tab.toList, e.1 = s → condB M e.2.1 y → M.conc e.2.2 x

include hM in
theorem epsIn_sem {b b' : Option Nat} (h : C.epsIn b b' = true) (y : D) :
    condB M b y → condB M b' y := by
  cases b <;> cases b' <;> simp [Ctx.epsIn, condB] at h ⊢
  exact epsR_sem M C hM 4 _ _ h y

theorem tab_mem {i : Nat} {e : Nat × Option Nat × Nat} (h : C.tab[i]? = some e) :
    e ∈ C.tab.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)

include hM in
theorem der_sem {s : Nat} {b : Option Nat} {a : Nat} (h : C.der s b a = true) {x y : D}
    (hm : Mot M C s x y) (hb : condB M b y) : M.conc a x := by
  simp only [Ctx.der, List.any_eq_true] at h
  obtain ⟨i, -, hi⟩ := h
  split at hi
  · rename_i s' b' a' he
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨⟨rfl, hin⟩, hout⟩ := hi
    exact epsR_sem M C hM 4 _ _ hout x (hm _ (tab_mem C he) rfl (epsIn_sem M C hM hin y hb))
  · cases hi

theorem rax_mem {a : SAx} (hrax : C.rax = C.d.axs.toList.filter isRoleAx)
    (h : a ∈ C.d.axs.toList) (hr : isRoleAx a = true) : a ∈ C.rax := by
  rw [hrax]; exact List.mem_filter.mpr ⟨h, hr⟩

include hM in
/-- **The table is a motive for the role closure.** -/
theorem cl_mot (hrax : C.rax = C.d.axs.toList.filter isRoleAx)
    (htab : ∀ e ∈ C.tab.toList, C.entryOK e = true) {s : Nat} {x y : D}
    (hc : Cl C.d M s x y) : Mot M C s x y := by
  induction hc with
  | base hr =>
      intro e he hs hb
      have := htab e he
      simp only [Ctx.entryOK, Bool.and_eq_true] at this
      rw [hs] at this
      exact baseOK_sem M C hM 4 _ _ _ this.1 _ _ hr hb
  | @sub r s x y hax _ ih =>
      intro e he hs hb
      have := htab e he
      simp only [Ctx.entryOK, Bool.and_eq_true, List.all_eq_true] at this
      have h2 := this.2 _ (rax_mem C hrax hax rfl)
      rw [hs] at h2
      simp only [Ctx.entryAx, bne_self_eq_false, Bool.false_or] at h2
      exact der_sem M C hM h2 ih hb
  | @chain r1 r2 s x y z hax _ _ ih1 ih2 =>
      intro e he hs hb
      have := htab e he
      simp only [Ctx.entryOK, Bool.and_eq_true, List.all_eq_true] at this
      have h2 := this.2 _ (rax_mem C hrax hax rfl)
      rw [hs] at h2
      simp only [Ctx.entryAx, bne_self_eq_false, Bool.false_or, List.any_eq_true] at h2
      obtain ⟨i, -, hi⟩ := h2
      split at hi
      · rename_i e' m he'
        simp only [Bool.and_eq_true] at hi
        have hmz := der_sem M C hM hi.1 ih2 hb
        exact der_sem M C hM hi.2 ih1 hmz
      · cases hi
  | @trans r x y z hax _ _ ih1 ih2 =>
      intro e he hs hb
      have := htab e he
      simp only [Ctx.entryOK, Bool.and_eq_true, List.all_eq_true] at this
      have h2 := this.2 _ (rax_mem C hrax hax rfl)
      rw [hs] at h2
      simp only [Ctx.entryAx, bne_self_eq_false, Bool.false_or, List.any_eq_true] at h2
      obtain ⟨i, -, hi⟩ := h2
      split at hi
      · rename_i e' m he'
        simp only [Bool.and_eq_true] at hi
        have hmz := der_sem M C hM hi.1 ih2 hb
        exact der_sem M C hM hi.2 ih1 hmz
      · cases hi
  | @refl r x hax =>
      intro e he hs hb
      have := htab e he
      simp only [Ctx.entryOK, Bool.and_eq_true, List.all_eq_true] at this
      have h2 := this.2 _ (rax_mem C hrax hax rfl)
      rw [hs] at h2
      simp only [Ctx.entryAx, bne_self_eq_false, Bool.false_or] at h2
      obtain ⟨s', b, a⟩ := e
      cases b with
      | none => simp at h2
      | some b => exact epsR_sem M C hM 4 _ _ h2 x hb
  | @sym r x y hax _ _ =>
      intro e he hs _
      have := htab e he
      simp only [Ctx.entryOK, Bool.and_eq_true, List.all_eq_true] at this
      have h2 := this.2 _ (rax_mem C hrax hax rfl)
      rw [hs] at h2
      simp [Ctx.entryAx] at h2

end Complete

section Interp

variable {D : Type} (M : TModel D) (C : Ctx) (x0 : D)

/-- **The OWL interpretation of a clause model**: a class is its concept, a
role is the closure of its relation under the source role axioms. -/
def J : Interp DatatypeMap.trivial D where
  cls s v := ∃ i, i < C.d.names.size ∧ C.d.nm i = s ∧ M.conc i v
  role s u v := ∃ i, i < C.d.names.size ∧ C.d.nm i = s ∧ Cl C.d M i u v
  ind _ := x0
  dprop _ _ _ := False
  dtype _ _ := True

variable (hinj : ∀ i j, i < C.d.names.size → j < C.d.names.size → C.d.nm i = C.d.nm j → i = j)

include hinj in
theorem J_cls {i : Nat} (hi : i < C.d.names.size) (v : D) :
    (J M C x0).cls (C.d.nm i) v ↔ M.conc i v := by
  constructor
  · rintro ⟨j, hj, he, hv⟩
    rwa [hinj j i hj hi he] at hv
  · exact fun hv => ⟨i, hi, rfl, hv⟩

include hinj in
theorem J_role {i : Nat} (hi : i < C.d.names.size) (u v : D) :
    (J M C x0).role (C.d.nm i) u v ↔ Cl C.d M i u v := by
  constructor
  · rintro ⟨j, hj, he, hv⟩
    rwa [hinj j i hj hi he] at hv
  · exact fun hv => ⟨i, hi, rfl, hv⟩

end Interp

theorem wf_cls {d : Dump} (hw : d.WF) {n i : Nat} (h : d.nd n = .cls i) : i < d.names.size := by
  have hwn := wf_of d (n := n) hw
  rw [h] at hwn
  simpa [nodeWF] using hwn

theorem wf_exr {d : Dump} (hw : d.WF) {n r c : Nat} (h : d.nd n = .ex r c) :
    r < d.names.size := by
  have hwn := wf_of d (n := n) hw
  rw [h] at hwn
  simp only [nodeWF, Bool.and_eq_true, decide_eq_true_eq] at hwn
  exact hwn.1

section Complete2

variable {D : Type} (M : TModel D) (C : Ctx) (hM : ∀ c ∈ C.cl.toList, valid M c) (x0 : D)
  (hinj : ∀ i j, i < C.d.names.size → j < C.d.names.size → C.d.nm i = C.d.nm j → i = j)
  (hw : C.d.WF) (hrax : C.rax = C.d.axs.toList.filter isRoleAx)
  (htab : ∀ e ∈ C.tab.toList, C.entryOK e = true)

include hM in
theorem body_conj {body : List FLit} {x : D}
    (hb : ∀ l ∈ body, ∃ e, l = .P (.concept e (.var 0)) ∧ M.conc e x) :
    ∀ l ∈ body, M.evalL (fun _ => x) l := by
  intro l hl
  obtain ⟨e, rfl, he⟩ := hb l hl
  simpa [TModel.evalL, TModel.evalT] using he

include hM in
/-- A clause `body → [C b v0]` whose body atoms hold at `x`. -/
theorem conj_clause {j : Nat} {body : List FLit} {b : Nat} {x : D}
    (hj : C.cl[j]? = some ⟨body, [.P (.concept b (.var 0))]⟩)
    (hb : ∀ l ∈ body, ∃ e, l = .P (.concept e (.var 0)) ∧ M.conc e x) : M.conc b x := by
  have hv := hM _ (getCl_mem C hj) (fun _ => x) (body_conj M C hM hb)
  simpa [TModel.evalL, TModel.evalT] using hv

include hM hinj hw hrax htab in
theorem lowerTo_sem : ∀ (n b : Nat), C.lowerTo n b = true → ∀ x,
    (J M C x0).ext (C.d.ce n) x → M.conc b x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b h x hx
  rw [Ctx.lowerTo] at h
  rw [nd_eq] at h
  split at h
  · rename_i i hn
    rw [ext_cls _ _ hn, J_cls M C x0 hinj (wf_cls hw hn)] at hx
    exact eps_sem M C hM h x hx
  · rename_i hn
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨q, -, hq, h⟩
    · have hv := hM _ (findCl_mem C h) (fun _ => x) (by simp)
      simpa [cA, v0, TModel.evalL, TModel.evalT] using hv
    · have hv := hM _ (findCl_mem C h) (fun _ => x) (by simp)
      exact eps_sem M C hM hq x (by simpa [cA, v0, TModel.evalL, TModel.evalT] using hv)
  · rename_i hn
    exact absurd hx (ext_bot _ _ hn x)
  · rename_i cs hn
    have hall := (ext_and _ _ hn (wf_and C hw hn) x).mp hx
    -- the conjuncts' lower readings
    have key : ∀ l : FLit, (match l with
        | .P (.concept e (.var 0)) => cs.any fun c => if _h : c < n then C.lowerTo c e else false
        | _ => false) = true → ∃ e, l = .P (.concept e (.var 0)) ∧ M.conc e x := by
      intro l hl
      split at hl
      · rename_i e
        refine ⟨e, rfl, ?_⟩
        simp only [List.any_eq_true] at hl
        obtain ⟨c, hc, hc'⟩ := hl
        obtain ⟨hcn, hlow⟩ := dite_true hc'
        exact ih c hcn e hlow x (hall c hc)
      · cases hl
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨c, hc, hcn, hbot⟩ | ⟨j, -, hj⟩) | ⟨q, -, hq, j, -, hj⟩
    · exact absurd (hall c hc) (ext_bot _ _ hbot x)
    · split at hj
      · rename_i body b' hcl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hj
        obtain ⟨rfl, hbody⟩ := hj
        exact conj_clause M C hM hcl fun l hl => key l (hbody l hl)
      · cases hj
    · split at hj
      · rename_i body b' hcl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hj
        obtain ⟨rfl, hbody⟩ := hj
        exact eps_sem M C hM hq x (conj_clause M C hM hcl fun l hl => key l (hbody l hl))
      · cases hj
  · rename_i t c hn
    obtain ⟨hcn, h⟩ := dite_true h
    obtain ⟨y, hy, hcy⟩ := (ext_ex _ _ hn hcn x).mp hx
    have hcl : Cl C.d M t x y := (J_role M C x0 hinj (wf_exr hw hn) x y).mp hy
    have hmot := cl_mot M C hM hrax htab hcl
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with (⟨-, hder⟩ | hbot) | ⟨b', -, hlow, hder⟩
    · exact der_sem M C hM hder hmot trivial
    · exact absurd hcy (ext_bot _ _ hbot y)
    · exact der_sem M C hM hder hmot (ih c hcn b' hlow y hcy)

end Complete2

section Complete3

variable {D : Type} (M : TModel D) (C : Ctx) (hM : ∀ c ∈ C.cl.toList, valid M c) (x0 : D)
  (hinj : ∀ i j, i < C.d.names.size → j < C.d.names.size → C.d.nm i = C.d.nm j → i = j)
  (hw : C.d.WF) (hrax : C.rax = C.d.axs.toList.filter isRoleAx)
  (htab : ∀ e ∈ C.tab.toList, C.entryOK e = true)

theorem rsF_cl : ∀ (fuel r t : Nat), C.rsF fuel r t = true → ∀ {x y : D},
    Cl C.d M r x y → Cl C.d M t x y
  | 0, r, t, h, x, y, hc => by
      simp only [Ctx.rsF, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact hc
      · exact Cl.sub (hasAx_mem C h) hc
  | fuel + 1, r, t, h, x, y, hc => by
      simp only [Ctx.rsF, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with (rfl | h) | ⟨v, -, hv, h⟩
      · exact hc
      · exact Cl.sub (hasAx_mem C h) hc
      · exact rsF_cl fuel v t h (Cl.sub (hasAx_mem C hv) hc)

theorem rs_cl {r t : Nat} (h : C.rs r t = true) {x y : D} (hc : Cl C.d M r x y) :
    Cl C.d M t x y := by
  simp only [Ctx.rs, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (rfl | h) | ⟨-, h⟩
  · exact hc
  · exact Cl.sub (hasAx_mem C h) hc
  · exact rsF_cl M C 6 r t h hc

include hM hinj hw in
theorem upperFrom_sem : ∀ (m a : Nat), C.upperFrom a m = true → ∀ x,
    M.conc a x → (J M C x0).ext (C.d.ce m) x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a h x hx
  rw [Ctx.upperFrom] at h
  rw [nd_eq] at h
  split at h
  · rename_i i hn
    rw [ext_cls _ _ hn, J_cls M C x0 hinj (wf_cls hw hn)]
    exact eps_sem M C hM h x hx
  · rename_i hn
    exact ext_top _ _ hn x
  · rename_i hn
    have hv := hM _ (findCl_mem C h) (fun _ => x) (by simpa [cA, v0, TModel.evalL, TModel.evalT] using hx)
    simp at hv
  · rename_i cs hn
    refine (ext_and _ _ hn (wf_and C hw hn) x).mpr fun c hc => ?_
    simp only [List.all_eq_true] at h
    obtain ⟨hcm, h⟩ := dite_true (h c hc)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with (htop | hup) | ⟨u, -, hu, hup⟩
    · exact ext_top _ _ htop x
    · exact ih c hcm a hup x hx
    · exact ih c hcm u hup x (eps_sem M C hM hu x hx)
  · rename_i t c hn
    obtain ⟨hcm, h⟩ := dite_true h
    simp only [List.any_eq_true] at h
    obtain ⟨i, -, hi⟩ := h
    split at hi
    · rename_i a' r f hcl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at hi
      obtain ⟨⟨rfl, hrt⟩, hfill⟩ := hi
      have hv := hM _ (getCl_mem C hcl) (fun _ => x) (by simpa [TModel.evalL, TModel.evalT] using hx)
      have hr : M.rol r x (M.fn f x) := by simpa [TModel.evalL, TModel.evalT] using hv
      have hrole : (J M C x0).role (C.d.nm t) x (M.fn f x) :=
        (J_role M C x0 hinj (wf_exr hw hn) _ _).mpr (rs_cl M C hrt (Cl.base hr))
      refine (ext_ex _ _ hn hcm x).mpr ⟨M.fn f x, hrole, ?_⟩
      rcases hfill with htop | ⟨j, -, hj⟩
      · exact ext_top _ _ htop _
      · split at hj
        · rename_i a'' u f' hcl'
          simp only [Bool.and_eq_true, beq_iff_eq] at hj
          obtain ⟨⟨rfl, rfl⟩, hup⟩ := hj
          have hv' := hM _ (getCl_mem C hcl') (fun _ => x)
            (by simpa [TModel.evalL, TModel.evalT] using hx)
          have hu : M.conc u (M.fn f' x) := by simpa [TModel.evalL, TModel.evalT] using hv'
          exact ih c hcm u hup _ hu
        · cases hj
    · cases hi

include hM hinj hw in
theorem upperVia_sem {a m : Nat} (h : C.upperVia a m = true) (x : D) (hx : M.conc a x) :
    (J M C x0).ext (C.d.ce m) x := by
  simp only [Ctx.upperVia, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨q, -, hq, h⟩
  · exact upperFrom_sem M C hM x0 hinj hw m a h x hx
  · exact upperFrom_sem M C hM x0 hinj hw m q h x (eps_sem M C hM hq x hx)

include hM hinj hw hrax htab in
theorem subOK_sem : ∀ (m n : Nat), C.subOK n m = true → ∀ x,
    (J M C x0).ext (C.d.ce n) x → (J M C x0).ext (C.d.ce m) x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n h x hx
  rw [Ctx.subOK] at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (((rfl | htop) | hbot) | ⟨b, -, hup, hlow⟩) | hand
  · exact hx
  · exact ext_top _ _ htop x
  · exact absurd hx (ext_bot _ _ hbot x)
  · exact upperFrom_sem M C hM x0 hinj hw m b hup x
      (lowerTo_sem M C hM x0 hinj hw hrax htab n b hlow x hx)
  · rw [nd_eq] at hand
    split at hand
    · rename_i ms hm
      refine (ext_and _ _ hm (wf_and C hw hm) x).mpr fun m' hm' => ?_
      simp only [List.all_eq_true] at hand
      obtain ⟨hlt, hs⟩ := dite_true (hand m' hm')
      exact ih m' hlt n hs x hx
    · cases hand

include hM hinj hw hrax htab in
theorem disjOK_sem {n m : Nat} (h : C.disjOK n m = true) (x : D) :
    ¬ ((J M C x0).ext (C.d.ce n) x ∧ (J M C x0).ext (C.d.ce m) x) := by
  rintro ⟨hn, hm⟩
  simp only [Ctx.disjOK, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ((hb | hb) | ⟨e, he, hk⟩) | ⟨a, -, ha, b, -, hb, hcl⟩
  · exact ext_bot _ _ hb x hn
  · exact ext_bot _ _ hb x hm
  · split at hk
    · rename_i k hkidx
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hk
      obtain ⟨hke, q, -, hq, hz⟩ := hk
      have hext : (J M C x0).ext (C.d.ce k) x := by
        have hkn : C.d.nd k = e := hke
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · refine (ext_and _ _ hkn (wf_and C hw hkn) x).mpr fun c hc => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption
        · refine (ext_and _ _ hkn (wf_and C hw hkn) x).mpr fun c hc => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption
      have hqx := lowerTo_sem M C hM x0 hinj hw hrax htab k q hq x hext
      split at hz
      · rename_i z hzidx
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        exact ext_bot _ _ hz.1 x (upperVia_sem M C hM x0 hinj hw hz.2 x hqx)
      · cases hz
    · cases hk
  · have hax := lowerTo_sem M C hM x0 hinj hw hrax htab n a ha x hn
    have hbx := lowerTo_sem M C hM x0 hinj hw hrax htab m b hb x hm
    rcases hcl with hcl | hcl
    · have hv := hM _ (findCl_mem C hcl) (fun _ => x)
        (by simp [cA, v0, TModel.evalL, TModel.evalT]; exact ⟨hax, hbx⟩)
      simp at hv
    · have hv := hM _ (findCl_mem C hcl) (fun _ => x)
        (by simp [cA, v0, TModel.evalL, TModel.evalT]; exact ⟨hbx, hax⟩)
      simp at hv

end Complete3

/-! ## What `checkCtx` establishes -/

structure Checked (C : Ctx) : Prop where
  inj : ∀ i j, i < C.d.names.size → j < C.d.names.size → C.d.nm i = C.d.nm j → i = j
  wf : C.d.WF
  axwf : ∀ a ∈ C.d.axs.toList, axWF C.d.names.size a = true
  snd : ∀ c ∈ C.cl.toList, C.sndOK c = true
  tab : ∀ e ∈ C.tab.toList, C.entryOK e = true
  ax : ∀ a ∈ C.d.axs.toList, C.axOK a = true
  cov : ∀ c ∈ C.cl.toList, ∀ l ∈ c.body ++ c.head, ∀ k t, l = .P (.concept k t) →
    C.named k = true ∨ isInternal (C.d.nm k) = true

theorem checked_of {C : Ctx} (h : checkCtx C = true) : Checked C := by
  simp only [checkCtx, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hw⟩, haw⟩, hs⟩, ht⟩, ha⟩, hc⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj he
    have h1 := hn i hi
    have h2 := hn j hj
    simp only [Dump.nm] at he
    rw [he] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · exact fun n hn' => hw n hn'
  · exact fun a ha' => haw a (Array.mem_toList_iff.mp ha')
  · exact fun c hc' => hs c (Array.mem_toList_iff.mp hc')
  · exact fun e he => ht e (Array.mem_toList_iff.mp he)
  · exact fun a ha' => ha a (Array.mem_toList_iff.mp ha')
  · intro c hc' l hl k t hkt
    have := hc c (Array.mem_toList_iff.mp hc') l hl
    subst hkt
    simpa [Bool.or_eq_true, Dump.nm] using this

/-! ## The source holds in the interpretation of a clause model -/

section Model2

variable {D : Type} (M : TModel D) (C : Ctx) (hM : ∀ c ∈ C.cl.toList, valid M c) (x0 : D)
  (hC : Checked C) (hrax : C.rax = C.d.axs.toList.filter isRoleAx) (N : List IRI)

theorem J_prop (s : IRI) : (J M C x0).prop (.named s) = (J M C x0).role s := rfl

include hM hC hrax in
theorem J_sat {a : SAx} (ha : a ∈ C.d.axs.toList) : (J M C x0).sat N (C.d.toAx a) := by
  have hok := hC.ax a ha
  have hwf := hC.axwf a ha
  have hsub := fun n m (h : C.subOK n m = true) =>
    subOK_sem M C hM x0 hC.inj hC.wf hrax hC.tab m n h
  cases a with
  | sub n m => simpa [Dump.toAx, Interp.sat] using hsub n m (by simpa [Ctx.axOK] using hok)
  | equiv n m =>
      simp only [Ctx.axOK, Bool.and_eq_true] at hok
      simp only [Dump.toAx, Interp.sat, List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl) e (rfl | rfl) x hx
      · exact hx
      · exact hsub n m hok.1 x hx
      · exact hsub m n hok.2 x hx
      · exact hx
  | disj n m =>
      simp only [Dump.toAx, Interp.sat, List.pairwise_pair]
      exact disjOK_sem M C hM x0 hC.inj hC.wf hrax hC.tab (by simpa [Ctx.axOK] using hok)
  | dom r c =>
      simp only [Dump.toAx, Interp.sat, J_prop]
      intro x y hxy
      have hr : r < C.d.names.size := by simpa [axWF] using hwf
      have hcl := (J_role M C x0 hC.inj hr x y).mp hxy
      have hmot := cl_mot M C hM hrax hC.tab hcl
      simp only [Ctx.axOK, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hok
      rcases hok with htop | ⟨a, -, hup, hder⟩
      · exact ext_top _ _ htop x
      · exact upperVia_sem M C hM x0 hC.inj hC.wf hup x (der_sem M C hM hder hmot trivial)
  | rsub r s =>
      have hr : r < C.d.names.size ∧ s < C.d.names.size := by simpa [axWF] using hwf
      simp only [Dump.toAx, Interp.sat, Interp.chain, J_prop]
      rintro x y ⟨z, hxz, rfl⟩
      exact (J_role M C x0 hC.inj hr.2 x z).mpr
        (Cl.sub ha ((J_role M C x0 hC.inj hr.1 x z).mp hxz))
  | chain r1 r2 s =>
      have hr : (r1 < C.d.names.size ∧ r2 < C.d.names.size) ∧ s < C.d.names.size := by
        simpa [axWF] using hwf
      simp only [Dump.toAx, Interp.sat, Interp.chain, J_prop]
      rintro x y ⟨z, hxz, w, hzw, rfl⟩
      exact (J_role M C x0 hC.inj hr.2 x w).mpr
        (Cl.chain ha ((J_role M C x0 hC.inj hr.1.1 x z).mp hxz)
          ((J_role M C x0 hC.inj hr.1.2 z w).mp hzw))
  | trans r =>
      have hr : r < C.d.names.size := by simpa [axWF] using hwf
      simp only [Dump.toAx, Interp.sat, J_prop]
      intro x y z h1 h2
      exact (J_role M C x0 hC.inj hr x z).mpr
        (Cl.trans ha ((J_role M C x0 hC.inj hr x y).mp h1) ((J_role M C x0 hC.inj hr y z).mp h2))
  | refl r =>
      have hr : r < C.d.names.size := by simpa [axWF] using hwf
      simp only [Dump.toAx, Interp.sat, J_prop]
      intro x
      exact (J_role M C x0 hC.inj hr x x).mpr (Cl.refl ha)
  | sym r =>
      have hr : r < C.d.names.size := by simpa [axWF] using hwf
      simp only [Dump.toAx, Interp.sat, J_prop]
      intro x y h1
      exact (J_role M C x0 hC.inj hr y x).mpr (Cl.sym ha ((J_role M C x0 hC.inj hr x y).mp h1))

include hM hC hrax in
theorem J_model : OWL.Model C.d.onto (J M C x0) := by
  intro ax hax
  simp only [Dump.onto, List.mem_map] at hax
  obtain ⟨a, ha, rfl⟩ := hax
  exact J_sat M C hM x0 hC hrax _ ha

end Model2

/-! ## The theorems of one checked run -/

/-- Concept id `k` is a named class of the dump: it reads as its own `cls` node. -/
def Dump.Named (d : Dump) (k : Nat) : Prop :=
  k < d.names.size ∧ ∃ n, d.cr.getD k [] = [n] ∧ d.nd n = .cls k

theorem named_iff (C : Ctx) (k : Nat) : C.named k = true ↔ C.d.Named k := by
  unfold Ctx.named Dump.Named Ctx.crd
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, ?_⟩
    split at h
    · rename_i n hn
      exact ⟨n, hn, by simpa using h.2⟩
    · cases h.2
  · rintro ⟨hk, n, hn, hc⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hk, ?_⟩
    rw [hn]
    simpa [nd_eq] using hc

section Main

open ContextCalculus.ELCommonSourceRecognizerCopy.Source (Entails)

variable (C : Ctx) (hC : Checked C) (hrax : C.rax = C.d.axs.toList.filter isRoleAx)

theorem conc_named {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (x0 : Dom) {k : Nat}
    (hk : C.d.Named k) (x : Dom) : (MI I C x0).conc k x ↔ I.cls (C.d.nm k) x := by
  obtain ⟨-, n, hn, hc⟩ := hk
  show (∃ m ∈ C.crd k, I.ext (C.d.ce m) x) ↔ _
  rw [show C.crd k = [n] from hn]
  simp [ext_cls I C.d hc]

include hC hrax in
theorem MI_valid {DM : DatatypeMap} {Dom : Type} (I : Interp DM Dom) (hI : OWL.Model C.d.onto I)
    (x0 : Dom) : ∀ c ∈ C.cl.toList, valid (MI I C x0) c := by
  have hI' : ∀ a ∈ C.d.axs.toList, I.sat C.d.onto.namedIndividuals (C.d.toAx a) :=
    fun a ha => hI _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact fun c hc => sndOK_sem I C _ hI' hC.wf x0 hrax (hC.snd c hc)

include hC hrax in
/-- **Exactness of one checked run** (for any context with the checked
indices): the clauses entail `k1 ⊑ k2` iff the source does. -/
theorem ctx_exact {k1 k2 : Nat} (h1 : C.d.Named k1) (h2 : C.d.Named k2) :
    Entails C.cl.toList k1 k2 ↔ OWL.EntailsSub C.d.onto (C.d.nm k1) (C.d.nm k2) := by
  constructor
  · intro hent DM Dom _ I hI x hx
    have := hent Dom (MI I C x) (MI_valid C hC hrax I hI x) x ((conc_named C I x h1 x).mpr hx)
    exact (conc_named C I x h2 x).mp this
  · intro hent D M hM v hv
    have hO := J_model M C hM v hC hrax
    have : Nonempty D := ⟨v⟩
    have := hent DatatypeMap.trivial D (J M C v) hO v
      ((J_cls M C v hC.inj h1.1 v).mpr hv)
    exact (J_cls M C v hC.inj h2.1 v).mp this

include hC hrax in
theorem ctx_incons :
    (∀ (D : Type) [Nonempty D] (M : TModel D), (∀ c ∈ C.cl.toList, valid M c) → False) ↔
      (∀ (DM : DatatypeMap) (Dom : Type) [Nonempty Dom] (I : Interp DM Dom),
        ¬ OWL.Model C.d.onto I) := by
  constructor
  · intro h DM Dom _ I hI
    exact h Dom (MI I C (Classical.arbitrary Dom)) (MI_valid C hC hrax I hI _)
  · intro h D _ M hM
    exact h DatatypeMap.trivial D (J M C (Classical.arbitrary D))
      (J_model M C hM _ hC hrax)

end Main

/-- The context `check` builds. -/
def ctxOf (d : Dump) : Ctx :=
  let C := mkCtx d
  withTab C (pruneTab C (candTab C) 12)

theorem ctxOf_d (d : Dump) : (ctxOf d).d = d := rfl

theorem ctxOf_cl (d : Dump) : (ctxOf d).cl.toList = d.Γ := mkCtx_cl d

theorem ctxOf_rax (d : Dump) : (ctxOf d).rax = d.axs.toList.filter isRoleAx := rfl

theorem check_eq (d : Dump) : check d = checkCtx (ctxOf d) := rfl

open ContextCalculus.ELCommonSourceRecognizerCopy.Source (Entails) in
/-- **The per-run frontend theorem.** When `check d` answers `true`, for every
two named classes `k1`, `k2` of the dump, the worker clauses `d.Γ` (the rows
`nf_all` read) entail `k1 ⊑ k2` exactly when the parsed source `d.onto`
entails `SubClassOf(k1 k2)` under the OWL 2 direct semantics. -/
theorem front_exact {d : Dump} (h : check d = true) {k1 k2 : Nat} (h1 : d.Named k1)
    (h2 : d.Named k2) : Entails d.Γ k1 k2 ↔ OWL.EntailsSub d.onto (d.nm k1) (d.nm k2) := by
  rw [check_eq] at h
  have := ctx_exact (ctxOf d) (checked_of h) (ctxOf_rax d) h1 h2
  rwa [ctxOf_cl] at this

/-- **Consistency of one checked run**: the worker clauses have no model
exactly when the source has none. -/
theorem front_incons {d : Dump} (h : check d = true) :
    (∀ (D : Type) [Nonempty D] (M : TModel D), (∀ c ∈ d.Γ, valid M c) → False) ↔
      (∀ (DM : DatatypeMap) (Dom : Type) [Nonempty Dom] (I : Interp DM Dom),
        ¬ OWL.Model d.onto I) := by
  rw [check_eq] at h
  have := ctx_incons (ctxOf d) (checked_of h) (ctxOf_rax d)
  rwa [ctxOf_cl] at this

/-- **Coverage**: every concept of a worker clause is a named class or one of
KM's own names (which the route never publishes). -/
theorem front_covers {d : Dump} (h : check d = true) :
    ∀ c ∈ d.Γ, ∀ l ∈ c.body ++ c.head, ∀ k t, l = .P (.concept k t) →
      d.Named k ∨ isInternal (d.nm k) = true := by
  rw [check_eq] at h
  intro c hc l hl k t hkt
  rw [← ctxOf_cl] at hc
  rcases (checked_of h).cov c hc l hl k t hkt with h' | h'
  · exact Or.inl ((named_iff (ctxOf d) k).mp h')
  · exact Or.inr h'

/-! ## Non-vacuity

A dump of `A ⊑ ∃r.B`, `∃r.B ⊑ C` with KM's clauses (`A → Q`, `Q → r(x,f(x))`,
`Q → B(f(x))`, `B(y) ∧ r(x,y) → Q(x)`, `Q → C`), checked by the kernel
(`decide +kernel`, no native code) on a context whose indices are plain
functions; `ex_exact` is `ctx_exact` on it: the clauses entail `A ⊑ C` iff the
source does (both hold). -/

def exDump : Dump where
  names := #["⊤", "⊥", "A", "r", "B", "Q_0", "f_Q_0", "C"]
  atoms := #[[0, 2, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 0, 0, 0, 0],
    [0, 5, 0, 0, 0, 0, 0, 0], [1, 3, 0, 0, 0, 1, 6, 0],
    [0, 5, 0, 0, 0, 0, 0, 0], [0, 4, 1, 6, 0, 0, 0, 0],
    [0, 4, 0, 0, 0, 0, 0, 0], [1, 3, 0, 1, 0, 0, 0, 0], [0, 5, 0, 1, 0, 0, 0, 0],
    [0, 5, 0, 0, 0, 0, 0, 0], [0, 7, 0, 0, 0, 0, 0, 0]]
  cls := #[[0, 1, 2], [2, 3, 4], [4, 5, 6], [6, 8, 9], [9, 10, 11]]
  nodes := #[.cls 2, .cls 4, .ex 3 1, .cls 7]
  axs := #[.sub 0 2, .sub 2 3]
  cr := #[[], [], [0], [], [1], [2], [], [3]]
  fr := #[0, 0, 0, 0, 0, 0, 2, 0]

def exCl : Array FCL := (Array.range exDump.cls.size).map (readKA exDump.atoms exDump.cls)

def idxIn {α : Type} [DecidableEq α] (l : List α) (a : α) : Option Nat := l.idxOf? a

def exTab : Array (Nat × Option Nat × Nat) := #[(3, some 4, 5)]

def exCtx : Ctx where
  d := exDump
  cl := exCl
  clIdx := idxIn exCl.toList
  axIdx := idxIn exDump.axs.toList
  bodyIdx a := (List.range exCl.size).filter fun i =>
    match (exCl[i]? : Option FCL) with
    | some ⟨[.P (.concept a' (.var 0))], _⟩ => a' == a
    | _ => false
  headIdx q := (List.range exCl.size).filter fun i =>
    match (exCl[i]? : Option FCL) with
    | some ⟨_, [.P (.concept q' (.var 0))]⟩ => q' == q
    | _ => false
  inv n := (List.range exDump.cr.size).filter fun k => exDump.cr.getD k [] == [n]
  supIdx _ := []
  rax := exDump.axs.toList.filter isRoleAx
  tab := exTab
  tabIdx := idxIn exTab.toList
  tabBy k := (List.range exTab.size).filter fun i =>
    match exTab[i]? with
    | some e => (e.1, e.2.1) == k
    | none => false
  aux _ := false
  nameIdx := idxIn exDump.names.toList
  nodeIdx := idxIn exDump.nodes.toList
  rsup _ := []
  rsupStar _ := []
  fwdC _ := []

theorem exCtx_checked : checkCtx exCtx = true := by decide +kernel

theorem exCtx_cl : exCtx.cl.toList = exCtx.d.Γ := by
  show exCl.toList = exDump.Γ
  simp [exCl, Dump.Γ, srcOf, readKA_eq]

theorem exCtx_rax : exCtx.rax = exCtx.d.axs.toList.filter isRoleAx := rfl

theorem ex_named_A : exDump.Named 2 := ⟨by decide, 0, rfl, rfl⟩
theorem ex_named_C : exDump.Named 7 := ⟨by decide, 3, rfl, rfl⟩

open ContextCalculus.ELCommonSourceRecognizerCopy.Source (Entails) in
/-- The hypotheses of `ctx_exact` hold on `exCtx`. -/
theorem ex_exact :
    Entails exDump.Γ 2 7 ↔ OWL.EntailsSub exDump.onto (exDump.nm 2) (exDump.nm 7) := by
  have := ctx_exact exCtx (checked_of exCtx_checked) exCtx_rax ex_named_A ex_named_C
  rwa [exCtx_cl] at this

end ContextCalculus.ELFrontCheck
