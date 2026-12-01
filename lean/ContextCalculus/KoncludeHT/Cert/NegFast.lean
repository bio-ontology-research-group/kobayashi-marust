import ContextCalculus.KoncludeHT.Cert.NegGraph
import ContextCalculus.KoncludeHT.Cert.NLazy

/-!
# The negative half without the cubic name loop

`checkNegG` (`NegGraph.lean`) looks every class name up in the signature
list (linear), recomputes the class names per row and loops over all names
for every row: cubic in the signature.  `checkNegF` checks the same claims
with untrusted indexes:

* `NIx.ca`, `NIx.ix`: the class list as an array and a map from names to
  positions; a lookup is used only when the array has the name at that
  position, and `ca.toList = σ.cls` is checked once.
* `NIx.wix`: for a class position, candidate witnesses (graph position,
  node); each is re-checked (an unblocked node of an accepted graph with the
  atom).
* Per row with a witness `w0`, only the atoms of `w0` (`FG.atm`) are visited:
  a class name whose atom is absent at `w0` is separated by `w0`.

`checkNegF_sound`: an accepted certificate proves `NegExact`, as
`checkNegG_sound` does.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.OWL ContextCalculus.OWLFrontend.FiniteCover
open ContextCalculus.KoncludeHT

/-- Untrusted indexes for `checkNegF`. -/
structure NIx where
  ca : Array IRI
  ix : Std.HashMap IRI Nat
  wix : Std.HashMap Nat (List (Nat × QNode))

/-- Position of a class name, accepted only if the array has the name there. -/
def lkI (ca : Array IRI) (ix : Std.HashMap IRI Nat) (s : IRI) : Option Nat :=
  match ix[s]? with
  | some k => if ca[k]? == some s then some k else none
  | none => none

theorem lkI_spec {ca : Array IRI} {ix : Std.HashMap IRI Nat} {s : IRI} {k : Nat}
    (h : lkI ca ix s = some k) : ca[k]? = some s := by
  simp only [lkI] at h
  split at h
  · split at h
    · rename_i hc; cases h; simpa using hc
    · cases h
  · cases h

theorem cn_of_arr {σ : Sig} {ca : Array IRI} (hc : ca.toList = σ.cls) {k : Nat} {s : IRI}
    (h : ca[k]? = some s) : σ.cn k = s := by
  have h' : σ.cls[k]? = some s := by rw [← hc]; simpa using h
  obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.1 h'
  simp [Sig.cn, nameAt, hk, he]

/-- A candidate witness of atom `i`, re-checked. -/
def witAt (hs : Array GC) (i : Nat) (p : Nat × QNode) : Option (GC × QNode) :=
  match hs[p.1]? with
  | some g =>
    if g.cs.contains (.atom i) && g.F.mem p.2 && !g.F.blkB p.2 && g.F.tab (.atom i) p.2
    then some (g, p.2) else none
  | none => none

def wsOf (hs : Array GC) (wix : Std.HashMap Nat (List (Nat × QNode))) (i : Nat) : List (GC × QNode) :=
  (wix.getD i []).filterMap (witAt hs i)

theorem wsOf_spec {hs : Array GC} {wix : Std.HashMap Nat (List (Nat × QNode))} {i : Nat}
    {w : GC × QNode} (hw : w ∈ wsOf hs wix i) :
    w.1 ∈ hs.toList ∧ w.1.cs.contains (.atom i) = true ∧ w.1.F.mem w.2 = true ∧
      w.1.F.blkB w.2 = false ∧ w.1.F.tab (.atom i) w.2 = true := by
  simp only [wsOf, List.mem_filterMap] at hw
  obtain ⟨p, -, hp⟩ := hw
  simp only [witAt] at hp
  split at hp
  · rename_i g hg
    split at hp
    · rename_i hc
      cases hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine ⟨?_, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
      exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hg)
    · cases hp
  · cases hp

/-- The slow row check (no indexed witness): finite models only. -/
def rowSlow (names : List IRI) (fs : List FModel) (a : IRI) (supers : List IRI) : Bool :=
  witB fs a && names.all fun b => b == a || supers.contains b || sepB fs a b

def rowF (names : List IRI) (fs : List FModel) (ca : Array IRI) (ix : Std.HashMap IRI Nat)
    (hs : Array GC) (wix : Std.HashMap Nat (List (Nat × QNode))) (row : PublicationRow) : Bool :=
  match row.supers with
  | none => true
  | some supers =>
    match lkI ca ix row.iri with
    | none => rowSlow names fs row.iri supers
    | some i =>
      match wsOf hs wix i with
      | [] => rowSlow names fs row.iri supers
      | w0 :: ws' =>
        let sp := Std.HashSet.ofList supers
        (w0.1.F.atm w0.2).toList.all fun j =>
          (w0 :: ws').any (fun w => !w.1.F.tab (.atom j) w.2) ||
          (match ca[j]? with
           | some n => n == row.iri || sp.contains n || sepB fs row.iri n
           | none => false)

/-- The check over a list of graphs each of which passes `checkG`. -/
def checkNegC (O : Ontology) (ms : List FModel) (σ : Sig) (hl : List GC) (p : Publication)
    (nx : NIx) : Bool :=
  let fs := goodModels O ms
  let names := O.classNames
  (nx.ca.toList == σ.cls) && (!fs.isEmpty || !hl.isEmpty) && signatureB O p &&
    names.all (fun b => (lkI nx.ca nx.ix b).isSome) &&
    p.rows.all (rowF names fs nx.ca nx.ix hl.toArray nx.wix)

def checkNegF (O : Ontology) (ms : List FModel) (σ : Sig) (gs : List GC) (p : Publication)
    (nx : NIx) : Bool :=
  checkNegC O ms σ (goodGraphs O σ gs) p nx

/-- Common data of the graphs checked without a table (`NLazy.lean`). -/
structure LCom where
  sup : Role → List Role
  cs : Std.HashSet XC
  sl : List Role
  gix : Std.HashMap Nat (List XGCI)
  /-- Roles whose super-role table is checked once (`lzGlob`). -/
  good : Std.HashSet Role

/-- The graphs that pass the lazy check, as graph certificates of their lazy tables. -/
def goodLazy (O : Ontology) (σ : Sig) (lc : LCom) (fs : List FG) : List GC :=
  match σ.trOnt O with
  | some (X, A) =>
    if σ.ok && FG.lzGlob lc.sup lc.sl lc.cs X A lc.gix lc.good then
      let cl := lc.cs.toList
      let cnt := cl.filter FG.isCnt
      let qs := cl.filter FG.isQ
      let rest := X.gcis.filter fun g => (FG.key g.lhs).isNone
      let qt := qs.filter (FG.transRel lc.sup X.trans)
      (fs.filter fun F => F.lzOK lc.sup lc.sl lc.cs X A cnt qs qt lc.gix rest lc.good).map
        fun F => ⟨F.lazy lc.sup lc.sl, lc.sup, lc.cs, lc.sl⟩
    else []
  | none => []

theorem goodLazy_spec {O : Ontology} {σ : Sig} {lc : LCom} {fs : List FG} {g : GC}
    (hg : g ∈ goodLazy O σ lc fs) :
    ∃ X A, σ.trOnt O = some (X, A) ∧ σ.ok = true ∧ g.F.checkG g.sup g.cs g.sl X A = true := by
  simp only [goodLazy] at hg
  split at hg
  · rename_i X A htr
    split at hg
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      simp only [List.mem_map, List.mem_filter] at hg
      obtain ⟨F, ⟨-, hF⟩, rfl⟩ := hg
      refine ⟨X, A, htr, hok.1, ?_⟩
      exact FG.lzOK_checkG F lc.sup lc.sl lc.cs
        (fun c hc h => List.mem_filter.2 ⟨hc, h⟩) (fun c hc h => List.mem_filter.2 ⟨hc, h⟩)
        (fun c hc h ht => List.mem_filter.2 ⟨List.mem_filter.2 ⟨hc, h⟩, ht⟩)
        (fun g hg h => List.mem_filter.2 ⟨hg, by simp [h]⟩) hok.2 hF
    · simp at hg
  · simp at hg

def checkNegL (O : Ontology) (ms : List FModel) (σ : Sig) (lc : LCom) (fs : List FG)
    (gs : List GC) (p : Publication) (nx : NIx) : Bool :=
  checkNegC O ms σ (goodLazy O σ lc fs ++ goodGraphs O σ gs) p nx

theorem rowSlow_ok {O : Ontology} {fs : List FModel} (hm : fs.all (fun M => M.2.checkModel O) = true)
    {a : IRI} {supers : List IRI} (h : rowSlow O.classNames fs a supers = true) :
    ¬ OWL.Unsatisfiable O a ∧ ∀ b ∈ O.classNames, b ≠ a → b ∉ supers → ¬ OWL.EntailsSub O a b := by
  simp only [rowSlow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨not_unsat_of_wit hm h.1, fun b hb hne hns => ?_⟩
  rcases h.2 b hb with (hb' | hb') | hb'
  · exact absurd hb' hne
  · exact absurd (List.contains_iff_mem.1 hb') hns
  · exact not_sub_of_sep hm hb'

theorem checkNegC_sound {O : Ontology} {ms : List FModel} {σ : Sig} {hl : List GC} {p : Publication}
    {nx : NIx}
    (hgood : ∀ g ∈ hl, ∃ X A, σ.trOnt O = some (X, A) ∧ σ.ok = true ∧ g.F.checkG g.sup g.cs g.sl X A = true)
    (h : checkNegC O ms σ hl p nx = true) : NegExact O p := by
  simp only [checkNegC, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hca, hne⟩, hsig⟩, hnames⟩, hrows⟩ := h
  have hm := goodModels_all O ms
  generalize goodModels O ms = fs at hne hm hrows
  refine ⟨?_, ((signatureB_exact O p).1 hsig).2.1, ?_⟩
  · intro hi
    rcases hne with hne | hne
    · cases fs with
      | nil => simp at hne
      | cons M _ =>
        exact hi DatatypeMap.trivial (Fin (M.1 + 1)) (M.2.meaning _)
          (model_of_check hm (List.mem_cons_self ..))
    · cases hl with
      | nil => simp at hne
      | cons g _ =>
        obtain ⟨X, A, htr, hσ, hch⟩ := hgood g (List.mem_cons_self ..)
        exact FG.fgG_consistent hσ htr hch hi
  · intro row hrow supers hsup
    have hr := List.all_eq_true.1 hrows row hrow
    simp only [rowF, hsup] at hr
    split at hr
    · exact rowSlow_ok hm hr
    · rename_i i hi
      split at hr
      · exact rowSlow_ok hm hr
      · rename_i w0 ws' hws
        have hw0 : w0 ∈ wsOf hl.toArray nx.wix i := by rw [hws]; exact List.mem_cons_self ..
        have spec := fun {w} (hw : w ∈ w0 :: ws') => by
          rw [← hws] at hw
          exact wsOf_spec hw
        have hiname : σ.cn i = row.iri := cn_of_arr hca (lkI_spec hi)
        -- every witness lies in an accepted graph
        have good : ∀ w ∈ w0 :: ws', ∃ X A, σ.trOnt O = some (X, A) ∧ σ.ok = true ∧
            w.1.F.checkG w.1.sup w.1.cs w.1.sl X A = true := fun w hw =>
          hgood _ (by simpa using (spec hw).1)
        have sepw : ∀ w ∈ w0 :: ws', ∀ j, w.1.F.tab (.atom j) w.2 = false →
            ¬ OWL.EntailsSub O row.iri (σ.cn j) := by
          intro w hw j hj
          obtain ⟨X, A, htr, hσ, hch⟩ := good w hw
          obtain ⟨_, hc, hmem, hb, ht⟩ := spec hw
          rw [← hiname]
          exact FG.fgG_nonsub hσ htr hch hmem hb hc ht hj
        refine ⟨?_, fun b hb hne' hnot => ?_⟩
        · obtain ⟨X, A, htr, hσ, hch⟩ := good w0 (List.mem_cons_self ..)
          obtain ⟨_, hc, hmem, hb, ht⟩ := spec (List.mem_cons_self ..)
          rw [← hiname]
          exact FG.fgG_sat hσ htr hch hmem hb hc ht
        · -- the position of `b`
          have hbs := List.all_eq_true.1 hnames b hb
          obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hbs
          have hjn : σ.cn j = b := cn_of_arr hca (lkI_spec hj)
          cases ht0 : w0.1.F.tab (.atom j) w0.2 with
          | false => rw [← hjn]; exact sepw w0 (List.mem_cons_self ..) j ht0
          | true =>
            have hjm : j ∈ (w0.1.F.atm w0.2).toList := by
              rw [FG.tab_atom] at ht0
              exact Std.HashSet.mem_toList.2 (Std.HashSet.contains_iff_mem.1 ht0)
            have hr' := List.all_eq_true.1 hr j hjm
            simp only [Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true'] at hr'
            rcases hr' with ⟨w, hw, hwj⟩ | hr'
            · rw [← hjn]; exact sepw w hw j hwj
            · have hca' := lkI_spec hj
              rw [hca'] at hr'
              simp only [Bool.or_eq_true, beq_iff_eq] at hr'
              rcases hr' with (hr' | hr') | hr'
              · exact absurd hr' hne'
              · rw [Std.HashSet.contains_ofList] at hr'
                exact absurd (List.contains_iff_mem.1 hr') hnot
              · exact not_sub_of_sep hm hr'

theorem checkNegF_sound {O : Ontology} {ms : List FModel} {σ : Sig} {gs : List GC} {p : Publication}
    {nx : NIx} (h : checkNegF O ms σ gs p nx = true) : NegExact O p :=
  checkNegC_sound (fun _ hg => goodGraphs_spec hg) h

/-- The negative half from finite models, lazily checked graphs and table graphs. -/
theorem checkNegL_sound {O : Ontology} {ms : List FModel} {σ : Sig} {lc : LCom} {fs : List FG}
    {gs : List GC} {p : Publication} {nx : NIx} (h : checkNegL O ms σ lc fs gs p nx = true) :
    NegExact O p :=
  checkNegC_sound (fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact goodLazy_spec hg
    · exact goodGraphs_spec hg) h

/-- The negative half from the lazily checked graphs, computed once by the driver. -/
theorem checkNegC_lazy_sound {O : Ontology} {ms : List FModel} {σ : Sig} {lc : LCom} {fs : List FG}
    {p : Publication} {nx : NIx} (h : checkNegC O ms σ (goodLazy O σ lc fs) p nx = true) :
    NegExact O p :=
  checkNegC_sound (fun _ hg => goodLazy_spec hg) h

/-- The negative half from finite models alone. -/
theorem checkNegC_nil_sound {O : Ontology} {ms : List FModel} {σ : Sig} {p : Publication}
    {nx : NIx} (h : checkNegC O ms σ [] p nx = true) : NegExact O p :=
  checkNegC_sound (fun _ hg => by simp at hg) h

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.checkNegC_lazy_sound
#print axioms ContextCalculus.KoncludeHT.Cert.checkNegC_nil_sound
#print axioms ContextCalculus.KoncludeHT.Cert.checkNegF_sound
#print axioms ContextCalculus.KoncludeHT.Cert.checkNegL_sound
