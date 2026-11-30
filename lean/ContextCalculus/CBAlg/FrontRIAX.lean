import ContextCalculus.CBAlg.FrontRIA
import ContextCalculus.CBAlg.FrontTransX

/-!
# The RBox closure of a clause model, for KM's actual `__ria__` clause lists

`FrontRIA.closeR_model` takes the encoded clauses in one fixed atom order and
one automaton per consumer with its states numbered.  KM's lists put the
atoms in another order, share marker states between moves, encode
`__trans__` consumers by a move into the consumer's filler, and also hold
domain and range clauses and inverse bridges of non-simple roles.  Here, for
an RBox whose chains are transitivity axioms `(T,T,T)` (`TrCh`):

* `gen_letters`: every letter of every word of `R` is a told sub-role of `R`,
  so a path of a word of `R` starts and ends with an `R`-edge of the model
  (`first_edge`, `last_edge`): domain and range clauses survive the closure;
* `mirror`: an inverse bridge `R(x,y) → S(y,x)` survives the closure when the
  bridges are closed under the RBox (sub-roles of `R` bridged into sub-roles
  of `S`, transitive roles into transitive roles);
* `AccC`: runs of the automaton that the clause list itself defines (states
  are concept names, `none` is "the filler `⋀C` holds"; moves
  `S(x,z₀) ∧ Q'(z₀) → Q(x)`, `S(x,z₀) ∧ ⋀C(z₀) → Q(x)`; ε-moves
  `Q'(x) → Q(x)`, `⋀C(x) → Q(x)`, all up to atom order); `accC_run`: in a
  model, markers follow runs backwards;
* `goodB`: a decision that every word of `R` has a run from `q` to `q₂`
  (`goodB_sound`), by a set of triples closed under the RBox's rules (the
  greatest fixpoint is computed untrusted, its closure is checked).
-/

namespace ContextCalculus.CBAlg.FrontRIA

set_option linter.unusedSectionVars false

open ContextCalculus.CBAlg FrontTrans

variable {F Con Rol : Type} [DecidableEq Con] [DecidableEq Rol]

/-- Every chain of the RBox is a transitivity axiom `(T,T,T)`. -/
def TrCh (Rb : RBox Rol) : Prop := ∀ p ∈ Rb.chain, p.1 = p.2.2 ∧ p.2.1 = p.2.2

theorem gen_letters {Rb : RBox Rol} (hc : TrCh Rb) {R : Rol} {w : List Rol} (h : Gen Rb R w) :
    ∀ U ∈ w, SubR Rb U R := by
  induction h with
  | base R =>
    intro U hU
    rw [List.mem_singleton] at hU
    subst hU
    exact Relation.ReflTransGen.refl
  | sub hp _ ih => intro U hU; exact Relation.ReflTransGen.tail (ih U hU) hp
  | @chain S₁ S₂ R w₁ w₂ hp _ _ ih₁ ih₂ =>
    intro U hU
    obtain ⟨h1, h2⟩ := hc _ hp
    simp only at h1 h2
    rcases List.mem_append.1 hU with hU | hU
    · rw [← h1]; exact ih₁ U hU
    · rw [← h2]; exact ih₂ U hU

/-- Roles outside a set that holds every chain target and is closed upwards
under the told inclusions are simple. -/
theorem simple_of_out {Rb : RBox Rol} {Tc : Rol → Prop} (hch : ∀ p ∈ Rb.chain, Tc p.2.2)
    (hup : ∀ p ∈ Rb.sub, Tc p.1 → Tc p.2) {R : Rol} (hR : ¬ Tc R) : Simple Rb R := by
  intro w hw
  revert hR
  induction hw with
  | base R => intro _; exact ⟨R, rfl⟩
  | sub hp _ ih => intro hR; exact ih (fun h => hR (hup _ hp h))
  | chain hp _ _ _ _ => intro hR; exact absurd (hch _ hp) hR

/-- Without `TrCh`: outside a set `X` that holds the targets of the chains
other than `(T,T,T)` and is closed upwards, every letter of every word of `R`
is a told sub-role of `R`. -/
theorem gen_lettersX {Rb : RBox Rol} {X : Rol → Prop}
    (hx : ∀ p ∈ Rb.chain, ¬ (p.1 = p.2.2 ∧ p.2.1 = p.2.2) → X p.2.2)
    (hup : ∀ p ∈ Rb.sub, X p.1 → X p.2) {R : Rol} {w : List Rol} (h : Gen Rb R w) (hR : ¬ X R) :
    ∀ U ∈ w, SubR Rb U R := by
  induction h with
  | base R =>
    intro U hU
    rw [List.mem_singleton] at hU
    subst hU
    exact Relation.ReflTransGen.refl
  | sub hp _ ih => intro U hU; exact Relation.ReflTransGen.tail (ih (fun h => hR (hup _ hp h)) U hU) hp
  | @chain S₁ S₂ R w₁ w₂ hp _ _ ih₁ ih₂ =>
    intro U hU
    by_cases hc : (S₁, S₂, R).1 = (S₁, S₂, R).2.2 ∧ (S₁, S₂, R).2.1 = (S₁, S₂, R).2.2
    · obtain ⟨h1, h2⟩ := hc
      simp only at h1 h2
      subst h1; subst h2
      rcases List.mem_append.1 hU with hU | hU
      · exact ih₁ hR U hU
      · exact ih₂ hR U hU
    · exact absurd (hx _ hp hc) hR

section Edges

variable {D : Type} {I : Interp F Con Rol D} {Rb : RBox Rol}

theorem path_lastX {w : List Rol} (hw : w ≠ []) {d e : D} (h : Path I w d e) :
    ∃ w' U m, w = w' ++ [U] ∧ Path I w' d m ∧ I.role U m e := by
  induction w generalizing d with
  | nil => exact absurd rfl hw
  | cons V w ih =>
    obtain ⟨m, hV, hp⟩ := h
    rcases w with _ | ⟨V', w⟩
    · simp only [Path] at hp; subst hp; exact ⟨[], V, d, rfl, rfl, hV⟩
    · obtain ⟨w', U, m', he, hp', hU⟩ := ih (by simp) hp
      exact ⟨V :: w', U, m', by simp [he], ⟨m, hV, hp'⟩, hU⟩

theorem first_edge (hsub : SubModel I Rb) (hc : TrCh Rb) {R : Rol} {w : List Rol} {d e : D}
    (hw : Gen Rb R w) (hp : Path I w d e) : ∃ m, I.role R d m := by
  rcases w with _ | ⟨U, w⟩
  · exact absurd rfl (gen_ne_nil hw)
  · obtain ⟨m, hm, -⟩ := hp
    exact ⟨m, subR_sem hsub (gen_letters hc hw U List.mem_cons_self) hm⟩

theorem first_edgeX {X : Rol → Prop} (hsub : SubModel I Rb)
    (hx : ∀ p ∈ Rb.chain, ¬ (p.1 = p.2.2 ∧ p.2.1 = p.2.2) → X p.2.2)
    (hup : ∀ p ∈ Rb.sub, X p.1 → X p.2) {R : Rol} (hR : ¬ X R) {w : List Rol} {d e : D}
    (hw : Gen Rb R w) (hp : Path I w d e) : ∃ m, I.role R d m := by
  rcases w with _ | ⟨U, w⟩
  · exact absurd rfl (gen_ne_nil hw)
  · obtain ⟨m, hm, -⟩ := hp
    exact ⟨m, subR_sem hsub (gen_lettersX hx hup hw hR U List.mem_cons_self) hm⟩

theorem last_edgeX {X : Rol → Prop} (hsub : SubModel I Rb)
    (hx : ∀ p ∈ Rb.chain, ¬ (p.1 = p.2.2 ∧ p.2.1 = p.2.2) → X p.2.2)
    (hup : ∀ p ∈ Rb.sub, X p.1 → X p.2) {R : Rol} (hR : ¬ X R) {w : List Rol} {d e : D}
    (hw : Gen Rb R w) (hp : Path I w d e) : ∃ m, I.role R m e := by
  obtain ⟨w', U, m, rfl, -, hU⟩ := path_lastX (gen_ne_nil hw) hp
  exact ⟨m, subR_sem hsub (gen_lettersX hx hup hw hR U (by simp)) hU⟩

theorem last_edge (hsub : SubModel I Rb) (hc : TrCh Rb) {R : Rol} {w : List Rol} {d e : D}
    (hw : Gen Rb R w) (hp : Path I w d e) : ∃ m, I.role R m e := by
  obtain ⟨w', U, m, rfl, -, hU⟩ := path_lastX (gen_ne_nil hw) hp
  exact ⟨m, subR_sem hsub (gen_letters hc hw U (by simp)) hU⟩

/-- **Inverse bridges survive the closure** when the bridge pairs `M` hold in
the model and are closed under the RBox's rules. -/
theorem mirror (hsub : SubModel I Rb) (M : List (Rol × Rol))
    (hm1 : ∀ p ∈ M, ∀ d e, I.role p.1 d e → I.role p.2 e d)
    (hm2 : ∀ p ∈ M, ∀ q ∈ Rb.sub, q.2 = p.1 → Simple Rb q.1 ∨ ∃ U', (q.1, U') ∈ M ∧ SubR Rb U' p.2)
    (hm3 : ∀ p ∈ M, ∀ c ∈ Rb.chain, c.2.2 = p.1 → ∃ A' B' S', (c.1, A') ∈ M ∧ (c.2.1, B') ∈ M ∧
      (B', A', S') ∈ Rb.chain ∧ SubR Rb S' p.2) :
    ∀ {R : Rol} {w : List Rol}, Gen Rb R w → ∀ S, (R, S) ∈ M → ∀ d e, Path I w d e →
      (closeR Rb I).role S e d := by
  intro R w hw
  induction hw with
  | base R =>
    intro S hS d e hp
    obtain ⟨m, hm, rfl⟩ := hp
    exact role_closeR_of (hm1 _ hS d m hm)
  | @sub U R w hp hw ih =>
    intro S hS d e hpath
    rcases hm2 _ hS _ hp rfl with hs | ⟨U', hU', hUS⟩
    · obtain ⟨V, rfl⟩ := hs w hw
      obtain ⟨m, hm, rfl⟩ := hpath
      have hU : I.role U d m := gen_one hsub hw V rfl d m hm
      exact role_closeR_of (hm1 _ hS d m (hsub _ hp d m hU))
    · exact subR_sem (closeR_rmodel (Rb := Rb) (I := I)).1 hUS (ih U' hU' d e hpath)
  | @chain A B R w₁ w₂ hp h₁ h₂ ih₁ ih₂ =>
    intro S hS d e hpath
    obtain ⟨m, hp₁, hp₂⟩ := path_split hpath
    obtain ⟨A', B', S', hA, hB, hc, hSS⟩ := hm3 _ hS _ hp rfl
    have k1 := ih₁ A' hA d m hp₁
    have k2 := ih₂ B' hB m e hp₂
    exact subR_sem (closeR_rmodel (Rb := Rb) (I := I)).1 hSS
      ((closeR_rmodel (Rb := Rb) (I := I)).2 _ hc e m d k2 k1)

end Edges

/-! ## Runs of the automaton defined by the clause list -/

section Acc

variable (O : List (OClause F Con Rol)) (Rb : RBox Rol) (Cs : List Con)

/-- An ε-move into `Q`: `Q'(x) → Q(x)`, or `⋀C(x) → Q(x)` for the target `none`. -/
def EpC (Q : Con) : Option Con → Prop
  | some Q' => MemP O ⟨[.cx Q'], [.cx Q]⟩
  | none => MemP O ⟨onX Cs, [.cx Q]⟩

/-- A move into `Q` over `S`: `S(x,z₀) ∧ Q'(z₀) → Q(x)`, or
`S(x,z₀) ∧ ⋀C(z₀) → Q(x)` for the target `none`. -/
def MvC (Q : Con) (S : Rol) : Option Con → Prop
  | some Q' => MemP O ⟨[.out S (.z 0), .cn Q' (.z 0)], [.cx Q]⟩
  | none => MemP O ⟨.out S (.z 0) :: onZ Cs, [.cx Q]⟩

/-- Runs: a move over `S` reads any told sub-role of `S`. -/
inductive AccC : Option Con → List Rol → Option Con → Prop
  | nil (q : Option Con) : AccC q [] q
  | eps {Q : Con} {q' q₂ : Option Con} {w : List Rol} : EpC O Cs Q q' → AccC q' w q₂ →
      AccC (some Q) w q₂
  | move {Q : Con} {S U : Rol} {q' q₂ : Option Con} {w : List Rol} : MvC O Cs Q S q' →
      SubR Rb U S → AccC q' w q₂ → AccC (some Q) (U :: w) q₂

variable {O Rb Cs}

theorem accC_append {q q' q₂ : Option Con} {w₁ w₂ : List Rol} (h₁ : AccC O Rb Cs q w₁ q')
    (h₂ : AccC O Rb Cs q' w₂ q₂) : AccC O Rb Cs q (w₁ ++ w₂) q₂ := by
  induction h₁ with
  | nil => exact h₂
  | eps hq _ ih => exact AccC.eps hq (ih h₂)
  | move hq hU _ ih => exact AccC.move hq hU (ih h₂)

/-- The value of a state: the marker, or the filler for `none`. -/
def val {D : Type} (I : Interp F Con Rol D) (Cs : List Con) : Option Con → D → Prop
  | some Q, d => I.conc Q d
  | none, d => ∀ C ∈ Cs, I.conc C d

/-- **Markers follow the runs backwards.** -/
theorem accC_run {D : Type} {I : Interp F Con Rol D} (hI : Model I O) (hsub : SubModel I Rb)
    {q q₂ : Option Con} {w : List Rol} (h : AccC O Rb Cs q w q₂) :
    ∀ {d e : D}, Path I w d e → val I Cs q₂ e → val I Cs q d := by
  induction h with
  | nil q => intro d e hp he; cases hp; exact he
  | @eps Q q' q₂ w hq _ ih =>
    intro d e hp he
    have hv := ih hp he
    cases q' with
    | some Q' =>
      simp only [EpC] at hq
      have hm := model_memP hI hq
      obtain ⟨a, ha, hh⟩ := hm _ (List.mem_singleton_self _) d (fun _ => d) (by
        intro a ha
        rw [List.mem_singleton] at ha
        subst ha
        exact hv)
      rw [List.mem_singleton] at ha
      subst ha
      exact hh
    | none =>
      simp only [EpC] at hq
      have hm := model_memP hI hq
      obtain ⟨a, ha, hh⟩ := hm _ (List.mem_singleton_self _) d (fun _ => d)
        ((holds_onX I Cs d _).2 hv)
      rw [List.mem_singleton] at ha
      subst ha
      exact hh
  | @move Q S U q' q₂ w hq hU _ ih =>
    intro d e hp he
    obtain ⟨m, hm, hp'⟩ := hp
    have hv := ih hp' he
    have hS : I.role S d m := subR_sem hsub hU hm
    cases q' with
    | some Q' =>
      simp only [MvC] at hq
      have hmd := model_memP hI hq
      obtain ⟨a, ha, hh⟩ := hmd _ (List.mem_singleton_self _) d (fun _ => m) (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hS
        · exact hv)
      rw [List.mem_singleton] at ha
      subst ha
      exact hh
    | none =>
      simp only [MvC] at hq
      have hmd := model_memP hI hq
      obtain ⟨a, ha, hh⟩ := hmd _ (List.mem_singleton_self _) d (fun _ => m) (by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hS
        · exact (holds_onZ I Cs d (fun _ => m)).2 hv a ha)
      rw [List.mem_singleton] at ha
      subst ha
      exact hh

/-! ### The decision -/

variable [DecidableEq F]

def epB (O : List (OClause F Con Rol)) (Cs : List Con) (Q : Con) : Option Con → Bool
  | some Q' => memPB O ⟨[.cx Q'], [.cx Q]⟩
  | none => memPB O ⟨onX Cs, [.cx Q]⟩

def mvB (O : List (OClause F Con Rol)) (Cs : List Con) (Q : Con) (S : Rol) : Option Con → Bool
  | some Q' => memPB O ⟨[.out S (.z 0), .cn Q' (.z 0)], [.cx Q]⟩
  | none => memPB O ⟨.out S (.z 0) :: onZ Cs, [.cx Q]⟩

theorem epB_sound {Q : Con} {q : Option Con} (h : epB O Cs Q q = true) : EpC O Cs Q q := by
  cases q <;> exact memPB_sound h

theorem mvB_sound {Q : Con} {S : Rol} {q : Option Con} (h : mvB O Cs Q S q = true) :
    MvC O Cs Q S q := by
  cases q <;> exact memPB_sound h

/-- Candidate edges (untrusted; each one is checked before use). -/
structure Edges (Con Rol : Type) where
  eps : List (Con × Option Con)
  mv : List (Con × Rol × Option Con)

/-- The verified edges. -/
def Edges.ok (O : List (OClause F Con Rol)) (Cs : List Con) (E : Edges Con Rol) : Bool :=
  E.eps.all (fun p => epB O Cs p.1 p.2) && E.mv.all (fun p => mvB O Cs p.1 p.2.1 p.2.2)

/-- Told super-roles, by a bounded search. -/
def upsN (sub : List (Rol × Rol)) : ℕ → List Rol → List Rol
  | 0, L => L
  | n + 1, L =>
    let nw := (sub.filter (fun p => L.contains p.1 && !L.contains p.2)).map (·.2)
    if nw.isEmpty then L else upsN sub n (L ++ nw)

def subRB (sub : List (Rol × Rol)) (U S : Rol) : Bool := (upsN sub (sub.length + 1) [U]).contains S

theorem upsN_sound {Rb : RBox Rol} {U : Rol} :
    ∀ (n : ℕ) (L : List Rol), (∀ V ∈ L, SubR Rb U V) → ∀ V ∈ upsN Rb.sub n L, SubR Rb U V := by
  intro n
  induction n with
  | zero => intro L hL; exact hL
  | succ n ih =>
    intro L hL
    simp only [upsN]
    split
    · exact hL
    apply ih
    intro V hV
    rcases List.mem_append.1 hV with hV | hV
    · exact hL V hV
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hV
      obtain ⟨hp, hc⟩ := List.mem_filter.1 hp
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      exact Relation.ReflTransGen.tail (hL _ hc.1) hp

theorem subRB_sound {Rb : RBox Rol} {U S : Rol} (h : subRB Rb.sub U S = true) : SubR Rb U S := by
  unfold subRB at h
  refine upsN_sound _ [U] ?_ S (List.contains_iff_mem.1 h)
  intro V hV
  rw [List.mem_singleton] at hV
  subst hV
  exact Relation.ReflTransGen.refl

/-- ε-closure, by a bounded search over the edges. -/
def reachN (E : Edges Con Rol) : ℕ → List (Option Con) → List (Option Con)
  | 0, L => L
  | n + 1, L => reachN E n (L ++ E.eps.filterMap (fun p =>
      if L.contains (some p.1) && !L.contains p.2 then some p.2 else none))

def reach (E : Edges Con Rol) (q : Option Con) : List (Option Con) := reachN E (E.eps.length + 1) [q]

/-- `p` is ε-reachable from `q`: every run from `p` is a run from `q`. -/
def PreC (O : List (OClause F Con Rol)) (Rb : RBox Rol) (Cs : List Con) (q p : Option Con) : Prop :=
  ∀ w q₃, AccC O Rb Cs p w q₃ → AccC O Rb Cs q w q₃

theorem reachN_sound {E : Edges Con Rol} (hE : E.ok O Cs = true) {q : Option Con} :
    ∀ (n : ℕ) (L : List (Option Con)), (∀ p ∈ L, PreC O Rb Cs q p) →
      ∀ p ∈ reachN E n L, PreC O Rb Cs q p := by
  have hEe : ∀ p ∈ E.eps, epB O Cs p.1 p.2 = true := by
    simp only [Edges.ok, Bool.and_eq_true, List.all_eq_true] at hE; exact hE.1
  intro n
  induction n with
  | zero => intro L hL; exact hL
  | succ n ih =>
    intro L hL
    apply ih
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hL p hp
    · obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 hp
      split at hf
      · rename_i hc
        cases hf
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
        intro w q₃ hw
        exact hL _ hc.1 w q₃ (AccC.eps (epB_sound (hEe e he)) hw)
      · cases hf

theorem reach_sound {E : Edges Con Rol} (hE : E.ok O Cs = true) {q p : Option Con}
    (h : p ∈ reach E q) : PreC O Rb Cs q p := by
  refine reachN_sound hE _ [q] ?_ p h
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact fun _ _ h => h

/-- A table of ε-closures, one per state (looked up by state). -/
def rtab (T : List (Option Con × List (Option Con))) (q : Option Con) : List (Option Con) :=
  match T.find? (fun p => p.1 == q) with
  | some p => p.2
  | none => [q]

theorem rtab_sound {E : Edges Con Rol} (hE : E.ok O Cs = true) {st : List (Option Con)}
    {q p : Option Con} (h : p ∈ rtab (st.map fun a => (a, reach E a)) q) : PreC O Rb Cs q p := by
  unfold rtab at h
  split at h
  · rename_i pr hpr
    have h1 := List.find?_some hpr
    have h2 := List.mem_of_find?_eq_some hpr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 h2
    simp only [beq_iff_eq] at h1
    subst h1
    exact reach_sound hE h
  · rw [List.mem_singleton] at h
    subst h
    exact fun _ _ h => h

/-- A one-letter run from `q` to `q₂` over `R`. -/
def baseT (sub : List (Rol × Rol)) (E : Edges Con Rol) (T : List (Option Con × List (Option Con)))
    (q : Option Con) (R : Rol) (q₂ : Option Con) : Bool :=
  (rtab T q).any fun p => match p with
    | some P => E.mv.any fun m => m.1 == P && subRB sub R m.2.1 && (rtab T m.2.2).contains q₂
    | none => false

theorem baseT_sound {E : Edges Con Rol} (hE : E.ok O Cs = true) {st : List (Option Con)}
    {q q₂ : Option Con} {R : Rol}
    (h : baseT Rb.sub E (st.map fun a => (a, reach E a)) q R q₂ = true) : AccC O Rb Cs q [R] q₂ := by
  have hEm : ∀ p ∈ E.mv, mvB O Cs p.1 p.2.1 p.2.2 = true := by
    simp only [Edges.ok, Bool.and_eq_true, List.all_eq_true] at hE; exact hE.2
  obtain ⟨p, hp, hpm⟩ := List.any_eq_true.1 h
  rcases p with _ | P
  · simp at hpm
  · obtain ⟨m, hm, hc⟩ := List.any_eq_true.1 hpm
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hmv := mvB_sound (hEm m hm)
    rw [h1] at hmv
    have hrun : AccC O Rb Cs (some P) [R] q₂ :=
      AccC.move hmv (subRB_sound h2) (rtab_sound hE h3 [] q₂ (AccC.nil q₂))
    exact rtab_sound hE hp _ _ hrun

/-- The closure condition of a triple set `G` over the states `st`; `B0`
holds the triples with a one-letter run. -/
def condB (Rb : RBox Rol) (st : List (Option Con)) (B0 G : List (Option Con × Rol × Option Con))
    (t : Option Con × Rol × Option Con) : Bool :=
  B0.contains t &&
  Rb.sub.all (fun p => p.2 != t.2.1 || G.contains (t.1, p.1, t.2.2)) &&
  Rb.chain.all (fun c => c.2.2 != t.2.1 ||
    st.any (fun m => G.contains (t.1, c.1, m) && G.contains (m, c.2.1, t.2.2)))

theorem good_of_closed {st : List (Option Con)} {B0 G : List (Option Con × Rol × Option Con)}
    (hB : ∀ t ∈ B0, AccC O Rb Cs t.1 [t.2.1] t.2.2) (hG : G.all (condB Rb st B0 G) = true) :
    ∀ {R : Rol} {w : List Rol}, Gen Rb R w → ∀ q q₂, (q, R, q₂) ∈ G → AccC O Rb Cs q w q₂ := by
  have hc : ∀ t ∈ G, condB Rb st B0 G t = true := fun t ht => List.all_eq_true.1 hG t ht
  intro R w hw
  induction hw with
  | base R =>
    intro q q₂ ht
    have := hc _ ht
    simp only [condB, Bool.and_eq_true, List.contains_iff_mem] at this
    exact hB _ this.1.1
  | @sub U R w hp _ ih =>
    intro q q₂ ht
    have := hc _ ht
    simp only [condB, Bool.and_eq_true, List.all_eq_true] at this
    have h2 := this.1.2 _ hp
    simp only [bne_self_eq_false, Bool.false_or, List.contains_iff_mem] at h2
    exact ih q q₂ h2
  | @chain A B R w₁ w₂ hp _ _ ih₁ ih₂ =>
    intro q q₂ ht
    have := hc _ ht
    simp only [condB, Bool.and_eq_true, List.all_eq_true] at this
    have h3 := this.2 _ hp
    simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      List.contains_iff_mem] at h3
    obtain ⟨m, -, h1, h2⟩ := h3
    exact accC_append (ih₁ q m h1) (ih₂ m q₂ h2)

/-- Untrusted: the states reachable from `q`. -/
def statesN (E : Edges Con Rol) : ℕ → List (Option Con) → List (Option Con)
  | 0, L => L
  | n + 1, L =>
    let nx := (E.eps.filterMap fun p => if L.contains (some p.1) then some p.2 else none) ++
      (E.mv.filterMap fun p => if L.contains (some p.1) then some p.2.2 else none)
    let L' := L ++ (nx.filter fun q => !L.contains q).eraseDups
    if L'.length == L.length then L else statesN E n L'

/-- Untrusted: told sub-roles of `R` (the roles the closure conditions mention). -/
def downsN (sub : List (Rol × Rol)) (ch : List (Rol × Rol × Rol)) : ℕ → List Rol → List Rol
  | 0, L => L
  | n + 1, L =>
    let L' := L ++ (((sub.filter fun p => L.contains p.2 && !L.contains p.1).map (·.1)) ++
      ((ch.filter fun c => L.contains c.2.2).flatMap fun c => [c.1, c.2.1]).filter (fun r => !L.contains r)).eraseDups
    if L'.length == L.length then L else downsN sub ch n L'

/-- Untrusted: the greatest closed triple set, by removing failing triples. -/
def gfpN (Rb : RBox Rol) (st : List (Option Con)) (B0 : List (Option Con × Rol × Option Con)) :
    ℕ → List (Option Con × Rol × Option Con) → List (Option Con × Rol × Option Con)
  | 0, G => G
  | n + 1, G =>
    let G' := G.filter (condB Rb st B0 G)
    if G'.length == G.length then G else gfpN Rb st B0 n G'

/-- Every word of `R` has a run from `q` to `q₂`. -/
def goodB (O : List (OClause F Con Rol)) (Cs : List Con) (Rb : RBox Rol) (E0 : Edges Con Rol)
    (q : Option Con) (R : Rol) (q₂ : Option Con) : Bool :=
  let st := statesN E0 (E0.eps.length + E0.mv.length + 1) [q]
  let E : Edges Con Rol := ⟨E0.eps.filter (fun p => st.contains (some p.1)),
    E0.mv.filter (fun p => st.contains (some p.1))⟩
  let T := st.map fun a => (a, reach E a)
  let rs := downsN Rb.sub Rb.chain (Rb.sub.length + 2 * Rb.chain.length + 1) [R]
  let B0 := st.flatMap fun a => rs.flatMap fun r => (st.filter fun b => baseT Rb.sub E T a r b).map
    fun b => (a, r, b)
  let G := gfpN Rb st B0 (B0.length + 1) B0
  E.ok O Cs && G.all (condB Rb st B0 G) && G.contains (q, R, q₂)

theorem goodB_sound {E0 : Edges Con Rol} {q q₂ : Option Con} {R : Rol}
    (h : goodB O Cs Rb E0 q R q₂ = true) : ∀ w, Gen Rb R w → AccC O Rb Cs q w q₂ := by
  simp only [goodB, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hE, hG⟩, hm⟩ := h
  refine fun w hw => good_of_closed ?_ hG hw q q₂ hm
  intro t ht
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at ht
  obtain ⟨a, -, r, -, b, ⟨-, hb⟩, rfl⟩ := ht
  exact baseT_sound hE hb

end Acc

end ContextCalculus.CBAlg.FrontRIA
