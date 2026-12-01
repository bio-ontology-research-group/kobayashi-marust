import ContextCalculus.CBAlg.FrontCheckT
import ContextCalculus.CBAlg.FrontRIAX

/-!
# The frontend half with `__ria__` automata over role hierarchies with transitive roles

`FrontCheckT` replaces every role of the closure set by its transitive closure.
That breaks KM's `__ria__` encoding of a consumer `∃S.C` over a
**non-transitive** role `S` with transitive sub-roles (`P26 ⊑ P7`, `P27 ⊑ P7`,
`Trans(P26)`, `Trans(P27)` on 3231; `_has_part` and its four transitive
sub-roles on 4897): the move `q₃(z₀) ∧ S(x,z₀) → q₂(x)` would have to hold for
`S`-paths of any length.  Here the RBox closure of `FrontRIA` is used instead
(`closeR`: every role becomes the union of the paths of its words, so `S`
becomes `S ∪ P26⁺ ∪ P27⁺` and stays non-transitive), with the per-run
admissibility of `FrontRIAX`.

* Soundness (a source model gives a clause model): every `__ria__` and
  `__trans__` marker is read as a disjunction of `∃R.G` and `G` (untrusted
  `psi`); an ε-clause `A(x) → B(x)` holds when every disjunct of `A` is
  covered by one of `B` up to a told role inclusion (`covL`); a move
  `S(x,z₀) ∧ A(z₀) → B(x)` when `∃S.d` is covered for every disjunct `d` of
  `A`, or `d = ∃R.g` and some transitive `T` above `S` and `R` has `∃T.g`
  covered (`riaB`).  Transitive roles: the declared ones and the inverses
  of declared ones (`txB`).
* Completeness (a clause model gives a source model): the pruned bridges are
  restored (`enl`), then the RBox closure is taken for the RBox read off the
  clauses (told inclusions `S(x,z₀) → R(x,z₀)`, transitivity of `Tx`); every
  equality-free clause must be admissible for it (`admR`): no body role
  outside the simple ones, a told inclusion, an inverse bridge (closed under
  the RBox, `mirB`), a domain or range clause of any role, or a move or
  consumer whose automaton reads every word of its role (`goodB`).

`frontOKR` is the Boolean check; readouts `front_entailsR`, `front_unsatR`,
`front_consistentR` (same statements as `FrontCheckT`).
-/

namespace ContextCalculus.CBAlg.FrontCheck

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal ContextCalculus.CBAlg.EqProc
  ContextCalculus.CBAlg.FrontTrans

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-! ## Role inclusions in the source -/

section Src

variable [DecidableEq Con] [DecidableEq Rol]

/-- Told super-roles of `R` in the source, inverses included (bounded search). -/
def upsDN (S : List (GAx Con Rol)) : ℕ → List (DR Rol) → List (DR Rol)
  | 0, L => L
  | n + 1, L =>
    let nw := S.filterMap (fun ax => match ax with
      | .rsub A B => if L.contains A && !L.contains B then some B
          else if L.contains A.inv && !L.contains B.inv then some B.inv else none
      | _ => none)
    if nw.isEmpty then L else upsDN S n (L ++ nw)

def upsD (S : List (GAx Con Rol)) (R : DR Rol) : List (DR Rol) := upsDN S (S.length + 1) [R]

theorem upsDN_sound {D : Type} {I : DI Con Rol D} {S : List (GAx Con Rol)} (hI : DModel I S)
    {R : DR Rol} : ∀ (n : ℕ) (L : List (DR Rol)), (∀ R' ∈ L, ∀ d e, evalR I R d e → evalR I R' d e) →
      ∀ R' ∈ upsDN S n L, ∀ d e, evalR I R d e → evalR I R' d e := by
  intro n
  induction n with
  | zero => intro L hL; exact hL
  | succ n ih =>
    intro L hL
    simp only [upsDN]
    split
    · exact hL
    apply ih
    intro R' hR'
    rcases List.mem_append.1 hR' with hR' | hR'
    · exact hL R' hR'
    · obtain ⟨ax, hax, hf⟩ := List.mem_filterMap.1 hR'
      have hsem := hI ax hax
      cases ax with
      | sub _ _ => simp at hf
      | rsub A B =>
        simp only at hsem hf
        split at hf
        · rename_i hc
          cases hf
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
          intro d e h
          exact hsem d e (hL A hc.1 d e h)
        · split at hf
          · rename_i _ hc
            cases hf
            simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
            intro d e h
            have h1 := (evalR_inv I A d e).1 (hL _ hc.1 d e h)
            exact (evalR_inv I B d e).2 (hsem e d h1)
          · cases hf

theorem upsD_sound {D : Type} {I : DI Con Rol D} {S : List (GAx Con Rol)} (hI : DModel I S)
    {R R' : DR Rol} (h : R' ∈ upsD S R) : ∀ d e, evalR I R d e → evalR I R' d e := by
  refine upsDN_sound hI _ [R] ?_ R' h
  intro R' hR'
  rw [List.mem_singleton] at hR'
  subst hR'
  exact fun _ _ h => h

/-- The disjuncts of a concept. -/
def disjs : DC Con Rol → List (DC Con Rol)
  | .or a b => disjs a ++ disjs b
  | .bot => []
  | c => [c]

theorem ext_disjs {D : Type} (I : DI Con Rol D) (c : DC Con Rol) (d : D) :
    ext I c d ↔ ∃ x ∈ disjs c, ext I x d := by
  induction c with
  | or a b iha ihb =>
    simp only [disjs, ext, List.mem_append, iha, ihb]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · exact ⟨x, Or.inl hx, h⟩
      · exact ⟨x, Or.inr hx, h⟩
    · rintro ⟨x, hx | hx, h⟩
      · exact Or.inl ⟨x, hx, h⟩
      · exact Or.inr ⟨x, hx, h⟩
  | bot => simp [disjs, ext]
  | top => simp [disjs]
  | atom _ => simp [disjs]
  | natom _ => simp [disjs]
  | and _ _ _ _ => simp [disjs]
  | ex _ _ _ => simp [disjs]
  | all _ _ _ => simp [disjs]

/-- `a ⊑ b`: equal, or `∃R.g ⊑ ∃R'.g` for a told `R ⊑ R'`. -/
def covD (ups : DR Rol → List (DR Rol)) (a b : DC Con Rol) : Bool :=
  a == b || match a, b with
    | .ex R g, .ex R' g' => g == g' && (ups R).contains R'
    | _, _ => false

/-- `a` is below some disjunct of `c`. -/
def covL (ups : DR Rol → List (DR Rol)) (a c : DC Con Rol) : Bool := (disjs c).any (covD ups a)

theorem covL_sound {D : Type} {I : DI Con Rol D} {ups : DR Rol → List (DR Rol)}
    (hups : ∀ R R', R' ∈ ups R → ∀ d e, evalR I R d e → evalR I R' d e) {a c : DC Con Rol}
    (h : covL ups a c = true) {d : D} (ha : ext I a d) : ext I c d := by
  obtain ⟨x, hx, hc⟩ := List.any_eq_true.1 h
  refine (ext_disjs I c d).2 ⟨x, hx, ?_⟩
  unfold covD at hc
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | hc
  · exact ha
  · split at hc
    · rename_i R g R' g'
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨rfl, hR⟩ := hc
      obtain ⟨e, he, hg⟩ := ha
      exact ⟨e, hups R R' hR d e he, hg⟩
    · cases hc

end Src

/-! ## The check -/

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- The chains `r ∘ s ⊑ t` hold in `I`. -/
def ChainR {D : Type} (I : DI Con Rol D) (Ch : List (Rol × Rol × Rol)) : Prop :=
  ∀ c ∈ Ch, ∀ a b e, I.role c.1 a b → I.role c.2.1 b e → I.role c.2.2 a e

def DModelR {D : Type} (I : DI Con Rol D) (S : List (GAx Con Rol)) (Fs : List (DR Rol))
    (Ts : List Rol) (Ch : List (Rol × Rol × Rol)) : Prop :=
  DModelT I S Fs Ts ∧ ChainR I Ch

def DEntailsR (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) (A B : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelR I S Fs Ts Ch → ∀ d, I.conc A d → I.conc B d

def DUnsatR (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) (A : Con) : Prop :=
  ∀ (D : Type) (I : DI Con Rol D), DModelR I S Fs Ts Ch → ∀ d, ¬ I.conc A d

def DConsistentR (S : List (GAx Con Rol)) (Fs : List (DR Rol)) (Ts : List Rol)
    (Ch : List (Rol × Rol × Rol)) : Prop :=
  ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelR I S Fs Ts Ch

structure FInR (F Con Rol : Type) where
  t : FInT F Con Rol
  /-- the transitive roles: the declared ones and inverses of declared ones
  (untrusted; checked by `txB`) -/
  Tx : List Rol
  /-- role chains `r ∘ s ⊑ t` of the source (trusted decoding) -/
  Ch : List (Rol × Rol × Rol) := []
  /-- the roles with a word whose letters are not all told sub-roles: the
  targets of chains other than `T ∘ T ⊑ T`, closed upwards (untrusted) -/
  Xc : List Rol := []

variable (x : FInR F Con Rol)

/-- The told super-roles in the source. -/
def upsX (R : DR Rol) : List (DR Rol) := upsD x.t.fi.S.toList R

/-- `∃T.g` is below `B`, also through `∃T.∃R.g' ⊑ ∃T.g'` for a transitive `T ⊒ R`. -/
def colB (T : Rol) (g : DC Con Rol) (B : DC Con Rol) : Bool :=
  covL (upsX x) (.ex (.nm T) g) B ||
  match g with
  | .ex R g' => x.Tx.contains T && (upsX x R).contains (.nm T) && covL (upsX x) (.ex (.nm T) g') B
  | _ => false

/-- The move `S(x,z₀) ∧ A(z₀) → B(x)` is sound for the markers' readings. -/
def moveOK (S : Rol) (A B : Con) : Bool :=
  (disjs (psiC x.t.fi.psi A)).all fun d =>
    covL (upsX x) (.ex (.nm S) d) (psiC x.t.fi.psi B) ||
    match d with
    | .ex R g => (x.Tx.any fun T => (upsX x (.nm S)).contains (.nm T) && (upsX x R).contains (.nm T) &&
        covL (upsX x) (.ex (.nm T) g) (psiC x.t.fi.psi B)) ||
      (x.Ch.any fun c => (upsX x (.nm S)).contains (.nm c.1) && (upsX x R).contains (.nm c.2.1) &&
        colB x c.2.2 g (psiC x.t.fi.psi B))
    | _ => false

/-- A marker clause justified by the readings, role inclusions and
transitivity. -/
def riaB (oc : OClause F Con Rol) : Bool :=
  match oc.body, oc.head with
  | [.cx A], [.cx B] =>
    (disjs (psiC x.t.fi.psi A)).all fun d => covL (upsX x) d (psiC x.t.fi.psi B)
  | [.out S (.z 0), .cn A (.z 0)], [.cx B] => x.t.fi.pru.all (fun p => p.1 != S) && moveOK x S A B
  | [.cn A (.z 0), .out S (.z 0)], [.cx B] => x.t.fi.pru.all (fun p => p.1 != S) && moveOK x S A B
  | _, _ => false

/-- An inverse pair of a declared transitive role. -/
def invPair1 (T T' : Rol) : Bool :=
  x.t.fi.S.toList.any (fun ax => match ax with
    | .rsub (.nm a) (.iv b) => a == T && b == T'
    | _ => false) &&
  x.t.fi.S.toList.any (fun ax => match ax with
    | .rsub (.iv b) (.nm a) => a == T && b == T'
    | _ => false)

/-- `T ⊑ T'⁻` and `T'⁻ ⊑ T`, written either way round. -/
def invPairB (T T' : Rol) : Bool := invPair1 x T T' || invPair1 x T' T

def txB : Bool :=
  x.t.Ts.all x.Tx.contains && x.Tx.all fun T => x.t.Ts.contains T || x.t.Ts.any (invPairB x T)

/-! ### The RBox read off the clauses -/

def inclOf (oc : OClause F Con Rol) : Option (Rol × Rol) :=
  match oc.body, oc.head with
  | [.out S (.z 0)], [.out R (.z 0)] => some (S, R)
  | _, _ => none

def brOne (oc : OClause F Con Rol) : Option (Rol × Rol) :=
  match oc.body, oc.head with
  | [.out R (.z 0)], [.inn S (.z 0)] => some (R, S)
  | _, _ => none

def subsOf (O : List (OClause F Con Rol)) : List (Rol × Rol) := O.filterMap inclOf
def brOf (O : List (OClause F Con Rol)) : List (Rol × Rol) := O.filterMap brOne

def rbO (O : List (OClause F Con Rol)) (Tx : List Rol) (Ch : List (Rol × Rol × Rol)) : FrontRIA.RBox Rol :=
  ⟨subsOf O, Tx.map (fun T => (T, T, T)) ++ Ch⟩

theorem inclOf_spec {oc : OClause F Con Rol} {p : Rol × Rol} (h : inclOf oc = some p) :
    oc.body = [.out p.1 (.z 0)] ∧ oc.head = [.out p.2 (.z 0)] := by
  unfold inclOf at h
  split at h
  · rename_i S R hb hh
    cases h
    exact ⟨hb, hh⟩
  · cases h

theorem brOne_spec {oc : OClause F Con Rol} {p : Rol × Rol} (h : brOne oc = some p) :
    oc.body = [.out p.1 (.z 0)] ∧ oc.head = [.inn p.2 (.z 0)] := by
  unfold brOne at h
  split at h
  · rename_i R S hb hh
    cases h
    exact ⟨hb, hh⟩
  · cases h

theorem mem_subsOf {O : List (OClause F Con Rol)} {p : Rol × Rol} (h : p ∈ subsOf O) :
    FrontRIA.inclC p.1 p.2 ∈ O := by
  obtain ⟨oc, hoc, hp⟩ := List.mem_filterMap.1 h
  obtain ⟨hb, hh⟩ := inclOf_spec hp
  have : oc = FrontRIA.inclC p.1 p.2 := by
    cases oc; simp only at hb hh; subst hb; subst hh; rfl
  exact this ▸ hoc

theorem mem_brOf {O : List (OClause F Con Rol)} {p : Rol × Rol} (h : p ∈ brOf O) :
    (⟨[.out p.1 (.z 0)], [.inn p.2 (.z 0)]⟩ : OClause F Con Rol) ∈ O := by
  obtain ⟨oc, hoc, hp⟩ := List.mem_filterMap.1 h
  obtain ⟨hb, hh⟩ := brOne_spec hp
  have : oc = ⟨[.out p.1 (.z 0)], [.inn p.2 (.z 0)]⟩ := by
    cases oc; simp only at hb hh; subst hb; subst hh; rfl
  exact this ▸ hoc

/-- Candidate automaton edges of the clause list (untrusted; checked in `goodB`). -/
def edgesOf (O : List (OClause F Con Rol)) (Cs : List Con) : FrontRIA.Edges Con Rol :=
  ⟨O.flatMap (fun oc => match oc.head with
      | [.cx Q] =>
        (match oc.body with
          | [.cx Q'] => [(Q, some Q')]
          | _ => []) ++ (if oc.body.isPerm (onX Cs) then [(Q, none)] else [])
      | _ => []),
   O.flatMap (fun oc => match oc.head with
      | [.cx Q] =>
        match oc.body.findSome? (fun a => match a with | .out S (.z 0) => some S | _ => none) with
        | some S =>
          let r := oc.body.erase (.out S (.z 0))
          (match r with
            | [.cn Q' (.z 0)] => [(Q, S, some Q')]
            | _ => []) ++ (if r.isPerm (onZ Cs) then [(Q, S, none)] else [])
        | none => []
      | _ => [])⟩

/-- The inverse bridges are closed under the RBox. -/
def mirB (Tc Tx : List Rol) (Ch : List (Rol × Rol × Rol)) (Rb : FrontRIA.RBox Rol)
    (M : List (Rol × Rol)) : Bool :=
  M.all fun p => !Tc.contains p.1 ||
    (Rb.sub.all (fun q => q.2 != p.1 || !Tc.contains q.1 ||
        M.any (fun u => u.1 == q.1 && FrontRIA.subRB Rb.sub u.2 p.2)) &&
      (!Tx.contains p.1 || M.any (fun a => a.1 == p.1 && Tx.contains a.2 && FrontRIA.subRB Rb.sub a.2 p.2)) &&
      Ch.all (fun c => c.2.2 != p.1 || M.any (fun a => a.1 == c.1 && M.any (fun b => b.1 == c.2.1 &&
        Rb.chain.any (fun c' => c'.1 == b.2 && c'.2.1 == a.2 && FrontRIA.subRB Rb.sub c'.2.2 p.2)))))

/-- Admissible for the RBox closure. -/
def admR (Tc Tx : List Rol) (Ch : List (Rol × Rol × Rol)) (Xc : List Rol) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) : Bool :=
  oc.body.all (roleNotIn Tc) || (inclOf oc).isSome || (brOne oc).isSome ||
  match oc.body.findSome? (outZ0 Tc) with
  | none => false
  | some R =>
    let rest := oc.body.erase (.out R (.z 0))
    let Gs := rest.filterMap cxC
    let Cs := rest.filterMap cnZ0
    -- first step (domain)
    (!Xc.contains R && oc.body.isPerm (onX Gs ++ [.out R (.z 0)]) && oc.head.all isCx) ||
    -- last step (range)
    (!Xc.contains R && oc.body.isPerm (.out R (.z 0) :: onZ Cs) && oc.head.all isCnZ0) ||
    -- a move or consumer with its automaton
    (oc.body.isPerm (.out R (.z 0) :: onZ Cs) && match oc.head with
      | [.cx Q] => FrontRIA.goodB O Cs (rbO O Tx Ch) (edgesOf O Cs) (some Q) R none ||
          (match Cs with
            | [Q'] => FrontRIA.goodB O [] (rbO O Tx Ch) (edgesOf O []) (some Q) R (some Q')
            | _ => false)
      | _ => false)

def frontOKR : Bool :=
  frontOK x.t.fi && x.t.Fs.all (fun R => x.t.fi.pru.all (fun p => p.1 != R.sym)) && txB x &&
  x.t.fi.pru.all (fun p => !x.t.Tc.contains p.1 && !x.t.Tc.contains p.2) &&
  x.t.OE.all (fun oc =>
    if eqFreeB oc then x.t.fi.O.toList.any (sameOC (toOC oc)) || riaB x (toOC oc)
    else match funSch oc with
      | some R => x.t.Fs.contains R && !(x.t.Tc.contains R.sym)
      | none => false) &&
  x.t.fi.O.toList.all (fun oc => x.t.OE.any (fun oc' => eqFreeB oc' && sameOC (toOC oc') oc)) &&
  x.t.Fs.all (fun R => x.t.OE.any (fun oc => funSch oc == some R)) &&
  x.Tx.all x.t.Tc.contains && x.Ch.all (fun c => x.t.Tc.contains c.2.2) &&
  x.Ch.all (fun c => (c.1 == c.2.2 && c.2.1 == c.2.2) || x.Xc.contains c.2.2) &&
  (subsOf (efree x.t)).all (fun p => !x.Xc.contains p.1 || x.Xc.contains p.2) &&
  (subsOf (efree x.t)).all (fun p => !x.t.Tc.contains p.1 || x.t.Tc.contains p.2) &&
  mirB x.t.Tc x.Tx x.Ch (rbO (efree x.t) x.Tx x.Ch) (brOf (efree x.t)) &&
  (efree x.t).all (admR x.t.Tc x.Tx x.Ch x.Xc (efree x.t))

structure OKR : Prop where
  front : frontOK x.t.fi = true
  pru : ∀ R ∈ x.t.Fs, ∀ p ∈ x.t.fi.pru, p.1 ≠ R.sym
  tx : txB x = true
  pruT : ∀ p ∈ x.t.fi.pru, p.1 ∉ x.t.Tc ∧ p.2 ∉ x.t.Tc
  cl : ∀ oc ∈ x.t.OE, (eqFreeB oc = true ∧ (toOC oc ∈ x.t.fi.O.toList ∨ riaB x (toOC oc) = true)) ∨
    ∃ R, funSch oc = some R ∧ R ∈ x.t.Fs ∧ R.sym ∉ x.t.Tc
  back : ∀ oc ∈ x.t.fi.O.toList, oc ∈ efree x.t
  fs : ∀ R ∈ x.t.Fs, ∃ oc ∈ x.t.OE, funSch oc = some R
  txc : ∀ T ∈ x.Tx, T ∈ x.t.Tc
  chT : ∀ c ∈ x.Ch, c.2.2 ∈ x.t.Tc
  xc : ∀ c ∈ x.Ch, ¬ (c.1 = c.2.2 ∧ c.2.1 = c.2.2) → c.2.2 ∈ x.Xc
  xup : ∀ p ∈ subsOf (efree x.t), p.1 ∈ x.Xc → p.2 ∈ x.Xc
  up : ∀ p ∈ subsOf (efree x.t), p.1 ∈ x.t.Tc → p.2 ∈ x.t.Tc
  mir : mirB x.t.Tc x.Tx x.Ch (rbO (efree x.t) x.Tx x.Ch) (brOf (efree x.t)) = true
  adm : ∀ oc ∈ efree x.t, admR x.t.Tc x.Tx x.Ch x.Xc (efree x.t) oc = true

theorem okR_of (h : frontOKR x = true) : OKR x := by
  simp only [frontOKR, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, hp⟩, htx⟩, hpt⟩, hc⟩, hb⟩, hs⟩, htc⟩, hcT⟩, hxc⟩, hxu⟩, hup⟩, hmir⟩, ha⟩ := h
  refine ⟨hf, fun R hR p hp' => (by simpa using hp R hR p hp'), htx, fun p hp' => ?_, fun oc hoc => ?_,
    fun oc hoc => ?_, fun R hR => ?_, fun T hT => List.contains_iff_mem.1 (htc T hT),
    fun c hc' => List.contains_iff_mem.1 (hcT c hc'), fun c hc' hn => ?_, fun p hp' h1 => ?_, fun p hp' h1 => ?_,
    hmir, ha⟩
  · have := hpt p hp'
    exact ⟨fun h => (by rw [List.contains_iff_mem.2 h] at this; cases this.1),
      fun h => (by rw [List.contains_iff_mem.2 h] at this; cases this.2)⟩
  · have := hc oc hoc
    by_cases he : eqFreeB oc = true
    · rw [if_pos he] at this
      rcases Bool.or_eq_true_iff.1 this with h1 | h1
      · obtain ⟨o, ho, hs'⟩ := List.any_eq_true.1 h1
        exact Or.inl ⟨he, Or.inl (sameOC_eq hs' ▸ ho)⟩
      · exact Or.inl ⟨he, Or.inr h1⟩
    · rw [if_neg he] at this
      rcases hR : funSch oc with _ | R <;> rw [hR] at this
      · exact absurd this (by simp)
      · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at this
        refine Or.inr ⟨R, rfl, this.1, fun hm => ?_⟩
        have := this.2
        simp_all
  · obtain ⟨o, ho, h1, h2⟩ := hb oc hoc
    exact (mem_efree x.t).2 ⟨o, ho, h1, sameOC_eq h2⟩
  · obtain ⟨o, ho, h1⟩ := hs R hR
    exact ⟨o, ho, by simpa using h1⟩
  · have := hxc c hc'
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    exact this.resolve_left hn
  · rcases hxu p hp' with h2 | h2
    · rw [List.contains_iff_mem.2 h1] at h2; cases h2
    · exact List.contains_iff_mem.1 h2
  · have := hup p hp'
    rcases this with h2 | h2
    · simp_all
    · exact List.contains_iff_mem.1 h2

/-! ### Soundness -/

variable {x}

theorem tx_trans (h : txB x = true) {D : Type} {I : DI Con Rol D}
    (hI : DModelT I x.t.fi.S.toList x.t.Fs x.t.Ts) {T : Rol} (hT : T ∈ x.Tx) : TransR I T := by
  simp only [txB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true] at h
  rcases h.2 T hT with h1 | ⟨T', hT', hp⟩
  · exact hI.2.2 T h1
  · have hT'tr := hI.2.2 T' hT'
    -- `T ⊑ T'⁻` and `T'⁻ ⊑ T` (or the same for `T'` and `T`)
    have key : ∀ A B : Rol, invPair1 x A B = true →
        (∀ d e, I.role A d e → I.role B e d) ∧ (∀ d e, I.role B e d → I.role A d e) := by
      intro A B hp
      simp only [invPair1, Bool.and_eq_true, List.any_eq_true] at hp
      obtain ⟨⟨ax1, hax1, h1⟩, ⟨ax2, hax2, h2⟩⟩ := hp
      have s1 := hI.1 ax1 hax1
      have s2 := hI.1 ax2 hax2
      constructor
      · rcases ax1 with _ | ⟨_ | a, _ | b⟩ <;> simp at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact fun d e h => s1 d e h
      · rcases ax2 with _ | ⟨_ | b, _ | a⟩ <;> simp at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact fun d e h => s2 d e h
    have e12 : (∀ d e, I.role T d e → I.role T' e d) ∧ (∀ d e, I.role T' e d → I.role T d e) := by
      simp only [invPairB, Bool.or_eq_true] at hp
      rcases hp with hp | hp
      · exact key T T' hp
      · obtain ⟨k1, k2⟩ := key T' T hp
        exact ⟨fun d e h => k2 e d h, fun d e h => k1 e d h⟩
    intro a b c hab hbc
    exact e12.2 a c (hT'tr _ _ _ (e12.1 b c hbc) (e12.1 a b hab))

theorem upsX_sound {D : Type} {I : DI Con Rol D} (hI : DModel I x.t.fi.S.toList) :
    ∀ R R', R' ∈ upsX x R → ∀ d e, evalR I R d e → evalR I R' d e :=
  fun _ _ h => upsD_sound hI h

/-- The move rule in a source model. -/
theorem moveOK_sound (htx : txB x = true) {D : Type} {I : DI Con Rol D}
    (hI : DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch) {S : Rol} {A B : Con} (h : moveOK x S A B = true)
    {d e : D} (hS : I.role S d e) (hA : ext I (psiC x.t.fi.psi A) e) : ext I (psiC x.t.fi.psi B) d := by
  have hu := upsX_sound (x := x) hI.1.1
  obtain ⟨dd, hdd, hde⟩ := (ext_disjs I _ e).1 hA
  have := List.all_eq_true.1 h dd hdd
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · exact covL_sound hu h1 ⟨e, hS, hde⟩
  · split at h1
    · rename_i R g
      obtain ⟨w, hw, hg⟩ := hde
      rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
      · obtain ⟨T, hT, hc⟩ := List.any_eq_true.1 h1
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        obtain ⟨⟨h2, h3⟩, h4⟩ := hc
        have k1 : I.role T d e := hu _ _ h2 d e hS
        have k2 : I.role T e w := hu _ _ h3 e w hw
        exact covL_sound hu h4 ⟨w, tx_trans htx hI.1 hT d e w k1 k2, hg⟩
      · obtain ⟨c, hc, hcc⟩ := List.any_eq_true.1 h1
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hcc
        obtain ⟨⟨h2, h3⟩, h4⟩ := hcc
        have k1 : I.role c.1 d e := hu _ _ h2 d e hS
        have k2 : I.role c.2.1 e w := hu _ _ h3 e w hw
        have k3 : I.role c.2.2 d w := hI.2 c hc d e w k1 k2
        unfold colB at h4
        rcases Bool.or_eq_true_iff.1 h4 with h5 | h5
        · exact covL_sound hu h5 ⟨w, k3, hg⟩
        · split at h5
          · rename_i R2 g2
            simp only [Bool.and_eq_true, List.contains_iff_mem] at h5
            obtain ⟨⟨h6, h7⟩, h8⟩ := h5
            obtain ⟨v, hv, hg2⟩ := hg
            have k4 : I.role c.2.2 w v := hu _ _ h7 w v hv
            exact covL_sound hu h8 ⟨v, tx_trans htx hI.1 h6 d w v k3 k4, hg2⟩
          · cases h5
    · cases h1

theorem riaB_spec {oc : OClause F Con Rol} (h : riaB x oc = true) :
    (∃ A B, oc.body = [.cx A] ∧ oc.head = [.cx B] ∧
      (disjs (psiC x.t.fi.psi A)).all (fun d => covL (upsX x) d (psiC x.t.fi.psi B)) = true) ∨
    (∃ S A B, (oc.body = [.out S (.z 0), .cn A (.z 0)] ∨ oc.body = [.cn A (.z 0), .out S (.z 0)]) ∧
      oc.head = [.cx B] ∧ (∀ p ∈ x.t.fi.pru, p.1 ≠ S) ∧ moveOK x S A B = true) := by
  unfold riaB at h
  split at h
  · rename_i A B hb hh
    exact Or.inl ⟨A, B, hb, hh, h⟩
  · rename_i S A B hb hh
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inr ⟨S, A, B, Or.inl hb, hh, h.1, h.2⟩
  · rename_i A S B hb hh
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inr ⟨S, A, B, Or.inr hb, hh, h.1, h.2⟩
  · cases h

/-- **Soundness**: a model of the source with functional and transitive roles
gives a model of the clause set with equality. -/
theorem modelR_of_dmodelT (h : frontOKR x = true) {D : Type} {I : DI Con Rol D}
    (hI : DModelR I x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch) : ModelE (jOf x.t.fi I) x.t.OE := by
  have ok := okR_of x h
  have hm := model_of_dmodel x.t.fi ok.front hI.1.1
  have hev : ∀ R d e, evalR (dI (jOf x.t.fi I)) R d e ↔ evalR I R d e := by
    intro R d e; cases R <;> rfl
  have hu := upsX_sound (x := x) hI.1.1
  intro oc hoc d e hbody
  rcases ok.cl oc hoc with ⟨-, hmem | hr⟩ | ⟨R, hR, hRF, -⟩
  · obtain ⟨a, ha, hat⟩ := hm _ hmem d e hbody
    exact Or.inl ⟨a, ha, hat⟩
  · rcases riaB_spec hr with ⟨A, B, hb, hh, hc⟩ | ⟨S, A, B, hb, hh, -, hmv⟩
    · have hb0 : oc.body = [.cx A] := hb
      have hh0 : oc.head = [.cx B] := hh
      have hA : ext I (psiC x.t.fi.psi A) d := hbody (.cx A) (by rw [hb0]; simp)
      obtain ⟨dd, hdd, hde⟩ := (ext_disjs I _ d).1 hA
      refine Or.inl ⟨.cx B, by rw [hh0]; simp, ?_⟩
      exact covL_sound hu (List.all_eq_true.1 hc dd hdd) hde
    · have hb0 : oc.body = [.out S (.z 0), .cn A (.z 0)] ∨ oc.body = [.cn A (.z 0), .out S (.z 0)] := hb
      have hh0 : oc.head = [.cx B] := hh
      have hS : I.role S d (e 0) := hbody (.out S (.z 0)) (by rcases hb0 with hb0 | hb0 <;> rw [hb0] <;> simp)
      have hA : ext I (psiC x.t.fi.psi A) (e 0) := hbody (.cn A (.z 0)) (by
        rcases hb0 with hb0 | hb0 <;> rw [hb0] <;> simp)
      exact Or.inl ⟨.cx B, by rw [hh0]; simp, moveOK_sound ok.tx hI hmv hS hA⟩
  · obtain ⟨a, b, i, j, p, q, hb, -, he, -, ha, hb', -, hpq⟩ := funSch_spec hR
    rw [hb] at hbody
    have h1 := (hev _ _ _).1 ((holds_role _ d e ha).1 (hbody a (by simp)))
    have h2 := (hev _ _ _).1 ((holds_role _ d e hb').1 (hbody b (by simp)))
    have := hI.1.2.1 R hRF d _ _ h1 h2
    refine Or.inr (Or.inl ⟨(p, q), by rw [he]; simp, ?_⟩)
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm

/-! ### Completeness -/

section Clo

variable {D : Type} {J : Interp F Con Rol D} {O : List (OClause F Con Rol)} {Tc Tx : List Rol}
  {Ch : List (Rol × Rol × Rol)} {Xc : List Rol}

theorem subModel_rbO (hJ : Model J O) : FrontRIA.SubModel J (rbO O Tx Ch) := by
  intro p hp d e he
  obtain ⟨a, ha, hh⟩ := hJ _ (mem_subsOf hp) d (fun _ => e) (by
    simp only [FrontRIA.inclC, List.mem_singleton, forall_eq]; exact he)
  simp only [FrontRIA.inclC, List.mem_singleton] at ha
  subst ha
  exact hh

theorem simple_rbO (htc : ∀ T ∈ Tx, T ∈ Tc) (hchT : ∀ c ∈ Ch, c.2.2 ∈ Tc)
    (hup : ∀ p ∈ subsOf O, p.1 ∈ Tc → p.2 ∈ Tc) {R : Rol}
    (hR : R ∉ Tc) : FrontRIA.Simple (rbO O Tx Ch) R := by
  refine FrontRIA.simple_of_out (Tc := (· ∈ Tc)) ?_ hup hR
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
    exact htc T hT
  · exact hchT p hp

theorem xc_rbO (hxc : ∀ c ∈ Ch, ¬ (c.1 = c.2.2 ∧ c.2.1 = c.2.2) → c.2.2 ∈ Xc) :
    ∀ p ∈ (rbO O Tx Ch).chain, ¬ (p.1 = p.2.2 ∧ p.2.1 = p.2.2) → p.2.2 ∈ Xc := by
  intro p hp hn
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨T, -, rfl⟩ := List.mem_map.1 hp
    exact absurd ⟨rfl, rfl⟩ hn
  · exact hxc p hp hn

theorem findSome_mem {α β : Type} {f : α → Option β} {l : List α} {b : β} (h : l.findSome? f = some b) :
    ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.findSome?_cons] at h
    split at h
    · rename_i b' hb
      cases h
      exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨a', ha', hb⟩ := ih h
      exact ⟨a', List.mem_cons_of_mem _ ha', hb⟩

/-- **Every admissible clause survives the RBox closure.** -/
theorem admR_clause (hJ : Model J O) (htc : ∀ T ∈ Tx, T ∈ Tc) (hchT : ∀ c ∈ Ch, c.2.2 ∈ Tc)
    (hxc : ∀ c ∈ Ch, ¬ (c.1 = c.2.2 ∧ c.2.1 = c.2.2) → c.2.2 ∈ Xc)
    (hxup : ∀ p ∈ subsOf O, p.1 ∈ Xc → p.2 ∈ Xc)
    (hup : ∀ p ∈ subsOf O, p.1 ∈ Tc → p.2 ∈ Tc) (hmir : mirB Tc Tx Ch (rbO O Tx Ch) (brOf O) = true)
    {oc : OClause F Con Rol} (hoc : oc ∈ O) (hadm : admR Tc Tx Ch Xc O oc = true) (d : D) (e : ℕ → D)
    (hb : ∀ a ∈ oc.body, holdsO (FrontRIA.closeR (rbO O Tx Ch) J) d e a) :
    ∃ a ∈ oc.head, holdsO (FrontRIA.closeR (rbO O Tx Ch) J) d e a := by
  have hsub := subModel_rbO (Tx := Tx) (Ch := Ch) hJ
  have hx := xc_rbO (O := O) (Tx := Tx) hxc
  unfold admR at hadm
  simp only [Bool.or_eq_true] at hadm
  rcases hadm with ((hfree | hin) | hbr) | hrest
  · -- no body role outside the simple ones
    obtain ⟨a, ha, hh⟩ := hJ oc hoc d e (fun a ha => by
      refine (FrontRIA.holdsO_closeR_iff hsub ?_).1 (hb a ha)
      intro R hR
      have := List.all_eq_true.1 hfree a ha
      simp only [roleNotIn, hR, Bool.not_eq_true'] at this
      exact simple_rbO htc hchT hup (fun h => by rw [List.contains_iff_mem.2 h] at this; cases this))
    exact ⟨a, ha, FrontRIA.holdsO_closeR_of hh⟩
  · -- a told inclusion
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hin
    obtain ⟨hbd, hhd⟩ := inclOf_spec hp
    have hpm : p ∈ (rbO O Tx Ch).sub := List.mem_filterMap.2 ⟨oc, hoc, hp⟩
    rw [hbd] at hb
    obtain ⟨w, hw, hpw⟩ : (FrontRIA.closeR (rbO O Tx Ch) J).role p.1 d (e 0) := hb _ (List.mem_singleton_self _)
    rw [hhd]
    exact ⟨_, List.mem_singleton_self _, ⟨w, FrontRIA.Gen.sub hpm hw, hpw⟩⟩
  · -- an inverse bridge
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hbr
    obtain ⟨hbd, hhd⟩ := brOne_spec hp
    have hpm : p ∈ brOf O := List.mem_filterMap.2 ⟨oc, hoc, hp⟩
    rw [hbd] at hb
    obtain ⟨w, hw, hpw⟩ : (FrontRIA.closeR (rbO O Tx Ch) J).role p.1 d (e 0) := hb _ (List.mem_singleton_self _)
    rw [hhd]
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    show (FrontRIA.closeR (rbO O Tx Ch) J).role p.2 (e 0) d
    have hm1 : ∀ q ∈ brOf O, ∀ d e, J.role q.1 d e → J.role q.2 e d := by
      intro q hq d e hde
      obtain ⟨a, ha, hh⟩ := hJ _ (mem_brOf hq) d (fun _ => e) (by
        simp only [List.mem_singleton, forall_eq]; exact hde)
      simp only [List.mem_singleton] at ha
      subst ha
      exact hh
    have hmc : ∀ q ∈ brOf O, q.1 ∈ Tc →
        (∀ r ∈ (rbO O Tx Ch).sub, r.2 = q.1 → r.1 ∉ Tc ∨
          ∃ u ∈ brOf O, u.1 = r.1 ∧ FrontRIA.subRB (rbO O Tx Ch).sub u.2 q.2 = true) ∧
        (q.1 ∈ Tx → ∃ a ∈ brOf O, a.1 = q.1 ∧ a.2 ∈ Tx ∧
          FrontRIA.subRB (rbO O Tx Ch).sub a.2 q.2 = true) ∧
        (∀ c ∈ Ch, c.2.2 = q.1 → ∃ a ∈ brOf O, a.1 = c.1 ∧ ∃ b ∈ brOf O, b.1 = c.2.1 ∧
          ∃ c' ∈ (rbO O Tx Ch).chain, c'.1 = b.2 ∧ c'.2.1 = a.2 ∧
            FrontRIA.subRB (rbO O Tx Ch).sub c'.2.2 q.2 = true) := by
      intro q hq hq1
      have := List.all_eq_true.1 hmir q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this
      rcases this with h0 | ⟨⟨h1, h2⟩, h3⟩
      · simp only [Bool.not_eq_true'] at h0
        rw [List.contains_iff_mem.2 hq1] at h0; cases h0
      · refine ⟨fun r hr hr2 => ?_, fun hT => ?_, fun c hc hc2 => ?_⟩
        · have h4 := List.all_eq_true.1 h1 r hr
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h4
          rcases h4 with (h4 | h4) | h4
          · exact absurd hr2 h4
          · exact Or.inl (fun h => by rw [List.contains_iff_mem.2 h] at h4; cases h4)
          · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h4
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact Or.inr ⟨u, hu, hc.1, hc.2⟩
        · simp only [Bool.not_eq_true'] at h2
          rcases h2 with h4 | h4
          · rw [List.contains_iff_mem.2 hT] at h4; cases h4
          · obtain ⟨a, ha, hc⟩ := List.any_eq_true.1 h4
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
            exact ⟨a, ha, hc.1.1, hc.1.2, hc.2⟩
        · have h4 := List.all_eq_true.1 h3 c hc
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h4
          rcases h4 with h4 | h4
          · exact absurd hc2 h4
          · obtain ⟨a, ha, h5⟩ := List.any_eq_true.1 h4
            simp only [Bool.and_eq_true, beq_iff_eq] at h5
            obtain ⟨ha1, h5⟩ := h5
            obtain ⟨b, hb, h6⟩ := List.any_eq_true.1 h5
            simp only [Bool.and_eq_true, beq_iff_eq] at h6
            obtain ⟨hb1, h6⟩ := h6
            obtain ⟨c', hc', h7⟩ := List.any_eq_true.1 h6
            simp only [Bool.and_eq_true, beq_iff_eq] at h7
            exact ⟨a, ha, ha1, b, hb, hb1, c', hc', h7.1.1, h7.1.2, h7.2⟩
    refine FrontRIA.mirror hsub (brOf O) hm1 ?_ ?_ hw p.2 (by simpa using hpm) d (e 0) hpw
    · intro q hq r hr hr2
      by_cases hq1 : q.1 ∈ Tc
      · rcases (hmc q hq hq1).1 r hr hr2 with h3 | ⟨u, hu, hu1, hu2⟩
        · exact Or.inl (simple_rbO htc hchT hup h3)
        · exact Or.inr ⟨u.2, by rw [← hu1]; exact hu, FrontRIA.subRB_sound hu2⟩
      · refine Or.inl (simple_rbO htc hchT hup (fun h => hq1 ?_))
        rw [← hr2]; exact hup r hr h
    · intro q hq c hc hc2
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hc
        simp only at hc2
        subst hc2
        obtain ⟨a, ha, ha1, ha2, ha3⟩ := (hmc q hq (htc _ hT)).2.1 hT
        refine ⟨a.2, a.2, a.2, ?_, ?_, List.mem_append_left _ (List.mem_map.2 ⟨a.2, ha2, rfl⟩),
          FrontRIA.subRB_sound ha3⟩
        · simp only; rw [← ha1]; exact ha
        · simp only; rw [← ha1]; exact ha
      · have hq1 : q.1 ∈ Tc := hc2 ▸ hchT c hc
        obtain ⟨a, ha, ha1, b, hb, hb1, c', hc', h1, h2, h3⟩ := (hmc q hq hq1).2.2 c hc hc2
        refine ⟨a.2, b.2, c'.2.2, by rw [← ha1]; exact ha, by rw [← hb1]; exact hb, ?_,
          FrontRIA.subRB_sound h3⟩
        rw [← h1, ← h2]; exact hc'
  · -- first step, last step, a move or consumer
    split at hrest
    · exact absurd hrest (by simp)
    rename_i R _
    generalize hGs : List.filterMap cxC (oc.body.erase (.out R (.z 0))) = Gs at hrest
    generalize hCs : List.filterMap cnZ0 (oc.body.erase (.out R (.z 0))) = Cs at hrest
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isPerm_iff, List.all_eq_true] at hrest
    rcases hrest with (⟨⟨hX, hp⟩, hh⟩ | ⟨⟨hX, hp⟩, hh⟩) | ⟨hp, hmv⟩
    · -- first step
      have hmem : ∀ a, a ∈ oc.body ↔ a ∈ onX Gs ++ [.out R (.z 0)] := fun a => hp.mem_iff
      obtain ⟨w, hw, hpw⟩ : (FrontRIA.closeR (rbO O Tx Ch) J).role R d (e 0) :=
        hb (.out R (.z 0)) ((hmem _).2 (by simp))
      have hRX : R ∉ Xc := fun h => by rw [List.contains_iff_mem.2 h] at hX; cases hX
      obtain ⟨m, hm⟩ := FrontRIA.first_edgeX (X := (· ∈ Xc)) hsub hx hxup hRX hw hpw
      obtain ⟨a, ha, hat⟩ := hJ oc hoc d (fun _ => m) (by
        intro a ha
        rcases List.mem_append.1 ((hmem a).1 ha) with h1 | h1
        · obtain ⟨G, -, rfl⟩ := List.mem_map.1 h1
          exact hb _ ha
        · rw [List.mem_singleton] at h1; subst h1; exact hm)
      obtain ⟨B, rfl⟩ := isCx_spec (hh a ha)
      exact ⟨_, ha, hat⟩
    · -- last step
      have hmem : ∀ a, a ∈ oc.body ↔ a ∈ .out R (.z 0) :: onZ Cs := fun a => hp.mem_iff
      obtain ⟨w, hw, hpw⟩ : (FrontRIA.closeR (rbO O Tx Ch) J).role R d (e 0) :=
        hb (.out R (.z 0)) ((hmem _).2 (by simp))
      have hRX : R ∉ Xc := fun h => by rw [List.contains_iff_mem.2 h] at hX; cases hX
      obtain ⟨m, hm⟩ := FrontRIA.last_edgeX (X := (· ∈ Xc)) hsub hx hxup hRX hw hpw
      obtain ⟨a, ha, hat⟩ := hJ oc hoc m e (by
        intro a ha
        rcases List.mem_cons.1 ((hmem a).1 ha) with h1 | h1
        · subst h1; exact hm
        · obtain ⟨C, -, rfl⟩ := List.mem_map.1 h1
          exact hb _ ha)
      obtain ⟨B, rfl⟩ := isCnZ0_spec (hh a ha)
      exact ⟨_, ha, hat⟩
    · -- a move or consumer
      have hmem : ∀ a, a ∈ oc.body ↔ a ∈ .out R (.z 0) :: onZ Cs := fun a => hp.mem_iff
      obtain ⟨w, hw, hpw⟩ : (FrontRIA.closeR (rbO O Tx Ch) J).role R d (e 0) :=
        hb (.out R (.z 0)) ((hmem _).2 (by simp))
      have hC : ∀ C ∈ Cs, J.conc C (e 0) := fun C hC => hb (.cn C (.z 0)) ((hmem _).2 (by
        simp only [List.mem_cons, onZ, List.mem_map]; exact Or.inr ⟨C, hC, rfl⟩))
      split at hmv
      · rename_i Q hh
        rw [hh]
        refine ⟨.cx Q, List.mem_singleton_self _, ?_⟩
        show J.conc Q d
        rcases Bool.or_eq_true_iff.1 hmv with hg | hg
        · have hacc := FrontRIA.goodB_sound hg w hw
          exact FrontRIA.accC_run hJ hsub hacc hpw hC
        · split at hg
          · have hacc := FrontRIA.goodB_sound hg w hw
            exact FrontRIA.accC_run (Cs := []) hJ hsub hacc hpw (hC _ (List.mem_singleton_self _))
          · cases hg
      · cases hmv

end Clo

theorem trans_rbO {D : Type} {K : Interp F Con Rol D} {O : List (OClause F Con Rol)} {Tx : List Rol}
    {Ch : List (Rol × Rol × Rol)}
    (hK : FrontRIA.RModel K (rbO O Tx Ch)) {T : Rol} (hT : T ∈ Tx) : ∀ a b c, K.role T a b → K.role T b c →
      K.role T a c :=
  fun a b c hab hbc => hK.2 (T, T, T) (List.mem_append_left _ (List.mem_map.2 ⟨T, hT, rfl⟩)) a b c hab hbc

/-- **Completeness**: from a model of the clause set with equality, the RBox
closure of the model with the pruned inverse bridges restored is a model of
the source with functional and transitive roles. -/
theorem dmodelR_of_modelE (h : frontOKR x = true) {D : Type} {J : Interp F Con Rol D}
    (hJ : ModelE J x.t.OE) :
    DModelR (dI (FrontRIA.closeR (rbO (efree x.t) x.Tx x.Ch) (enl x.t.fi.pru J))) x.t.fi.S.toList x.t.Fs
      x.t.Ts x.Ch := by
  have ok := okR_of x h
  have hpruOK : pruOK x.t.fi = true := by
    have := ok.front
    simp only [frontOK, Bool.and_eq_true] at this; exact this.1.2
  have hJ0 : Model J (efree x.t) := by
    intro oc hoc d e hbody
    obtain ⟨o, ho, he, rfl⟩ := (mem_efree x.t).1 hoc
    rcases hJ o ho d e hbody with h1 | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
    · exact h1
    · rw [(eqFreeB_iff.1 he).1] at hp; simp at hp
    · rw [(eqFreeB_iff.1 he).2] at hp; simp at hp
  have hJf0 : Model J x.t.fi.O.toList := fun oc hoc => hJ0 oc (ok.back oc hoc)
  have hEf := model_enl x.t.fi hpruOK hJf0
  -- the enlarged model is a model of every equality-free clause
  have hE : Model (enl x.t.fi.pru J) (efree x.t) := by
    intro oc hoc d e hbody
    obtain ⟨o, ho, he, rfl⟩ := (mem_efree x.t).1 hoc
    rcases ok.cl o ho with ⟨-, hmem | hr⟩ | ⟨R, hR, -, -⟩
    · exact hEf _ hmem d e hbody
    · have hsame : ∀ a ∈ (toOC o).body ++ (toOC o).head,
          holdsO (enl x.t.fi.pru J) d e a ↔ holdsO J d e a := by
        intro a ha
        apply holds_same
        intro pr hpr q hq hqe
        rcases riaB_spec hr with ⟨A, B, hb, hh, -⟩ | ⟨S, A, B, hb, hh, hnp, -⟩
        · rw [hb, hh] at ha
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with rfl | rfl <;> simp [FrontCheck.roleOf] at hpr
        · rw [hh] at ha
          have ha' : a = .out S (.z 0) ∨ a = .cn A (.z 0) ∨ a = .cx B := by
            rcases hb with hb | hb <;> rw [hb] at ha <;> simp only [List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at ha <;> tauto
          rcases ha' with rfl | rfl | rfl
          · simp only [FrontCheck.roleOf, Option.some.injEq] at hpr
            subst hpr
            exact hnp q hq hqe
          · simp [FrontCheck.roleOf] at hpr
          · simp [FrontCheck.roleOf] at hpr
      obtain ⟨a, ha, hat⟩ := hJ0 _ hoc d e (fun a ha =>
        (hsame a (List.mem_append_left _ ha)).1 (hbody a ha))
      exact ⟨a, ha, (hsame a (List.mem_append_right _ ha)).2 hat⟩
    · obtain ⟨_, _, _, _, _, _, _, _, he', _⟩ := funSch_spec hR
      rw [(eqFreeB_iff.1 he).1] at he'; simp at he'
  let Rb := rbO (efree x.t) x.Tx x.Ch
  let K := FrontRIA.closeR Rb (enl x.t.fi.pru J)
  have hKc : Model K (efree x.t) := fun oc hoc =>
    admR_clause hE ok.txc ok.chT ok.xc ok.xup ok.up ok.mir hoc (ok.adm oc hoc)
  have hKr : FrontRIA.RModel K Rb := FrontRIA.closeR_rmodel
  have hsubE := subModel_rbO (Tx := x.Tx) (Ch := x.Ch) hE
  have hKf : Model K x.t.fi.O.toList := fun oc hoc => hKc oc (ok.back oc hoc)
  -- enlarging the closed model again changes nothing
  have hKK : enl x.t.fi.pru K = K := by
    have hrole : (enl x.t.fi.pru K).role = K.role := by
      funext ρ d e
      apply propext
      constructor
      · rintro (h1 | ⟨r, hr, h1⟩)
        · exact h1
        · have hrs := simple_rbO (O := efree x.t) ok.txc ok.chT ok.up (ok.pruT _ hr).2
          have h2 := (FrontRIA.role_closeR_simple hsubE hrs).1 h1
          rcases h2 with h3 | ⟨r', hr', h3⟩
          · exact FrontRIA.role_closeR_of (Or.inr ⟨r, hr, h3⟩)
          · have := (pru_unique x.t.fi hpruOK hr hr').2 rfl
            simp only at this
            subst this
            exact FrontRIA.role_closeR_of (Or.inl h3)
      · exact Or.inl
    show (⟨K.conc, (enl x.t.fi.pru K).role, K.fn⟩ : Interp F Con Rol D) = K
    rw [hrole]
  have hD := dmodel_of_model x.t.fi ok.front hKf
  rw [hKK] at hD
  refine ⟨⟨hD, fun R hR => ?_, fun T hT => ?_⟩,
    fun c hc a b e h1 h2 => hKr.2 c (List.mem_append_right _ hc) a b e h1 h2⟩
  swap
  · have htx := ok.tx
    simp only [txB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at htx
    exact trans_rbO hKr (htx.1 T hT)
  have hpru : ∀ p ∈ x.t.fi.pru, p.1 ≠ R.sym := ok.pru R hR
  have hen : ∀ d e, (enl x.t.fi.pru J).role R.sym d e ↔ J.role R.sym d e := by
    intro d e
    simp only [enl]
    constructor
    · rintro (h1 | ⟨r, hr, -⟩)
      · exact h1
      · exact absurd rfl (hpru _ hr)
    · exact Or.inl
  obtain ⟨oc, hoc, hs⟩ := ok.fs R hR
  have hRT : R.sym ∉ x.t.Tc := by
    rcases ok.cl oc hoc with ⟨he, -⟩ | ⟨R', hR', -, hRT⟩
    · obtain ⟨_, _, _, _, _, _, _, _, he', _⟩ := funSch_spec hs
      rw [(eqFreeB_iff.1 he).1] at he'; simp at he'
    · rw [hs] at hR'; cases hR'; exact hRT
  have hRs := simple_rbO (O := efree x.t) ok.txc ok.chT ok.up hRT
  obtain ⟨a, b, i, j, p, q, hb, hh, he, hn, ha, hb', hij, hpq⟩ := funSch_spec hs
  intro d e1 e2 h1 h2
  have hev : ∀ d e, evalR (dI K) R d e ↔ evalR (dI J) R d e := by
    intro d e
    cases R with
    | nm r =>
      show K.role r d e ↔ J.role r d e
      exact (FrontRIA.role_closeR_simple hsubE hRs).trans (hen d e)
    | iv r =>
      show K.role r e d ↔ J.role r e d
      exact (FrontRIA.role_closeR_simple hsubE hRs).trans (hen e d)
  let ev : ℕ → D := fun k => if k = i then e1 else e2
  have hi : ev i = e1 := by simp [ev]
  have hj : ev j = e2 := by simp [ev, Ne.symm hij]
  have hbody : ∀ c ∈ oc.body, holdsO J d ev c := by
    rw [hb]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (holds_role J d ev ha).2 (by simp only [evalO, hi]; exact (hev _ _).1 h1)
    · exact (holds_role J d ev hb').2 (by simp only [evalO, hj]; exact (hev _ _).1 h2)
  rcases hJ oc hoc d ev hbody with h3 | ⟨pq, hpq', hval⟩ | ⟨pq, hpq', -⟩
  · obtain ⟨c, hc, -⟩ := h3
    rw [hh] at hc; simp at hc
  · rw [he] at hpq'
    simp only [List.mem_singleton] at hpq'
    subst hpq'
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [evalO, hi, hj] using hval
    · simpa [evalO, hi, hj] using hval.symm
  · rw [hn] at hpq'; simp at hpq'

/-! ## The readouts -/

/-- **Named subsumption agrees between the clauses and the source with
functional and transitive roles** (with `__ria__` automata). -/
theorem front_entailsR (h : frontOKR x = true) {A B : Con} (hA : x.t.fi.psi A = none)
    (hB : x.t.fi.psi B = none) : EntailsE x.t.OE A B ↔ DEntailsR x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch A B := by
  constructor
  · intro hE D I hI d hAd
    have := hE D (jOf x.t.fi I) (modelR_of_dmodelT h hI) d ((jOf_name x.t.fi I hA d).2 hAd)
    exact (jOf_name x.t.fi I hB d).1 this
  · intro hE D J hJ d hAd
    exact hE D _ (dmodelR_of_modelE h hJ) d hAd

theorem front_unsatR (h : frontOKR x = true) {A : Con} (hA : x.t.fi.psi A = none) :
    UnsatE x.t.OE A ↔ DUnsatR x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch A := by
  constructor
  · intro hU D I hI d hAd
    exact hU D (jOf x.t.fi I) (modelR_of_dmodelT h hI) d ((jOf_name x.t.fi I hA d).2 hAd)
  · intro hU D J hJ d hAd
    exact hU D _ (dmodelR_of_modelE h hJ) d hAd

theorem front_consistentR (h : frontOKR x = true) :
    ConsistentE x.t.OE ↔ DConsistentR x.t.fi.S.toList x.t.Fs x.t.Ts x.Ch := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    exact ⟨D, _, hne, dmodelR_of_modelE h hJ⟩
  · rintro ⟨D, I, hne, hI⟩
    exact ⟨D, jOf x.t.fi I, modelR_of_dmodelT h hI, hne⟩

end ContextCalculus.CBAlg.FrontCheck
