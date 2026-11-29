import ContextCalculus.CBAlg.AtLeastGround

/-!
# DL8 is answer-neutral for KM's definer shapes of negative nominals
(`docs/CB-ALGORITHM-PROOF.md` section 4.54)

KM writes a nominal `{o}` as the class name `N = __nom__o` with DL7
`→ N(o)` and DL8 `N(x) → x ≈ o`.  `AtLeastNomNeg` proves at the source level
that DL8 can be left out when every nominal occurs only negatively, and the
engine (`engine/src/ineqdrop.rs`, `inert_dl8`) used the clause-level
sufficient condition "no clause head mentions `N` except DL7".  KM's
definers break that condition although the nominal is negative: for
`∃r.{o} ⊑ C` KM writes the definer `Q` in both directions,
`Q(x) → r(x, f(x))`, `Q(x) → N(f(x))`, `N(y) ∧ r(x, y) → Q(x)`, and for
`A ⊓ {o} ⊑ ⊥` the conjunction definer `Q(x) → N(x)`, `A(x) ∧ N(x) → Q(x)`.

This file proves a clause-level condition (`SafeC`, `SafeF`) that admits
these shapes, over KM's clauses with equality (`OClauseE`) and ground facts.
The model transformation (`shI`) shrinks every *pinned* name `P`
(`pin P = some o`: the nominal names and the conjunction definers of a
nominal) to `{o}`, shrinks every *existential definer* `Q`
(`exd Q = some (r, o)`) to the elements with an `r`-edge to `o`, and sends
the Skolem function `f` of such a definer (`skf f = some Q`) to `o` on the
new extension of `Q`.  Every clause and fact that meets the condition stays
true, every other name keeps its extension, and afterwards every pinned name
is inside `{o}`, which is DL8.

* **`model_shI`**: a model of the clauses and facts becomes one with every
  pinned name inside its individual.
* **`consistentP_iff`**, **`entailsP_iff`**: the clauses and facts with the
  DL8 semantics of the listed nominals have the consistency and the
  subsumptions (from a name that is not shrunk) of the clauses and
  facts without it.
* **`km_pin_run_consistent`**, **`km_pin_run_entails`**: with `NeOnly`
  (only at-least restrictions), both are read off one run of the engine's
  ground context on `dropNe` of the clauses, which is what `ineqdrop.rs`
  hands the engine when its widened check accepts.
-/

namespace ContextCalculus.CBAlg.NomShrink

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal Ground GroundSRI AtLeastGround

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type}

section Shrink

open Classical

variable (pin : Con → Option Ind) (exd : Con → Option (Rol × Ind)) (skf : F → Option Con)

/-- A term that is the Skolem function of an existential definer. -/
def SkT : OT F → Prop
  | .z _ => False
  | .f f => skf f ≠ none

/-- A ground term over such a Skolem function. -/
def SkG : GT F Ind → Prop
  | .i _ => False
  | .f f _ => skf f ≠ none

/-- The term of an atom, if any. -/
def OA.tm : OA F Con Rol → Option (OT F)
  | .cx _ => none
  | .cn _ t => some t
  | .out _ t => some t
  | .inn _ t => some t

/-- The concept of an atom, if any. -/
def OA.con : OA F Con Rol → Option Con
  | .cx B => some B
  | .cn B _ => some B
  | _ => none

/-- A name that the transformation changes. -/
def Shrunk (B : Con) : Prop := pin B ≠ none ∨ exd B ≠ none

/-- The atom mentions no Skolem term of a definer. -/
def NoSk (a : OA F Con Rol) : Prop := ∀ t, OA.tm a = some t → ¬ SkT skf t

variable (A : List (GA F Con Rol Ind))

/-- A head atom that stays true, for a clause with body `b`. -/
def SafeH (b : List (OA F Con Rol)) (a : OA F Con Rol) : Prop :=
  -- (a) plain: no shrunk name, no Skolem term of a definer
  (NoSk skf a ∧ ∀ B, OA.con a = some B → ¬ Shrunk pin exd B) ∨
  -- (b) a pinned name at `x`, under a body atom pinned to the same individual
  (∃ P o, a = .cx P ∧ pin P = some o ∧ exd P = none ∧ ∃ P', pin P' = some o ∧ .cx P' ∈ b) ∨
  -- (c) an existential definer at `x`, under `N(y) ∧ r(x, y)` with `N` pinned to its individual
  (∃ Q r o, a = .cx Q ∧ exd Q = some (r, o) ∧ pin Q = none ∧
    ∃ N k, pin N = some o ∧ .cn N (.z k) ∈ b ∧ .out r (.z k) ∈ b) ∨
  -- (d) the role atom `r(x, f(x))` of a definer, under `Q(x)`
  (∃ Q r o f, a = .out r (.f f) ∧ skf f = some Q ∧ exd Q = some (r, o) ∧ .cx Q ∈ b) ∨
  -- (e) the nominal atom `N(f(x))` of a definer, under `Q(x)`, with DL7 `N(o)` a fact
  (∃ Q r o f N, a = .cn N (.f f) ∧ skf f = some Q ∧ exd Q = some (r, o) ∧ .cx Q ∈ b ∧
    pin N = some o ∧ exd N = none ∧ GA.c N (.i o) ∈ A)

/-- **The clause condition.** -/
def SafeC (oc : OClauseE F Con Rol) : Prop :=
  (∀ a ∈ oc.body, NoSk skf a) ∧ (∀ q ∈ oc.heq ++ oc.hne, ¬ SkT skf q.1 ∧ ¬ SkT skf q.2) ∧
    ∀ a ∈ oc.head, SafeH pin exd skf A oc.body a

/-- **The fact condition**: no Skolem term of a definer; a shrunk name only
in the fact `P(o)` of a pinned name at its own individual. -/
def SafeF : GA F Con Rol Ind → Prop
  | .c B t => ¬ SkG skf t ∧ (¬ Shrunk pin exd B ∨ ∃ o, pin B = some o ∧ exd B = none ∧ t = .i o)
  | .r _ s t => ¬ SkG skf s ∧ ¬ SkG skf t

variable {D : Type} (J : Interp F Con Rol D) (ind : Ind → D)

/-- The new extension of a name. -/
def conc' (B : Con) (d : D) : Prop :=
  J.conc B d ∧ (∀ o, pin B = some o → d = ind o) ∧ (∀ r o, exd B = some (r, o) → J.role r d (ind o))

/-- **The shrunk interpretation.** -/
noncomputable def shI : Interp F Con Rol D :=
  ⟨conc' pin exd J ind, J.role, fun f d =>
    match skf f with
    | some Q => match exd Q with
      | some (_, o) => if conc' pin exd J ind Q d then ind o else J.fn f d
      | none => J.fn f d
    | none => J.fn f d⟩

/-- The DL8 semantics of the pinned names. -/
def PinOK : Prop := ∀ B o, pin B = some o → ∀ d, J.conc B d → d = ind o

variable {pin exd skf J ind}

theorem evalO_shI {t : OT F} (h : ¬ SkT skf t) (d : D) (e : ℕ → D) :
    evalO (shI pin exd skf J ind) d e t = evalO J d e t := by
  cases t with
  | z j => rfl
  | f f =>
    have hf : skf f = none := by simpa [SkT] using h
    show (match skf f with
      | some Q => match exd Q with
        | some (_, o) => if conc' pin exd J ind Q d then ind o else J.fn f d
        | none => J.fn f d
      | none => J.fn f d) = J.fn f d
    rw [hf]

theorem evG_shI {t : GT F Ind} (h : ¬ SkG skf t) :
    evG (shI pin exd skf J ind) ind t = evG J ind t := by
  cases t with
  | i o => rfl
  | f f o =>
    have hf : skf f = none := by simpa [SkG] using h
    show (match skf f with
      | some Q => match exd Q with
        | some (_, o') => if conc' pin exd J ind Q (ind o) then ind o' else J.fn f (ind o)
        | none => J.fn f (ind o)
      | none => J.fn f (ind o)) = J.fn f (ind o)
    rw [hf]

theorem conc'_le {B : Con} {d : D} (h : conc' pin exd J ind B d) : J.conc B d := h.1

theorem conc'_of_not {B : Con} (hB : ¬ Shrunk pin exd B) {d : D} (h : J.conc B d) :
    conc' pin exd J ind B d := by
  simp only [Shrunk, not_or, ne_eq, not_not] at hB
  exact ⟨h, ⟨fun o ho => (by rw [hB.1] at ho; cases ho), fun r o ho => (by rw [hB.2] at ho; cases ho)⟩⟩

theorem body_shI {a : OA F Con Rol} (ha : NoSk skf a) {d : D} {e : ℕ → D}
    (h : holdsO (shI pin exd skf J ind) d e a) : holdsO J d e a := by
  cases a with
  | cx B => exact conc'_le h
  | cn B t =>
    have ht := ha t rfl
    show J.conc B (evalO J d e t)
    rw [← evalO_shI ht d e]; exact conc'_le h
  | out R t =>
    have ht := ha t rfl
    show J.role R d (evalO J d e t)
    rw [← evalO_shI ht d e]; exact h
  | inn R t =>
    have ht := ha t rfl
    show J.role R (evalO J d e t) d
    rw [← evalO_shI ht d e]; exact h

theorem plain_shI {a : OA F Con Rol} (ha : NoSk skf a)
    (hc : ∀ B, OA.con a = some B → ¬ Shrunk pin exd B) {d : D} {e : ℕ → D}
    (h : holdsO J d e a) : holdsO (shI pin exd skf J ind) d e a := by
  cases a with
  | cx B => exact conc'_of_not (hc B rfl) h
  | cn B t =>
    show conc' pin exd J ind B (evalO (shI pin exd skf J ind) d e t)
    rw [evalO_shI (ha t rfl) d e]; exact conc'_of_not (hc B rfl) h
  | out R t =>
    show J.role R d (evalO (shI pin exd skf J ind) d e t)
    rw [evalO_shI (ha t rfl) d e]; exact h
  | inn R t =>
    show J.role R (evalO (shI pin exd skf J ind) d e t) d
    rw [evalO_shI (ha t rfl) d e]; exact h

theorem fn_shI {f : F} {Q : Con} {r : Rol} {o : Ind} (hf : skf f = some Q) (hQ : exd Q = some (r, o))
    {d : D} (h : conc' pin exd J ind Q d) : (shI pin exd skf J ind).fn f d = ind o := by
  show (match skf f with
      | some Q => match exd Q with
        | some (_, o) => if conc' pin exd J ind Q d then ind o else J.fn f d
        | none => J.fn f d
      | none => J.fn f d) = ind o
  rw [hf]
  simp only [hQ, if_pos h]

/-- **Every safe clause stays true.** -/
theorem clause_shI {oc : OClauseE F Con Rol} {A : List (GA F Con Rol Ind)}
    (hs : SafeC pin exd skf A oc) (hA : ∀ a ∈ A, holdsG J ind a) (hJ : ModelE J [oc]) :
    ModelE (shI pin exd skf J ind) [oc] := by
  intro oc' hoc' d e hb
  simp only [List.mem_singleton] at hoc'; subst hoc'
  have hbJ : ∀ a ∈ oc'.body, holdsO J d e a := fun a ha => body_shI (hs.1 a ha) (hb a ha)
  rcases hJ oc' (List.mem_singleton_self _) d e hbJ with ⟨a, ha, hh⟩ | ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
  · left
    refine ⟨a, ha, ?_⟩
    rcases hs.2.2 a ha with ⟨hn, hc⟩ | ⟨P, o, rfl, hp, hx, P', hp', hb'⟩ |
      ⟨Q, r, o, rfl, hQ, hpQ, N, k, hN, hbN, hbr⟩ | ⟨Q, r, o, f, rfl, hf, hQ, hbQ⟩ |
      ⟨Q, r, o, f, N, rfl, hf, hQ, hbQ, hN, hxN, h7⟩
    · exact plain_shI hn hc hh
    · have hd : d = ind o := (hb _ hb').2.1 o hp'
      exact ⟨hh, ⟨fun o' ho' => (by rw [hp] at ho'; cases ho'; exact hd),
        fun r o' ho' => (by rw [hx] at ho'; cases ho')⟩⟩
    · have h1 := hb _ hbN
      have h2 : J.role r d (e k) := hb _ hbr
      have hk : e k = ind o := h1.2.1 o hN
      refine ⟨hh, ⟨fun o' ho' => (by rw [hpQ] at ho'; cases ho'), fun r' o' ho' => ?_⟩⟩
      rw [hQ] at ho'
      obtain ⟨⟩ := ho'
      rw [← hk]; exact h2
    · have hq := hb _ hbQ
      show J.role r d ((shI pin exd skf J ind).fn f d)
      rw [fn_shI hf hQ hq]
      exact hq.2.2 r o hQ
    · have hq := hb _ hbQ
      show conc' pin exd J ind N ((shI pin exd skf J ind).fn f d)
      rw [fn_shI hf hQ hq]
      exact ⟨hA _ h7, ⟨fun o' ho' => (by rw [hN] at ho'; cases ho'; rfl),
        fun r' o' ho' => (by rw [hxN] at ho'; cases ho')⟩⟩
  · right; left
    have hn := hs.2.1 q (List.mem_append_left _ hq)
    exact ⟨q, hq, by rw [evalO_shI hn.1, evalO_shI hn.2]; exact hh⟩
  · right; right
    have hn := hs.2.1 q (List.mem_append_right _ hq)
    exact ⟨q, hq, by rw [evalO_shI hn.1, evalO_shI hn.2]; exact hh⟩

theorem fact_shI {a : GA F Con Rol Ind} (hs : SafeF pin exd skf a) (h : holdsG J ind a) :
    holdsG (shI pin exd skf J ind) ind a := by
  cases a with
  | c B t =>
    show conc' pin exd J ind B (evG (shI pin exd skf J ind) ind t)
    rw [evG_shI hs.1]
    rcases hs.2 with hB | ⟨o, hp, hx, rfl⟩
    · exact conc'_of_not hB h
    · exact ⟨h, ⟨fun o' ho' => (by rw [hp] at ho'; cases ho'; rfl),
        fun r o' ho' => (by rw [hx] at ho'; cases ho')⟩⟩
  | r R s t =>
    show J.role R (evG (shI pin exd skf J ind) ind s) (evG (shI pin exd skf J ind) ind t)
    rw [evG_shI hs.1, evG_shI hs.2]; exact h

/-- **The shrunk interpretation is a model with DL8 for every pinned name.** -/
theorem model_shI {S : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)}
    (hS : ∀ oc ∈ S, SafeC pin exd skf A oc) (hF : ∀ a ∈ A, SafeF pin exd skf a)
    (hJ : ModelAE J ind S A) :
    ModelAE (shI pin exd skf J ind) ind S A ∧ PinOK pin (shI pin exd skf J ind) ind := by
  refine ⟨⟨fun oc hoc => ?_, fun a ha => fact_shI (hF a ha) (hJ.2 a ha)⟩,
    fun B o hp d h => h.2.1 o hp⟩
  exact clause_shI (hS oc hoc) hJ.2 (fun oc' h' => by
    simp only [List.mem_singleton] at h'; subst h'; exact hJ.1 _ hoc) oc (List.mem_singleton_self _)

end Shrink

/-! ## Consistency and subsumption with DL8 -/

section Answers

variable {pin : Con → Option Ind} {exd : Con → Option (Rol × Ind)} {skf : F → Option Con}

/-- KM's DL8 semantics for the listed nominals `(N, o)`. -/
def Dl8OK {D : Type} (noms : List (Con × Ind)) (J : Interp F Con Rol D) (ind : Ind → D) : Prop :=
  ∀ p ∈ noms, ∀ d, J.conc p.1 d → d = ind p.2

def ConsistentP (noms : List (Con × Ind)) (S : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) :
    Prop :=
  ∃ (D : Type) (J : Interp F Con Rol D) (ind : Ind → D), ModelAE J ind S A ∧ Dl8OK noms J ind

def EntailsP (noms : List (Con × Ind)) (S : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind))
    (B C : Con) : Prop :=
  ∀ (D : Type) (J : Interp F Con Rol D) (ind : Ind → D), ModelAE J ind S A → Dl8OK noms J ind →
    ∀ d, J.conc B d → J.conc C d

variable {noms : List (Con × Ind)} {S : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)}

theorem dl8_of_pin {D : Type} {J : Interp F Con Rol D} {ind : Ind → D}
    (hn : ∀ p ∈ noms, pin p.1 = some p.2) (h : PinOK pin J ind) : Dl8OK noms J ind :=
  fun p hp d hd => h p.1 p.2 (hn p hp) d hd

/-- **Consistency does not change when DL8 is left out.** -/
theorem consistentP_iff (hn : ∀ p ∈ noms, pin p.1 = some p.2)
    (hS : ∀ oc ∈ S, SafeC pin exd skf A oc) (hF : ∀ a ∈ A, SafeF pin exd skf a) :
    ConsistentP noms S A ↔ ConsistentAE S A := by
  constructor
  · rintro ⟨D, J, ind, hJ, -⟩
    exact ⟨D, J, ind, hJ⟩
  · rintro ⟨D, J, ind, hJ⟩
    obtain ⟨h1, h2⟩ := model_shI (exd := exd) hS hF hJ
    exact ⟨D, _, ind, h1, dl8_of_pin hn h2⟩

/-- **No subsumption `B ⊑ C` with `B` not shrunk changes.** -/
theorem entailsP_iff (hn : ∀ p ∈ noms, pin p.1 = some p.2)
    (hS : ∀ oc ∈ S, SafeC pin exd skf A oc) (hF : ∀ a ∈ A, SafeF pin exd skf a) {B C : Con}
    (hB : ¬ Shrunk pin exd B) :
    EntailsP noms S A B C ↔ EntailsAE S A B C := by
  constructor
  · intro h D J ind hJ d hd
    obtain ⟨h1, h2⟩ := model_shI (exd := exd) hS hF hJ
    exact conc'_le (h D _ ind h1 (dl8_of_pin hn h2) d (conc'_of_not hB hd))
  · intro h D J ind hJ _ d hd
    exact h D J ind hJ d hd

end Answers

/-! ## The engine's run -/

section Run

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind] [Fintype Ind]
variable {pin : Con → Option Ind} {exd : Con → Option (Rol × Ind)} {skf : F → Option Con}
  {noms : List (Con × Ind)} {S : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)}
  {E : Finset Con}
  {fr : FinOf (symsF (dropNe S)) → ℕ} {rr : FinOf (symsRG (dropNe S) A) → ℕ}
  {bwd fwd : FinOf (symsRG (dropNe S) A) → Bool}
  {ordG : GA (FinOf (symsF (dropNe S))) (FinOf (symsCG (dropNe S) A E)) (FinOf (symsRG (dropNe S) A)) Ind →
    GA (FinOf (symsF (dropNe S))) (FinOf (symsCG (dropNe S) A E)) (FinOf (symsRG (dropNe S) A)) Ind → Prop}

/-- **Consistency with DL8, end to end.**  KM's clauses `S` without DL8
(and with the inequation clauses of at-least restrictions, `NeOnly`), the
ground facts `A` (DL7 among them), and the DL8 semantics of the nominals
`noms`: when every clause and fact is safe for some shrink data, the
ontology is consistent iff the saturated ground context of the engine's run
on `dropNe S` and `A` does not hold the empty clause. -/
theorem km_pin_run_consistent (hN : NeOnly S) (hg : ∀ oc ∈ S, GuardedE oc) (hi : ∀ a ∈ A, IndAtom a)
    (hn : ∀ p ∈ noms, pin p.1 = some p.2)
    (hS : ∀ oc ∈ S, SafeC pin exd skf A oc) (hF : ∀ a ∈ A, SafeF pin exd skf a)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    ConsistentP noms S A ↔ PClause.bot ∉ (kmGRun (dropNe S) A E fr rr bwd fwd ordG).1 := by
  rw [consistentP_iff hn hS hF, consistentAE_iff hN,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG (symOK_finAG hi)]
  exact km_ground_consistent_iff (finLG_guarded (dropNe_guarded hg)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind hi) hirr htrans

/-- **Subsumption with DL8, end to end**, for interned names `B`, `C`
(`E`) with `B` not changed by the shrink. -/
theorem km_pin_run_entails (hN : NeOnly S) (hg : ∀ oc ∈ S, GuardedE oc) (hi : ∀ a ∈ A, IndAtom a)
    (hn : ∀ p ∈ noms, pin p.1 = some p.2)
    (hS : ∀ oc ∈ S, SafeC pin exd skf A oc) (hF : ∀ a ∈ A, SafeF pin exd skf a)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) {B C : Con}
    (hB : ¬ Shrunk pin exd B) (hBE : B ∈ E) (hCE : C ∈ E) :
    EntailsP noms S A B C ↔
      (PClause.bot ∈ (kmGRun (dropNe S) A E fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun (dropNe S) A E fr rr bwd fwd ordG).2 (.inl (some (pull _ B))) ∨
        unitC (.cx (pull _ C)) ∈ (kmGRun (dropNe S) A E fr rr bwd fwd ordG).2 (.inl (some (pull _ B)))) := by
  rw [entailsP_iff hn hS hF hB, entailsAE_iff hN,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG (symOK_finAG hi)
      (Finset.mem_union_right _ hBE) (Finset.mem_union_right _ hCE)]
  exact km_ground_entailsA_iff (finLG_guarded (dropNe_guarded hg)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind hi) hirr htrans _ _ (fun _ h => h)

end Run

end ContextCalculus.CBAlg.NomShrink
