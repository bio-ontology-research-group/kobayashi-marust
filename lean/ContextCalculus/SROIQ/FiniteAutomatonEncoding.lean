import ContextCalculus.SROIQ.ChainEncodingWithListing
import Mathlib.Computability.DFA

/-! Chain elimination using exact finite role-word automata.

States are arbitrary finite values, not raw continuation stacks. Each role
has a total deterministic transition function and decidable final states.
Only roles occurring in universal restrictions need an exact language
certificate. Simple counting roles retain exactly their original edges.
No regularity predicate, exploration budget, or finite-model hypothesis is
used in the model transport. -/
namespace ContextCalculus.SROIQ.FiniteAutomaton
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology RoleLe satClause models)
open Proc (RT)

variable {n m : Nat} {State D : Type}

/-- A computable family of deterministic word automata. -/
structure Family (m : Nat) (State : Type) where
  states : List State
  complete : ∀ s, s ∈ states
  start : RT m → State
  step : RT m → State → RT m → State
  final : RT m → State → Bool

def Family.dfa (M : Family m State) (S : RT m) : DFA (RT m) State where
  start := M.start S
  step := M.step S
  accept := {s | M.final S s = true}

abbrev Query (n m : Nat) := Fin n × RT m × Fin n
abbrev Name (n m : Nat) (State : Type) := Fin n ⊕ (Query n m × State)

/-- Explicit state enumeration also gives a finite target concept vocabulary. -/
theorem finite_names (M : Family m State) : Finite (Name n m State) := by
  classical
  letI : Fintype State := Fintype.ofList M.states M.complete
  infer_instance

def universals (O : Ontology (Fin n) (Fin m)) : List (Query n m) :=
  O.filterMap fun | .allRight a R b => some (a,R,b) | _ => none

theorem mem_universals {O : Ontology (Fin n) (Fin m)} {a b : Fin n} {R : RT m} :
    (a,R,b) ∈ universals O ↔ Clause.allRight a R b ∈ O := by
  simp only [universals, List.mem_filterMap]
  constructor
  · rintro ⟨cl,hcl,he⟩
    cases cl <;> simp at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact hcl
  · intro h; exact ⟨_,h,rfl⟩

/-- Exact language recognition is required only where the encoding uses it. -/
def Exact (O : Ontology (Fin n) (Fin m)) (M : Family m State) : Prop :=
  ∀ q ∈ universals O, ∀ w, w ∈ (M.dfa q.2.1).accepts ↔ Gen O w q.2.1

def SimpleCounts (O : Ontology (Fin n) (Fin m)) : Prop :=
  ∀ a k R b, (Clause.atLeast a k R b ∈ O ∨ Clause.atMost a k R b ∈ O) → SimpleC O R

def lift : Clause (Fin n) (Fin m) → Option (Clause (Name n m State) (Fin m))
  | .gci body head => some (.gci (body.map Sum.inl) (head.map Sum.inl))
  | .exRight a R b => some (.exRight (.inl a) R (.inl b))
  | .allRight a R b => some (.allRight (.inl a) R (.inl b))
  | .atLeast a k R b => some (.atLeast (.inl a) k R (.inl b))
  | .atMost a k R b => some (.atMost (.inl a) k R (.inl b))
  | .chain body S => if body.length = 1 then some (.chain body S) else none

section Encoding

def stateClauses (M : Family m State) (q : Query n m) (s : State) :
    List (Clause (Name n m State) (Fin m)) :=
  (if M.final q.2.1 s then [.gci [.inr (q,s)] [.inl q.2.2]] else []) ++
    (Proc.allRT m).map fun R => .allRight (.inr (q,s)) R (.inr (q,M.step q.2.1 s R))

def queryClauses (M : Family m State) (q : Query n m) :
    List (Clause (Name n m State) (Fin m)) :=
  .gci [.inl q.1] [.inr (q,M.start q.2.1)] ::
    M.states.flatMap (stateClauses M q)

def encode (O : Ontology (Fin n) (Fin m)) (M : Family m State) :
    Ontology (Name n m State) (Fin m) :=
  O.filterMap lift ++ (universals O).flatMap (queryClauses M)

variable {O : Ontology (Fin n) (Fin m)} {M : Family m State}

theorem mem_lift {cl : Clause (Fin n) (Fin m)} {cl' : Clause (Name n m State) (Fin m)}
    (h : cl ∈ O) (hl : lift cl = some cl') : cl' ∈ encode O M :=
  List.mem_append_left _ (List.mem_filterMap.2 ⟨cl,h,hl⟩)

theorem mem_query {q : Query n m} (hq : q ∈ universals O)
    {cl : Clause (Name n m State) (Fin m)} (h : cl ∈ queryClauses M q) : cl ∈ encode O M :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨q,hq,h⟩)

theorem mem_initial {q : Query n m} (hq : q ∈ universals O) :
    Clause.gci [.inl q.1] [.inr (q,M.start q.2.1)] ∈ encode O M :=
  mem_query hq (List.mem_cons_self)

theorem mem_final {q : Query n m} (hq : q ∈ universals O) (s : State)
    (hs : M.final q.2.1 s = true) :
    Clause.gci [.inr (q,s)] [.inl q.2.2] ∈ encode O M := by
  apply mem_query hq
  simp only [queryClauses, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨s, M.complete s, by simp [stateClauses, hs]⟩

theorem mem_transition {q : Query n m} (hq : q ∈ universals O) (s : State) (R : RT m) :
    Clause.allRight (.inr (q,s)) R (.inr (q,M.step q.2.1 s R)) ∈ encode O M := by
  apply mem_query hq
  simp only [queryClauses, List.mem_cons, List.mem_flatMap]
  refine Or.inr ⟨s, M.complete s, List.mem_append_right _ ?_⟩
  exact List.mem_map.2 ⟨R,Proc.mem_allRT R,rfl⟩

theorem encode_isALCHIQ (O : Ontology (Fin n) (Fin m)) (M : Family m State) :
    SRIQ.IsALCHIQ (encode O M) := by
  intro body S h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨cl,_,hc⟩ := List.mem_filterMap.1 h
    cases cl <;> simp only [lift, Option.some.injEq, reduceCtorEq] at hc
    split_ifs at hc with hl
    · cases hc; exact hl
  · obtain ⟨q,_,hc⟩ := List.mem_flatMap.1 h
    simp only [queryClauses, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap] at hc
    obtain ⟨s,_,hc⟩ := hc
    simp only [stateClauses, List.mem_append, List.mem_map] at hc
    rcases hc with hc | ⟨R,_,hc⟩
    · split_ifs at hc <;> simp at hc
    · cases hc

end Encoding

/-- The meaning of a fresh name is the residual language of its automaton state. -/
def sem (M : Family m State) (I : Interp D (Fin n) (Fin m))
    (q : Query n m) (s : State) (x : D) : Prop :=
  ∀ w y, M.final q.2.1 ((M.dfa q.2.1).evalFrom s w) = true →
    I.path w x y → I.c q.2.2 y

def up (M : Family m State) (I : Interp D (Fin n) (Fin m)) :
    Interp D (Name n m State) (Fin m) where
  c := Sum.elim I.c (fun p => sem M I p.1 p.2)
  r := I.r

theorem up_rt (M : Family m State) (I : Interp D (Fin n) (Fin m)) (R : RT m) :
    (up M I).rt R = I.rt R := by cases R <;> rfl

theorem up_path (M : Family m State) (I : Interp D (Fin n) (Fin m)) :
    ∀ w x y, (up M I).path w x y ↔ I.path w x y
  | [], _, _ => Iff.rfl
  | R::w,x,y => by simp only [Interp.path, up_rt, up_path M I w]

section ModelUp
variable {O : Ontology (Fin n) (Fin m)} {M : Family m State}

theorem models_up (hExact : Exact O M) {I : Interp D (Fin n) (Fin m)} (hI : models I O) :
    models (up M I) (encode O M) := by
  intro cl hcl
  rcases List.mem_append.1 hcl with h | h
  · obtain ⟨cl0,h0,hl⟩ := List.mem_filterMap.1 h
    have hs := hI _ h0
    cases cl0 with
    | gci body head =>
      simp only [lift,Option.some.injEq] at hl; subst hl
      intro x hx
      obtain ⟨b,hb,hbx⟩ := hs x (fun a ha => hx _ (List.mem_map_of_mem ha))
      exact ⟨_,List.mem_map_of_mem hb,hbx⟩
    | exRight a R b =>
      simp only [lift,Option.some.injEq] at hl; subst hl
      intro x hx
      obtain ⟨y,hxy,hy⟩ := hs x hx
      exact ⟨y,by rw [up_rt]; exact hxy,hy⟩
    | allRight a R b =>
      simp only [lift,Option.some.injEq] at hl; subst hl
      intro x hx y hxy
      exact hs x hx y (by rwa [up_rt] at hxy)
    | atLeast a k R b =>
      simp only [lift,Option.some.injEq] at hl; subst hl
      exact ((SRIQ.Proc.satClause_count_congr (I := I) (J := up M I)
        (fun x y => by rw [up_rt]) (fun _ => Iff.rfl) (fun _ => Iff.rfl) k).1).1 hs
    | atMost a k R b =>
      simp only [lift,Option.some.injEq] at hl; subst hl
      exact ((SRIQ.Proc.satClause_count_congr (I := I) (J := up M I)
        (fun x y => by rw [up_rt]) (fun _ => Iff.rfl) (fun _ => Iff.rfl) k).2).1 hs
    | chain body S =>
      simp only [lift] at hl
      split_ifs at hl
      simp only [Option.some.injEq] at hl; subst hl
      intro x y hxy
      rw [up_path] at hxy
      rw [up_rt]
      exact hs x y hxy
  · obtain ⟨q,hq,h⟩ := List.mem_flatMap.1 h
    simp only [queryClauses,List.mem_cons,List.mem_flatMap] at h
    rcases h with rfl | ⟨s,_,h⟩
    · intro x hx
      refine ⟨_,List.mem_singleton_self _,?_⟩
      intro w y hw hp
      have hg := (hExact q hq w).1 hw
      exact hI _ (mem_universals.1 hq) x (hx _ (List.mem_singleton_self _)) y
        (gen_sound hI hg x y hp)
    · simp only [stateClauses,List.mem_append,List.mem_map] at h
      rcases h with h | ⟨R,_,rfl⟩
      · split_ifs at h with hs
        swap
        · simp at h
        simp only [List.mem_singleton] at h; subst h
        intro x hx
        refine ⟨_,List.mem_singleton_self _,?_⟩
        exact hx _ (List.mem_singleton_self _) [] x hs rfl
      · intro x hx y hxy w z hw hp
        exact hx (R::w) z hw ⟨y,hxy,hp⟩
end ModelUp

/-- Generated-word closure of the role relations, with old names unchanged. -/
def down (O : Ontology (Fin n) (Fin m)) (J : Interp D (Name n m State) (Fin m)) :
    Interp D (Fin n) (Fin m) where
  c := fun a => J.c (.inl a)
  r := fun r x y => ∃ w, Gen O w (.pos r) ∧ J.path w x y

theorem down_rt (O : Ontology (Fin n) (Fin m)) (J : Interp D (Name n m State) (Fin m))
    (R : RT m) (x y : D) :
    (down O J).rt R x y ↔ ∃ w, Gen O w R ∧ J.path w x y := by
  cases R with
  | pos r => rfl
  | inv r =>
    show (∃ w,Gen O w (.pos r) ∧ J.path w y x) ↔ _
    constructor
    · rintro ⟨w,hg,hp⟩
      exact ⟨flipW w,gen_flip.1 hg,(path_flipW J w x y).2 hp⟩
    · rintro ⟨w,hg,hp⟩
      refine ⟨flipW w,?_,(path_flipW J w y x).2 (by simpa using hp)⟩
      simpa using gen_flip.1 hg

theorem down_path (O : Ontology (Fin n) (Fin m)) (J : Interp D (Name n m State) (Fin m)) :
    ∀ body x y, (down O J).path body x y → ∃ w, GenSeq O w body ∧ J.path w x y
  | [],x,y,h => ⟨[],genSeq_nil,h⟩
  | R::body,x,y,⟨z,hxz,hzy⟩ => by
    obtain ⟨u,hu,hpu⟩ := (down_rt O J R x z).1 hxz
    obtain ⟨v,hv,hpv⟩ := down_path O J body z y hzy
    exact ⟨u++v,genSeq_cons hu hv,(path_append J u v x y).2 ⟨z,hpu,hpv⟩⟩

section ModelDown
variable {O : Ontology (Fin n) (Fin m)} {M : Family m State}
variable {J : Interp D (Name n m State) (Fin m)}

theorem roleLe_encode {R S : RT m} (h : RoleLe O R S) : RoleLe (encode O M) R S := by
  refine Relation.ReflTransGen.mono (fun U V hst => ?_) h
  rcases hst with h1 | h1
  · exact Or.inl (SRIQ.mem_sriPart.2 (mem_lift (SRIQ.mem_sriPart.1 h1) (by simp [lift,SRIQ.ofSRI])))
  · exact Or.inr (SRIQ.mem_sriPart.2 (mem_lift (SRIQ.mem_sriPart.1 h1) (by simp [lift,SRIQ.ofSRI])))

/-- Exact equality on simple roles, the premise needed by both counting bounds. -/
theorem down_rt_simple (hJ : models J (encode O M)) {R : RT m} (hs : SimpleC O R) (x y : D) :
    (down O J).rt R x y ↔ J.rt R x y := by
  rw [down_rt]
  constructor
  · rintro ⟨w,hg,hp⟩
    obtain ⟨R',rfl,hle⟩ := (gen_simple hs).1 hg
    exact SRIQ.roleLe_sound hJ (roleLe_encode hle) x y ((path_single J R' x y).1 hp)
  · intro h
    exact ⟨[R],gen_self R,(path_single J R x y).2 h⟩

/-- Both lower and upper qualified cardinality restrictions retain their
exact meaning when the role is simple. -/
theorem counting_preserved (hJ : models J (encode O M)) {R : RT m}
    (hs : SimpleC O R) (a b : Fin n) (k : Nat) :
    (satClause (down O J) (.atLeast a k R b) ↔
      satClause J (.atLeast (.inl a) k R (.inl b))) ∧
    (satClause (down O J) (.atMost a k R b) ↔
      satClause J (.atMost (.inl a) k R (.inl b))) :=
  SRIQ.Proc.satClause_count_congr (down_rt_simple hJ hs)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) k

theorem run_path (hJ : models J (encode O M)) {q : Query n m} (hq : q ∈ universals O) :
    ∀ w s x y, J.c (.inr (q,s)) x → J.path w x y →
      J.c (.inr (q,(M.dfa q.2.1).evalFrom s w)) y
  | [],s,x,y,hx,hp => by cases hp; exact hx
  | R::w,s,x,y,hx,⟨z,hxz,hzy⟩ =>
    run_path hJ hq w (M.step q.2.1 s R) z y (hJ _ (mem_transition hq s R) x hx z hxz) hzy

theorem models_down (hExact : Exact O M) (hCount : SimpleCounts O)
    (hJ : models J (encode O M)) : models (down O J) O := by
  intro cl hcl
  cases cl with
  | gci body head =>
    have hs := hJ _ (mem_lift (cl := .gci body head) hcl rfl)
    intro x hx
    obtain ⟨b,hb,hbx⟩ := hs x (fun a ha => by
      obtain ⟨a0,ha0,rfl⟩ := List.mem_map.1 ha
      exact hx a0 ha0)
    obtain ⟨b0,hb0,rfl⟩ := List.mem_map.1 hb
    exact ⟨b0,hb0,hbx⟩
  | exRight a R b =>
    have hs := hJ _ (mem_lift (cl := .exRight a R b) hcl rfl)
    intro x hx
    obtain ⟨y,hxy,hy⟩ := hs x hx
    exact ⟨y,(down_rt O J R x y).2 ⟨[R],gen_self R,(path_single J R x y).2 hxy⟩,hy⟩
  | allRight a R b =>
    intro x hx y hxy
    obtain ⟨w,hg,hp⟩ := (down_rt O J R x y).1 hxy
    have hq : (a,R,b) ∈ universals O := mem_universals.2 hcl
    obtain ⟨_,hi,hstart⟩ := hJ _ (mem_initial hq) x (by simpa using hx)
    simp only [List.mem_singleton] at hi
    subst hi
    have hr := run_path hJ hq w (M.start R) x y hstart hp
    have hfinal : M.final R ((M.dfa R).evalFrom (M.start R) w) = true := (hExact _ hq w).2 hg
    obtain ⟨_,hb,hby⟩ := hJ _ (mem_final hq _ hfinal) y (by simpa using hr)
    simp only [List.mem_singleton] at hb
    subst hb
    exact hby
  | atLeast a k R b =>
    have hs := hJ _ (mem_lift (cl := .atLeast a k R b) hcl rfl)
    exact ((SRIQ.Proc.satClause_count_congr (I := down O J) (J := J)
      (down_rt_simple hJ (hCount a k R b (Or.inl hcl))) (fun _ => Iff.rfl) (fun _ => Iff.rfl) k).1).2 hs
  | atMost a k R b =>
    have hs := hJ _ (mem_lift (cl := .atMost a k R b) hcl rfl)
    exact ((SRIQ.Proc.satClause_count_congr (I := down O J) (J := J)
      (down_rt_simple hJ (hCount a k R b (Or.inr hcl))) (fun _ => Iff.rfl) (fun _ => Iff.rfl) k).2).2 hs
  | chain body R =>
    intro x y hp
    obtain ⟨w,hw,hpw⟩ := down_path O J body x y hp
    exact (down_rt O J R x y).2 ⟨w,gen_chain hcl hw,hpw⟩

/-- Exact satisfiability on the same object domain, including infinite domains. -/
theorem model_exists_iff (hExact : Exact O M) (hCount : SimpleCounts O) :
    (∃ I : Interp D (Fin n) (Fin m), models I O) ↔
      ∃ J : Interp D (Name n m State) (Fin m), models J (encode O M) :=
  ⟨fun ⟨I,hI⟩ => ⟨up M I,models_up hExact hI⟩,
   fun ⟨J,hJ⟩ => ⟨down O J,models_down hExact hCount hJ⟩⟩

theorem encode_correct (hExact : Exact O M) (hCount : SimpleCounts O) (a b : Fin n) :
    SRIQ.EntailsSub O a b ↔ SRIQ.EntailsSub (encode O M) (.inl a) (.inl b) := by
  constructor
  · intro hO D _ J hJ x hx
    exact hO D (down O J) (models_down hExact hCount hJ) x hx
  · intro hE D _ I hI x hx
    exact hE D (up M I) (models_up hExact hI) x hx
end ModelDown
end ContextCalculus.SROIQ.FiniteAutomaton
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.encode_isALCHIQ
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.models_up
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.down_rt_simple
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.models_down
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.model_exists_iff
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.encode_correct

#print axioms ContextCalculus.SROIQ.FiniteAutomaton.finite_names
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.counting_preserved
