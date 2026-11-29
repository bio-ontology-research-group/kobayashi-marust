import ContextCalculus.DataValueSingletonElision

/-!
# Local value singletons (`docs/CB-ALGORITHM-PROOF.md` section 4.51)

KM's frontend writes the value singleton clause `v(y₁) ∧ v(y₂) → y₁ ≈ y₂`
for a value `v` it cannot elide (`DataValueSingletonElision`): when some
construct forces two data successors of one element apart (a positive
`≥ n`, a negative `≤ n`, `DisjointDataProperties`). That clause is not
guarded (no role atom joins `y₁`, `y₂` to `x`), so the CB route cannot use
it (`CBAlg.DataSingRoute.singCl_declined`).

For a value whose relations are all decided (`fullyDecided`) and without
keys or rules, the clause can be replaced by the guarded *local*
singletons `u(x,y₁) ∧ w(x,y₂) ∧ v(y₁) ∧ v(y₂) → y₁ ≈ y₂` for every pair of
data roles `u`, `w` (`datatypes::SingletonMode::Local`): two data successors
of one element that carry the value are equal. Nodes of different elements
need not be merged, because every node carrying a decided value is read as
that value anyway, and the reading only has to be injective on the
successors of each element.

* `AtLeast.image_inj`: an injective image keeps `n` distinct elements.
* **`eval_reading_iff`**: if the reading `ρ` respects the labels of every
  data successor and is injective on the data successors of each element
  (`LocalInj`), every concept has the same extension in the clause model
  and in its reading; so **`reading_models_local`**: the reading is a model
  of every axiom list the clause model satisfies, with no gate.
* **`decidedReading_localInj`**: the reading `ρ⁻` of
  `DataValueSingletonElision` is `LocalInj` when the clause model satisfies
  the local singletons of the fully decided values (`LocalSingletons`) and
  the undecided successors of one element are read apart (`UndecidedInj`,
  the obligation of the datatype abstraction, as `UndecidedRealizable`).
* **`local_singleton_sound`**, **`real_model_local`**,
  **`local_consistency_iff`**, **`local_subsumption_iff`**: the two
  directions and the consequences, for every axiom list of the language
  (counting, disjoint data properties, data assertions included).
* Non-vacuity: `nv_gate_fails` (the elision gate is closed on the example),
  `nv_local_needed` (without the local singletons a clause model has `A`
  nonempty), `nv_local_unsat` (with them `A` is empty in every clause model,
  so `A` is unsatisfiable in every real model by the theorem), `nv_hyps`
  (a clause model meeting every hypothesis exists).
-/

namespace ContextCalculus.DataSingLocal

open ContextCalculus.TwoSortedDL ContextCalculus.DataValueSingletonElision

variable {Cls OR DR Ind DN Obj N Val : Type}

/-- An image along a map that is injective on `P` keeps `n` distinct
elements. -/
theorem AtLeast.image_inj {α β : Type} {n : Nat} (g : α → β) {P : α → Prop} {Q : β → Prop}
    (hinj : ∀ a b, P a → P b → g a = g b → a = b) (hpq : ∀ a, P a → Q (g a)) :
    AtLeast n P → AtLeast n Q := by
  rintro ⟨f, inj, hp⟩
  exact ⟨g ∘ f, fun i j h => inj i j (hinj _ _ (hp i) (hp j) h), fun i => hpq _ (hp i)⟩

/-- `ρ` is injective on the data successors of each element. -/
def LocalInj (J : Interp Cls OR DR Ind DN Obj N) (ρ : N → Val) : Prop :=
  ∀ u w x n₁ n₂, J.drole u x n₁ → J.drole w x n₂ → ρ n₁ = ρ n₂ → n₁ = n₂

section Transfer
variable (J : Interp Cls OR DR Ind DN Obj N) (ρ : N → Val) (den : DN → Val → Prop)

theorem dcount_iff (hr : Respects J ρ den) (hi : LocalInj J ρ) (u : DR) (R : DRange DN) (x : Obj)
    (k : Nat) :
    AtLeast k (fun n => J.drole u x n ∧ evalR J R n) ↔
      AtLeast k (fun y => (reading J ρ den).drole u x y ∧ evalR (reading J ρ den) R y) := by
  constructor
  · exact AtLeast.image_inj ρ (fun a b ha hb h => hi u u x a b ha.1 hb.1 h)
      (fun a ha => ⟨⟨a, ha.1, rfl⟩, (evalR_reading J ρ den hr ha.1 R).1 ha.2⟩)
  · exact AtLeast.of_image ρ (dsucc_reading J ρ den hr u R x)

/-- **Concepts keep their extension in the reading**, without any gate,
when `ρ` respects labels and is injective at each element. -/
theorem eval_reading_iff (hr : Respects J ρ den) (hi : LocalInj J ρ) :
    ∀ (C : Concept Cls OR DR Ind DN) (x : Obj), eval J C x ↔ eval (reading J ρ den) C x := by
  intro C
  induction C with
  | top => exact fun _ => Iff.rfl
  | bot => exact fun _ => Iff.rfl
  | atom a => exact fun _ => Iff.rfl
  | nominal i => exact fun _ => Iff.rfl
  | oself r => exact fun _ => Iff.rfl
  | not c ih => exact fun x => not_congr (ih x)
  | and c d ihc ihd => exact fun x => and_congr (ihc x) (ihd x)
  | or c d ihc ihd => exact fun x => or_congr (ihc x) (ihd x)
  | oex r c ih => exact fun x => exists_congr fun y => and_congr Iff.rfl (ih y)
  | oall r c ih => exact fun x => forall_congr' fun y => imp_congr Iff.rfl (ih y)
  | oge n r c ih =>
    exact fun x => ⟨AtLeast.mono (fun y h => ⟨h.1, (ih y).1 h.2⟩),
      AtLeast.mono (fun y h => ⟨h.1, (ih y).2 h.2⟩)⟩
  | ole n r c ih =>
    exact fun x => not_congr ⟨AtLeast.mono (fun y h => ⟨h.1, (ih y).1 h.2⟩),
      AtLeast.mono (fun y h => ⟨h.1, (ih y).2 h.2⟩)⟩
  | dex u R =>
    intro x
    constructor
    · rintro ⟨n, hn, hR⟩
      exact ⟨ρ n, ⟨n, hn, rfl⟩, (evalR_reading J ρ den hr hn R).1 hR⟩
    · rintro ⟨y, hy, hR⟩
      obtain ⟨n, ⟨hn, hRn⟩, _⟩ := dsucc_reading J ρ den hr u R x y ⟨hy, hR⟩
      exact ⟨n, hn, hRn⟩
  | dall u R =>
    intro x
    constructor
    · rintro h y ⟨n, hn, rfl⟩
      exact (evalR_reading J ρ den hr hn R).1 (h n hn)
    · intro h n hn
      exact (evalR_reading J ρ den hr hn R).2 (h (ρ n) ⟨n, hn, rfl⟩)
  | dge n u R => exact fun x => dcount_iff J ρ den hr hi u R x n
  | dle n u R => exact fun x => not_congr (dcount_iff J ρ den hr hi u R x (n + 1))

theorem sat_reading (hr : Respects J ρ den) (hi : LocalInj J ρ) (ax : Axiom Cls OR DR Ind DN) :
    sat J ax → sat (reading J ρ den) ax := by
  cases ax with
  | sub c d =>
    intro h x hc
    exact (eval_reading_iff J ρ den hr hi d x).1 (h x ((eval_reading_iff J ρ den hr hi c x).2 hc))
  | cassert c a => exact (eval_reading_iff J ρ den hr hi c _).1
  | oassert r a b => exact id
  | dassert u a v =>
    rintro ⟨n, hn, hv⟩
    exact ⟨ρ n, ⟨n, hn, rfl⟩, (hr u _ n hn v).1 hv⟩
  | osub r s => exact id
  | dsub u w =>
    rintro h x y ⟨n, hn, hy⟩
    exact ⟨n, h x n hn, hy⟩
  | ddisj u w =>
    rintro h x y ⟨n₁, h₁, e₁⟩ ⟨n₂, h₂, e₂⟩
    have := hi u w x n₁ n₂ h₁ h₂ (e₁.trans e₂.symm)
    subst this
    exact h x n₁ h₁ h₂
  | same a b => exact id
  | diff a b => exact id

/-- **The reading is a model, with no gate.** -/
theorem reading_models_local (O : List (Axiom Cls OR DR Ind DN)) (hJ : Models J O)
    (hr : Respects J ρ den) (hi : LocalInj J ρ) : Models (reading J ρ den) O :=
  fun ax hax => sat_reading J ρ den hr hi ax (hJ ax hax)

end Transfer

/-! ## Local singletons of the decided values -/

/-- The local singleton clauses `u(x,y₁) ∧ w(x,y₂) ∧ v(y₁) ∧ v(y₂) → y₁ ≈ y₂`
for the values in `keep` and every pair of data roles. -/
def LocalSingletons (J : Interp Cls OR DR Ind DN Obj N) (keep : DN → Prop) : Prop :=
  ∀ v, keep v → ∀ u w x n₁ n₂, J.drole u x n₁ → J.drole w x n₂ → J.dcon v n₁ → J.dcon v n₂ →
    n₁ = n₂

/-- The undecided successors of one element are read apart (with
`UndecidedRealizable`, the obligation of the datatype abstraction on nodes
without a fully decided value). -/
def UndecidedInj [DecidableEq DN] (J : Interp Cls OR DR Ind DN Obj N) (voc : List DN)
    (isValue : DN → Bool) (dec : DN → DN → Option Bool) (ρ₀ : N → Val) : Prop :=
  ∀ u w x n₁ n₂, J.drole u x n₁ → J.drole w x n₂ → Undecided J voc isValue dec n₁ →
    Undecided J voc isValue dec n₂ → ρ₀ n₁ = ρ₀ n₂ → n₁ = n₂

section Decided
variable [DecidableEq DN] (J : Interp Cls OR DR Ind DN Obj N) (den : DN → Val → Prop)
  (voc : List DN) (isValue : DN → Bool) (lit : DN → Val) (dec : DN → DN → Option Bool)
  (ρ₀ : N → Val)

/-- A node that carries a fully decided value `v₁` and is read as the
literal of `v₁` carries every fully decided value with that literal. -/
theorem carries_of_lit (hvoc : ∀ d, d ∈ voc) (hcl : DecisionClauses J dec)
    (hsound : DecisionSound den dec) (hlit : ValuesDenote den isValue lit) {v₁ v₂ : DN} {n : N}
    (h₁ : fullyDecided voc isValue dec v₁ = true) (h₂ : fullyDecided voc isValue dec v₂ = true)
    (hn : J.dcon v₂ n) (he : lit v₁ = lit v₂) : J.dcon v₁ n := by
  have := (decided_node_respects J den voc isValue lit dec hvoc hcl hsound hlit h₂ hn v₁).2
  rw [← he] at this
  exact this (hlit v₁ (fullyDecided_spec hvoc h₁).1)

/-- **The reading `ρ⁻` is injective at each element** under the local
singletons of the fully decided values. -/
theorem decidedReading_localInj (hvoc : ∀ d, d ∈ voc) (hcl : DecisionClauses J dec)
    (hsound : DecisionSound den dec) (hlit : ValuesDenote den isValue lit)
    (hund : UndecidedRealizable J den voc isValue dec ρ₀)
    (hloc : LocalSingletons J (fun v => fullyDecided voc isValue dec v = true))
    (hui : UndecidedInj J voc isValue dec ρ₀) :
    LocalInj J (decidedReading J voc isValue dec lit ρ₀) := by
  intro u w x n₁ n₂ h₁ h₂ he
  unfold decidedReading at he
  split at he <;> split at he
  · next c₁ c₂ =>
    obtain ⟨d₁, k₁⟩ := Classical.choose_spec c₁
    obtain ⟨d₂, k₂⟩ := Classical.choose_spec c₂
    exact hloc _ d₁ u w x n₁ n₂ h₁ h₂ k₁
      (carries_of_lit J den voc isValue lit dec hvoc hcl hsound hlit d₁ d₂ k₂ he)
  · next c₁ c₂ =>
    obtain ⟨d₁, k₁⟩ := Classical.choose_spec c₁
    have hv : J.dcon (Classical.choose c₁) n₂ := by
      refine (hund w x n₂ h₂ c₂ _).2 ?_
      rw [← he]; exact hlit _ (fullyDecided_spec hvoc d₁).1
    exact absurd ⟨_, d₁, hv⟩ c₂
  · next c₁ c₂ =>
    obtain ⟨d₂, k₂⟩ := Classical.choose_spec c₂
    have hv : J.dcon (Classical.choose c₂) n₁ := by
      refine (hund u x n₁ h₁ c₁ _).2 ?_
      rw [he]; exact hlit _ (fullyDecided_spec hvoc d₂).1
    exact absurd ⟨_, d₂, hv⟩ c₁
  · next c₁ c₂ => exact hui u w x n₁ n₂ h₁ h₂ c₁ c₂ he

end Decided

/-! ## The theorem -/

/-- **Local singletons, clause model ⇒ OWL model.** A model of the source
axioms, the decision clauses and the local singletons of the fully decided
values, with undecided successors realizable and read apart, read through
`ρ⁻`, is an OWL model of `O` with the same object part. No gate: `O` may
force data successors apart. -/
theorem local_singleton_sound [DecidableEq DN] (O : List (Axiom Cls OR DR Ind DN))
    (den : DN → Val → Prop) (voc : List DN) (hvoc : ∀ d, d ∈ voc)
    (isValue : DN → Bool) (lit : DN → Val) (dec : DN → DN → Option Bool)
    (hsound : DecisionSound den dec) (hlit : ValuesDenote den isValue lit)
    (J : Interp Cls OR DR Ind DN Obj N) (hJ : Models J O) (hcl : DecisionClauses J dec)
    (hloc : LocalSingletons J (fun v => fullyDecided voc isValue dec v = true))
    (ρ₀ : N → Val) (hund : UndecidedRealizable J den voc isValue dec ρ₀)
    (hui : UndecidedInj J voc isValue dec ρ₀) :
    ∃ I : Interp Cls OR DR Ind DN Obj Val, I.IsReal den ∧ Models I O ∧ SameObjectPart I J :=
  ⟨reading J (decidedReading J voc isValue dec lit ρ₀) den, rfl,
    reading_models_local J _ den O hJ
      (decidedReading_respects J den voc isValue lit dec ρ₀ hvoc hcl hsound hlit hund)
      (decidedReading_localInj J den voc isValue lit dec ρ₀ hvoc hcl hsound hlit hund hloc hui),
    reading_sameObjectPart J _ den⟩

/-- **OWL model ⇒ clause model.** A real model satisfies the decision
clauses and the local singletons of every value; it is its own reading. -/
theorem real_model_local [DecidableEq DN] (O : List (Axiom Cls OR DR Ind DN))
    (den : DN → Val → Prop) (voc : List DN) (isValue : DN → Bool)
    (dec : DN → DN → Option Bool) (hsound : DecisionSound den dec)
    (hsingle : ∀ v, isValue v = true → ∀ y₁ y₂, den v y₁ → den v y₂ → y₁ = y₂)
    (I : Interp Cls OR DR Ind DN Obj Val) (hreal : I.IsReal den) (hI : Models I O) :
    Models I O ∧ DecisionClauses I dec ∧ LocalSingletons I (fun v => isValue v = true) ∧
      UndecidedRealizable I den voc isValue dec id ∧ UndecidedInj I voc isValue dec id := by
  obtain ⟨-, hcl, hs, hund⟩ :=
    real_model_satisfies_clauses O den voc isValue dec hsound hsingle I hreal hI
  exact ⟨hI, hcl, fun v hv _ _ _ n₁ n₂ _ _ h₁ h₂ => hs v hv n₁ n₂ h₁ h₂, hund,
    fun _ _ _ _ _ _ _ _ _ h => h⟩

theorem localSingletons_mono {J : Interp Cls OR DR Ind DN Obj N} {keep keep' : DN → Prop}
    (h : ∀ v, keep' v → keep v) (hs : LocalSingletons J keep) : LocalSingletons J keep' :=
  fun v hv => hs v (h v hv)

/-- **Consistency** with local singletons, for every axiom list. -/
theorem local_consistency_iff [DecidableEq DN] (O : List (Axiom Cls OR DR Ind DN))
    (den : DN → Val → Prop) (voc : List DN) (hvoc : ∀ d, d ∈ voc)
    (isValue : DN → Bool) (lit : DN → Val) (dec : DN → DN → Option Bool)
    (hsound : DecisionSound den dec) (hlit : ValuesDenote den isValue lit)
    (hsingle : ∀ v, isValue v = true → ∀ y₁ y₂, den v y₁ → den v y₂ → y₁ = y₂) :
    (∃ I : Interp Cls OR DR Ind DN Obj Val, I.IsReal den ∧ Models I O) ↔
    (∃ (J : Interp Cls OR DR Ind DN Obj Val) (ρ₀ : Val → Val), Models J O ∧ DecisionClauses J dec ∧
      LocalSingletons J (fun v => fullyDecided voc isValue dec v = true) ∧
      UndecidedRealizable J den voc isValue dec ρ₀ ∧ UndecidedInj J voc isValue dec ρ₀) := by
  constructor
  · rintro ⟨I, hreal, hI⟩
    obtain ⟨-, hcl, hs, hund, hui⟩ :=
      real_model_local O den voc isValue dec hsound hsingle I hreal hI
    exact ⟨I, id, hI, hcl, localSingletons_mono (fun v hv => (fullyDecided_spec hvoc hv).1) hs,
      hund, hui⟩
  · rintro ⟨J, ρ₀, hJ, hcl, hloc, hund, hui⟩
    obtain ⟨I, hreal, hI, _⟩ := local_singleton_sound O den voc hvoc isValue lit dec hsound hlit
      J hJ hcl hloc ρ₀ hund hui
    exact ⟨I, hreal, hI⟩

/-- **Class subsumption** with local singletons, for every axiom list: `A ⊑ B`
holds in every OWL model of `O` iff it holds in every clause model of the
source axioms, the decision clauses and the local singletons of the fully
decided values (undecided successors realizable and read apart). -/
theorem local_subsumption_iff [DecidableEq DN] (O : List (Axiom Cls OR DR Ind DN))
    (den : DN → Val → Prop) (voc : List DN) (hvoc : ∀ d, d ∈ voc)
    (isValue : DN → Bool) (lit : DN → Val) (dec : DN → DN → Option Bool)
    (hsound : DecisionSound den dec) (hlit : ValuesDenote den isValue lit)
    (hsingle : ∀ v, isValue v = true → ∀ y₁ y₂, den v y₁ → den v y₂ → y₁ = y₂) (A B : Cls) :
    (∀ I : Interp Cls OR DR Ind DN Obj Val, I.IsReal den → Models I O → ∀ x, I.cls A x → I.cls B x) ↔
    (∀ (N : Type) (J : Interp Cls OR DR Ind DN Obj N) (ρ₀ : N → Val), Models J O →
      DecisionClauses J dec → LocalSingletons J (fun v => fullyDecided voc isValue dec v = true) →
      UndecidedRealizable J den voc isValue dec ρ₀ → UndecidedInj J voc isValue dec ρ₀ →
      ∀ x, J.cls A x → J.cls B x) := by
  constructor
  · intro h N J ρ₀ hJ hcl hloc hund hui x hA
    obtain ⟨I, hreal, hI, hsame⟩ := local_singleton_sound O den voc hvoc isValue lit dec hsound hlit
      J hJ hcl hloc ρ₀ hund hui
    have hc : I.cls = J.cls := hsame.1
    have := h I hreal hI x (by rw [hc]; exact hA)
    rw [hc] at this
    exact this
  · intro h I hreal hI x hA
    obtain ⟨-, hcl, hs, hund, hui⟩ :=
      real_model_local O den voc isValue dec hsound hsingle I hreal hI
    exact h Val I id hI hcl (localSingletons_mono (fun v hv => (fullyDecided_spec hvoc hv).1) hs)
      hund hui x hA

/-! ## The fresh probe value of `--data-properties`

`orchestrate::data_properties::extension` adds a fresh literal `v` (of an
unknown datatype, so its relations are not decided) and, for data roles
`p`, `q`, the probe classes `S_p ≡ ∃p.{v}` and `T_pq ≡ S_p ⊓ S_q`. The value
and the probe classes occur nowhere else. For it the local singletons give,
at every query element, the answers of the singleton clause: from a clause
model with the local singletons, the copy model `copyI` (every element other
than the query element `x` gets its own copies of its data successors,
without the label `v`, and loses its probe classes) satisfies the singleton
clause of `v` and keeps everything at `x`. -/

section Fresh
variable (v : DN) (Pr : Cls → Prop)

/-- `C` mentions neither the data name `v` nor a class of `Pr`. -/
def cfree : Concept Cls OR DR Ind DN → Prop
  | .top => True
  | .bot => True
  | .atom a => ¬ Pr a
  | .nominal _ => True
  | .not c => cfree c
  | .and c d => cfree c ∧ cfree d
  | .or c d => cfree c ∧ cfree d
  | .oex _ c => cfree c
  | .oall _ c => cfree c
  | .oge _ _ c => cfree c
  | .ole _ _ c => cfree c
  | .oself _ => True
  | .dex _ R => R ≠ .name v
  | .dall _ R => R ≠ .name v
  | .dge _ _ R => R ≠ .name v
  | .dle _ _ R => R ≠ .name v

/-- An axiom that mentions neither `v` nor a probe class. -/
def afree : Axiom Cls OR DR Ind DN → Prop
  | .sub c d => cfree v Pr c ∧ cfree v Pr d
  | .cassert c _ => cfree v Pr c
  | .dassert _ _ w => w ≠ v
  | _ => True

/-- A probe definition: `S ⊑ ∃p.{v}`, `∃p.{v} ⊑ S`, `T ⊑ S ⊓ S'`,
`S ⊓ S' ⊑ T` for probe classes `S`, `S'`, `T`. -/
inductive ProbeAx : Axiom Cls OR DR Ind DN → Prop
  | someL {S : Cls} {p : DR} : Pr S → ProbeAx (.sub (.atom S) (.dex p (.name v)))
  | someR {S : Cls} {p : DR} : Pr S → ProbeAx (.sub (.dex p (.name v)) (.atom S))
  | pairL {T S S' : Cls} : Pr T → Pr S → Pr S' → ProbeAx (.sub (.atom T) (.and (.atom S) (.atom S')))
  | pairR {T S S' : Cls} : Pr T → Pr S → Pr S' → ProbeAx (.sub (.and (.atom S) (.atom S')) (.atom T))

end Fresh

section Copy
variable (J : Interp Cls OR DR Ind DN Obj N) (v : DN) (Pr : Cls → Prop) (x : Obj)

open Classical in
/-- The copy of the successor `n` of `y`: the original for `y = x`, a fresh
copy otherwise. -/
noncomputable def cp (y : Obj) (n : N) : N ⊕ N := if y = x then .inl n else .inr n

theorem cp_inj {y : Obj} {n₁ n₂ : N} (h : cp x y n₁ = cp x y n₂) : n₁ = n₂ := by
  unfold cp at h; split at h <;> simpa using h

open Classical in
/-- The copy model. -/
noncomputable def copyI : Interp Cls OR DR Ind DN Obj (N ⊕ N) where
  cls c y := J.cls c y ∧ (¬ Pr c ∨ y = x)
  orole := J.orole
  ind := J.ind
  drole u y m := ∃ n, m = cp x y n ∧ J.drole u y n
  dcon d m := match m with
    | .inl n => J.dcon d n ∧ (d = v → ∃ u, J.drole u x n)
    | .inr n => J.dcon d n ∧ d ≠ v

variable {J v Pr x}

theorem copy_dcon {y : Obj} {n : N} {d : DN} (hd : d ≠ v) :
    (copyI J v Pr x).dcon d (cp x y n) ↔ J.dcon d n := by
  unfold cp; split
  · exact ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e hd⟩⟩
  · exact ⟨fun h => h.1, fun h => ⟨h, hd⟩⟩

theorem copy_evalR {y : Obj} {n : N} {R : DRange DN} (hR : R ≠ .name v) :
    evalR (copyI J v Pr x) R (cp x y n) ↔ evalR J R n := by
  cases R with
  | top => exact Iff.rfl
  | name d => exact copy_dcon (fun e => hR (e ▸ rfl))

theorem copy_count {y : Obj} {u : DR} {R : DRange DN} (hR : R ≠ .name v) (k : Nat) :
    AtLeast k (fun m => (copyI J v Pr x).drole u y m ∧ evalR (copyI J v Pr x) R m) ↔
      AtLeast k (fun n => J.drole u y n ∧ evalR J R n) := by
  constructor
  · refine AtLeast.of_image (cp x y) ?_
    rintro m ⟨⟨n, rfl, hn⟩, hm⟩
    exact ⟨n, ⟨hn, (copy_evalR hR).1 hm⟩, rfl⟩
  · exact AtLeast.image_inj (cp x y) (fun a b _ _ h => cp_inj x h)
      (fun n hn => ⟨⟨n, rfl, hn.1⟩, (copy_evalR hR).2 hn.2⟩)

/-- Concepts that mention neither `v` nor a probe class keep their extension
in the copy model, at every element. -/
theorem eval_copy : ∀ (C : Concept Cls OR DR Ind DN), cfree v Pr C → ∀ y,
    eval (copyI J v Pr x) C y ↔ eval J C y := by
  intro C
  induction C with
  | top => exact fun _ _ => Iff.rfl
  | bot => exact fun _ _ => Iff.rfl
  | atom a => exact fun h _ => ⟨fun k => k.1, fun k => ⟨k, .inl h⟩⟩
  | nominal i => exact fun _ _ => Iff.rfl
  | oself r => exact fun _ _ => Iff.rfl
  | not c ih => exact fun h y => not_congr (ih h y)
  | and c d ihc ihd => exact fun h y => and_congr (ihc h.1 y) (ihd h.2 y)
  | or c d ihc ihd => exact fun h y => or_congr (ihc h.1 y) (ihd h.2 y)
  | oex r c ih => exact fun h y => exists_congr fun z => and_congr Iff.rfl (ih h z)
  | oall r c ih => exact fun h y => forall_congr' fun z => imp_congr Iff.rfl (ih h z)
  | oge n r c ih =>
    exact fun h y => ⟨AtLeast.mono (fun z k => ⟨k.1, (ih h z).1 k.2⟩),
      AtLeast.mono (fun z k => ⟨k.1, (ih h z).2 k.2⟩)⟩
  | ole n r c ih =>
    exact fun h y => not_congr ⟨AtLeast.mono (fun z k => ⟨k.1, (ih h z).1 k.2⟩),
      AtLeast.mono (fun z k => ⟨k.1, (ih h z).2 k.2⟩)⟩
  | dex u R =>
    intro h y
    have := copy_count (J := J) (Pr := Pr) (x := x) (y := y) (u := u) h 1
    simpa only [AtLeast.one_iff, eval] using this
  | dall u R =>
    intro h y
    constructor
    · intro k n hn
      exact (copy_evalR h).1 (k _ ⟨n, rfl, hn⟩)
    · rintro k m ⟨n, rfl, hn⟩
      exact (copy_evalR h).2 (k n hn)
  | dge n u R => exact fun h y => copy_count h n
  | dle n u R => exact fun h y => not_congr (copy_count h (n + 1))

theorem sat_copy_free {ax : Axiom Cls OR DR Ind DN} (hax : afree v Pr ax) (h : sat J ax) :
    sat (copyI J v Pr x) ax := by
  cases ax with
  | sub c d => exact fun y k => (eval_copy d hax.2 y).2 (h y ((eval_copy c hax.1 y).1 k))
  | cassert c a => exact (eval_copy c hax _).2 h
  | oassert r a b => exact h
  | dassert u a w =>
    obtain ⟨n, hn, hw⟩ := h
    exact ⟨_, ⟨n, rfl, hn⟩, (copy_dcon hax).2 hw⟩
  | osub r s => exact h
  | dsub u w =>
    rintro y m ⟨n, rfl, hn⟩
    exact ⟨n, rfl, h y n hn⟩
  | ddisj u w =>
    rintro y m ⟨n₁, rfl, h₁⟩ ⟨n₂, e, h₂⟩
    exact h y n₁ h₁ (cp_inj x e ▸ h₂)
  | same a b => exact h
  | diff a b => exact h

theorem cp_self (n : N) : cp x x n = .inl n := by simp [cp]

theorem cp_ne {y : Obj} (hy : y ≠ x) (n : N) : cp x y n = .inr n := by simp [cp, hy]

theorem sat_copy_probe {ax : Axiom Cls OR DR Ind DN} (hax : ProbeAx v Pr ax) (h : sat J ax) :
    sat (copyI J v Pr x) ax := by
  cases hax with
  | @someL S p hS =>
    rintro y ⟨hy, hy'⟩
    have hyx : y = x := hy'.resolve_left (fun k => k hS)
    subst hyx
    obtain ⟨n, hn, hv⟩ := h y hy
    exact ⟨_, ⟨n, rfl, hn⟩, by rw [cp_self]; exact ⟨hv, fun _ => ⟨p, hn⟩⟩⟩
  | @someR S p hS =>
    rintro y ⟨m, ⟨n, rfl, hn⟩, hv⟩
    by_cases hyx : y = x
    · subst hyx
      rw [cp_self] at hv
      exact ⟨h y ⟨n, hn, hv.1⟩, .inr rfl⟩
    · rw [cp_ne hyx] at hv
      exact absurd rfl hv.2
  | @pairL T S S' hT hS hS' =>
    rintro y ⟨hy, hy'⟩
    have hyx : y = x := hy'.resolve_left (fun k => k hT)
    obtain ⟨h1, h2⟩ := h y hy
    exact ⟨⟨h1, .inr hyx⟩, ⟨h2, .inr hyx⟩⟩
  | @pairR T S S' hT hS hS' =>
    rintro y ⟨⟨h1, h1'⟩, ⟨h2, _⟩⟩
    exact ⟨h y ⟨h1, h2⟩, .inr (h1'.resolve_left (fun k => k hS))⟩

/-- The copy model satisfies the decision clauses when no decision implies
`v`. -/
theorem copy_decision {dec : DN → DN → Option Bool} (hdec : ∀ d, d ≠ v → dec d v ≠ some true)
    (hcl : DecisionClauses J dec) : DecisionClauses (copyI J v Pr x) dec := by
  intro w d m hw
  rcases m with n | n
  · obtain ⟨hw, hwx⟩ := hw
    refine ⟨fun ht => ⟨(hcl w d n hw).1 ht, fun hd => ?_⟩, fun hf hd => (hcl w d n hw).2 hf hd.1⟩
    by_cases hwv : w = v
    · exact hwx hwv
    · exact absurd (hd ▸ ht) (hdec w hwv)
  · obtain ⟨hw, hwv⟩ := hw
    refine ⟨fun ht => ⟨(hcl w d n hw).1 ht, fun hd => ?_⟩, fun hf hd => (hcl w d n hw).2 hf hd.1⟩
    exact hdec w hwv (hd ▸ ht)

/-- The copy model satisfies the singleton clause of `v`. -/
theorem copy_singleton (hloc : LocalSingletons J (· = v)) : Singletons (copyI J v Pr x) (· = v) := by
  rintro w rfl m₁ m₂ h₁ h₂
  rcases m₁ with n₁ | n₁ <;> rcases m₂ with n₂ | n₂
  · obtain ⟨k₁, e₁⟩ := h₁; obtain ⟨k₂, e₂⟩ := h₂
    rw [hloc w rfl (e₁ rfl).choose (e₂ rfl).choose x n₁ n₂ (e₁ rfl).choose_spec (e₂ rfl).choose_spec k₁ k₂]
  all_goals first | exact absurd rfl h₁.2 | exact absurd rfl h₂.2

theorem copy_local {keep : DN → Prop} (hloc : LocalSingletons J keep) :
    LocalSingletons (copyI J v Pr x) keep := by
  rintro w hw u u' y m₁ m₂ ⟨n₁, rfl, h₁⟩ ⟨n₂, rfl, h₂⟩ k₁ k₂
  have d₁ : J.dcon w n₁ := by unfold cp at k₁; split at k₁ <;> exact k₁.1
  have d₂ : J.dcon w n₂ := by unfold cp at k₂; split at k₂ <;> exact k₂.1
  rw [hloc w hw u u' y n₁ n₂ h₁ h₂ d₁ d₂]

end Copy

/-- **The fresh value, localized.** A clause model of axioms that are either
free of `v` and the probe classes or probe definitions, of the decision
clauses (no decision implies `v`) and of the local singletons of `v` has, for
every element `x`, a clause model that also satisfies the singleton clause of
`v`, keeps every local singleton, and has the classes of `J` at `x`. -/
theorem fresh_localize {v : DN} {Pr : Cls → Prop} {O : List (Axiom Cls OR DR Ind DN)}
    (hO : ∀ ax ∈ O, afree v Pr ax ∨ ProbeAx v Pr ax) {dec : DN → DN → Option Bool}
    (hdec : ∀ d, d ≠ v → dec d v ≠ some true) {J : Interp Cls OR DR Ind DN Obj N}
    (hJ : Models J O) (hcl : DecisionClauses J dec) (hloc : LocalSingletons J (· = v)) (x : Obj) :
    ∃ J' : Interp Cls OR DR Ind DN Obj (N ⊕ N), Models J' O ∧ DecisionClauses J' dec ∧
      Singletons J' (· = v) ∧ (∀ keep, LocalSingletons J keep → LocalSingletons J' keep) ∧
      ∀ c, J'.cls c x ↔ J.cls c x := by
  refine ⟨copyI J v Pr x, fun ax hax => ?_, copy_decision hdec hcl, copy_singleton hloc,
    fun _ h => copy_local h, fun c => ⟨fun h => h.1, fun h => ⟨h, .inr rfl⟩⟩⟩
  rcases hO ax hax with h | h
  · exact sat_copy_free h (hJ ax hax)
  · exact sat_copy_probe h (hJ ax hax)

/-- **Subsumption with the fresh value localized**: over clause models of
`O` and the decision clauses, `A ⊑ B` follows from the singleton clause of
`v` iff it follows from its local singletons (with any further local
singletons `keep` on both sides). -/
theorem fresh_subsumption_iff {v : DN} {Pr : Cls → Prop} {O : List (Axiom Cls OR DR Ind DN)}
    (hO : ∀ ax ∈ O, afree v Pr ax ∨ ProbeAx v Pr ax) {dec : DN → DN → Option Bool}
    (hdec : ∀ d, d ≠ v → dec d v ≠ some true) (keep : DN → Prop) (A B : Cls) :
    (∀ (N : Type) (J : Interp Cls OR DR Ind DN Obj N), Models J O → DecisionClauses J dec →
      LocalSingletons J keep → Singletons J (· = v) → ∀ x, J.cls A x → J.cls B x) ↔
    (∀ (N : Type) (J : Interp Cls OR DR Ind DN Obj N), Models J O → DecisionClauses J dec →
      LocalSingletons J keep → LocalSingletons J (· = v) → ∀ x, J.cls A x → J.cls B x) := by
  constructor
  · intro h N J hJ hcl hk hloc x hA
    obtain ⟨J', h1, h2, h3, h4, h5⟩ := fresh_localize hO hdec hJ hcl hloc x
    exact (h5 B).1 (h (N ⊕ N) J' h1 h2 (h4 keep hk) h3 x ((h5 A).2 hA))
  · intro h N J hJ hcl hk hs x hA
    exact h N J hJ hcl hk (fun w hw _ _ _ n₁ n₂ _ _ k₁ k₂ => hs w hw n₁ n₂ k₁ k₂) x hA

/-! ## Non-vacuity

`A ⊑ ≥ 2 u.{v}` (classes `Bool`, `A = true`; one data role; data names
`Bool`, `v = true`): the gate of `DataValueSingletonElision` is closed, so
that theorem does not apply. -/

/-- The example: `A ⊑ ≥ 2 u.v`. -/
abbrev exO : List (Axiom Bool Unit Unit Unit Bool) := [.sub (.atom true) (.dge 2 () (.name true))]

theorem nv_gate_fails : gate exO = false := by decide

/-- Without the local singletons a clause model has `A` nonempty: two
distinct data successors both carry `v`. -/
theorem nv_local_needed : ∃ J : Interp Bool Unit Unit Unit Bool Unit Bool,
    Models J exO ∧ J.cls true () ∧ ¬ LocalSingletons J (fun v => v = true) := by
  refine ⟨⟨fun _ _ => True, fun _ _ _ => False, fun _ _ _ => True, fun _ => (), fun _ _ => True⟩,
    ?_, trivial, fun h => ?_⟩
  · intro ax hax
    simp only [exO, List.mem_singleton] at hax
    subst hax
    intro x _
    exact (AtLeast.two_iff _).2 ⟨false, true, by decide, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · exact absurd (h true rfl () () () false true trivial trivial trivial trivial) (by decide)

/-- With the local singletons, `A` is empty in every clause model, so by
`local_subsumption_iff` it is empty in every real model. -/
theorem nv_local_unsat {N : Type} (J : Interp Bool Unit Unit Unit Bool Unit N) (hJ : Models J exO)
    (hloc : LocalSingletons J (fun v => v = true)) : ¬ J.cls true () := by
  intro hA
  have := hJ _ (List.mem_singleton_self _) () hA
  obtain ⟨y, z, hne, ⟨hy, hvy⟩, ⟨hz, hvz⟩⟩ := (AtLeast.two_iff _).1 this
  exact hne (hloc true rfl () () () y z hy hz hvy hvz)

/-- A clause model meeting every hypothesis of `local_singleton_sound` exists
on the example (`A` empty, no data successor). -/
theorem nv_hyps : ∃ J : Interp Bool Unit Unit Unit Bool Unit Bool, Models J exO ∧
    DecisionClauses J (fun _ _ => none) ∧ LocalSingletons J (fun v => v = true) ∧
    UndecidedRealizable J (fun _ _ => True) [false, true] (fun _ => true) (fun _ _ => none) id ∧
    UndecidedInj J [false, true] (fun _ => true) (fun _ _ => none) id := by
  refine ⟨⟨fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False, fun _ => (), fun _ _ => True⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ax hax
    simp only [exO, List.mem_singleton] at hax
    subst hax
    exact fun _ h => h.elim
  · intro _ _ _ _
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · exact fun _ _ _ _ _ _ _ h => h.elim
  · exact fun _ _ _ h => h.elim
  · exact fun _ _ _ _ _ h => h.elim

end ContextCalculus.DataSingLocal

namespace ContextCalculus.DataSingLocal
open ContextCalculus.TwoSortedDL ContextCalculus.DataValueSingletonElision

/-! ## Non-vacuity of the fresh-value theorem

Data roles `p = false` (range `I = 1`), `s = true` (range `St = 2`), `I ⊓ St ⊑ ⊥`
decided; the probe value `v = 0`, probe classes `S_p = 0`, `S_s = 1`,
`T = 2` (`T` is the `DisjointDataProperties` probe of `p`, `s`). -/

/-- The example. -/
abbrev frO : List (Axiom (Fin 3) Unit Bool Unit (Fin 3)) :=
  [.sub .top (.dall false (.name 1)), .sub .top (.dall true (.name 2)),
   .sub (.atom 0) (.dex false (.name 0)), .sub (.dex false (.name 0)) (.atom 0),
   .sub (.atom 1) (.dex true (.name 0)), .sub (.dex true (.name 0)) (.atom 1),
   .sub (.atom 2) (.and (.atom 0) (.atom 1)), .sub (.and (.atom 0) (.atom 1)) (.atom 2)]

/-- The decisions: `I` and `St` are disjoint. -/
def frDec : Fin 3 → Fin 3 → Option Bool
  | 1, 2 => some false
  | 2, 1 => some false
  | _, _ => none

theorem nv_fresh_shape : ∀ ax ∈ frO, afree 0 (fun _ => True) ax ∨ ProbeAx 0 (fun _ => True) ax := by
  intro ax hax
  simp only [frO, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨trivial, show DRange.name 1 ≠ DRange.name 0 by decide⟩
  · exact .inl ⟨trivial, show DRange.name 2 ≠ DRange.name 0 by decide⟩
  · exact .inr (.someL trivial)
  · exact .inr (.someR trivial)
  · exact .inr (.someL trivial)
  · exact .inr (.someR trivial)
  · exact .inr (.pairL trivial trivial trivial)
  · exact .inr (.pairR trivial trivial trivial)

theorem nv_fresh_dec : ∀ d, d ≠ 0 → frDec d 0 ≠ some true := by decide

/-- With the local singletons of the probe value the pair probe is empty in
every clause model (so `fresh_subsumption_iff` turns this into the answer of
the singleton clause). -/
theorem nv_fresh_unsat {N : Type} (J : Interp (Fin 3) Unit Bool Unit (Fin 3) Unit N)
    (hJ : Models J frO) (hcl : DecisionClauses J frDec) (hloc : LocalSingletons J (· = 0)) :
    ¬ J.cls 2 () := by
  intro hT
  have m : ∀ ax ∈ frO, sat J ax := hJ
  obtain ⟨h0, h1⟩ := m (.sub (.atom 2) (.and (.atom 0) (.atom 1))) (by simp [frO]) () hT
  obtain ⟨n₁, hn₁, hv₁⟩ := m (.sub (.atom 0) (.dex false (.name 0))) (by simp [frO]) () h0
  obtain ⟨n₂, hn₂, hv₂⟩ := m (.sub (.atom 1) (.dex true (.name 0))) (by simp [frO]) () h1
  have e := hloc 0 rfl false true () n₁ n₂ hn₁ hn₂ hv₁ hv₂
  subst e
  have hI : J.dcon 1 n₁ := m (.sub .top (.dall false (.name 1))) (by simp [frO]) () trivial n₁ hn₁
  have hS : J.dcon 2 n₁ := m (.sub .top (.dall true (.name 2))) (by simp [frO]) () trivial n₁ hn₂
  exact (hcl 1 2 n₁ hI).2 rfl hS

/-- Without them a clause model has the pair probe nonempty: the `p`- and
the `s`-successor are two nodes carrying `v`. -/
theorem nv_fresh_needed : ∃ J : Interp (Fin 3) Unit Bool Unit (Fin 3) Unit Bool,
    Models J frO ∧ DecisionClauses J frDec ∧ J.cls 2 () := by
  refine ⟨⟨fun _ _ => True, fun _ _ _ => False, fun u _ n => n = u, fun _ => (),
    fun d n => d = 0 ∨ (d = 1 ∧ n = false) ∨ (d = 2 ∧ n = true)⟩, ?_, ?_, trivial⟩
  · intro ax hax
    simp only [frO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sat, eval, evalR]
  · intro w d n hw
    revert w d n
    decide
end ContextCalculus.DataSingLocal
