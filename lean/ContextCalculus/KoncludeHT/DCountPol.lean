import ContextCalculus.KoncludeHT.DCount

/-!
# Datatypes with value counts: only forced witnesses need values

`DCount` asks every uncapped type for `qMax` values, `qMax` the largest
witness count of *any* data quantifier (`n + 1` for every `≤n`, whatever its
polarity).  The port's frontend bounds the values a range must have by the
number of *forced* distinct successors (`literal_profiles::data_count_bound`:
`n` for a positive `≥n`, `n + 1` for a negative `≤n`, on data roles), and its
bridge asks each cell for 2 values when two successors may be forced
distinct.  This file shows that the forced count suffices.

`XC.fq S c pos` lists the witness counts that the data quantifiers of `c`
force at polarity `pos` (`true`: the concept is asserted, `false`: it is
refuted): `n` for a data `≥n` at positive polarity, `n + 1` for a data `≤n`
at negative polarity, nothing otherwise (`∃`/`∀` need one witness, `1 ≤ M`
always).  The truth lemma of `DCount`'s construction then holds in the
direction its polarity needs (`CCtx.truthP`), which is all a model needs
(`CCtx.modelP`).  `qForce S O A` is the largest forced count of the input
(at least 1): left-hand sides of GCIs at negative, right-hand sides and ABox
types at positive polarity.

Main results: `dElimC_iffP`, `ddataC_exactP`, `ddataC_subsumptionP`: the
statements of `DCount` with `DMapOK … (qForce S O A)` in place of
`DMapOK … (qMax O A)`.  Witness `dcountP_nonvacuous` (`DCountPolNV`): a type
with exactly two values, no count axiom, and the positive `A₀ ⊑ ≤2 p.D`;
`qMax = 3` fails there, `qForce = 1` holds.
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

/-- Forced witness counts of the data quantifiers of `c` at polarity
`pos`. -/
def XC.fq (S : DSig) : XC → Bool → List Nat
  | .not c, pos => c.fq S (!pos)
  | .and c d, pos => c.fq S pos ++ d.fq S pos
  | .or c d, pos => c.fq S pos ++ d.fq S pos
  | .some _ c, pos => c.fq S pos
  | .all _ c, pos => c.fq S pos
  | .atLeast n r c, pos => (if r.name ∈ S.dr ∧ pos = true then [n] else []) ++ c.fq S pos
  | .atMost n r c, pos => (if r.name ∈ S.dr ∧ pos = false then [n + 1] else []) ++ c.fq S (!pos)
  | _, _ => []

/-- The forced counts of an input. -/
def fqL (S : DSig) (O : XTBox) (A : XABox) : List Nat :=
  O.gcis.flatMap (fun g => g.lhs.fq S false ++ g.rhs.fq S true) ++
    A.types.flatMap (fun p => p.2.fq S true)

/-- The largest forced count (at least 1). -/
def qForce (S : DSig) (O : XTBox) (A : XABox) : Nat := (fqL S O A).foldr max 1

theorem one_le_qForce (S : DSig) (O : XTBox) (A : XABox) : 1 ≤ qForce S O A :=
  (foldr_max_spec _).1

theorem fq_le_qForce {S : DSig} {O : XTBox} {A : XABox} {k : Nat} (h : k ∈ fqL S O A) :
    k ≤ qForce S O A :=
  (foldr_max_spec _).2 k h

namespace CCtx

variable {S : DSig} {D V : Type} (C : CCtx S D V)

/-- **The truth lemma at a polarity**: an asserted concept true in the model
of the translation is true in the two-sorted model, a refuted one false
there is false in the model of the translation, provided the values per
type cover the counts the concept forces at that polarity. -/
theorem truthP {O : XTBox} (hJ : C.J.modelsTBox (dElimC S C.axD C.cax O))
    (hax : ∀ g ∈ C.axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da)
    (hcD : ∀ p ∈ C.cax, p.1.DataC S.da) (hind : ∀ i ∈ S.ainds, ¬ C.Dt (C.J.ind i)) :
    ∀ c : XC, c.ObjC S → ∀ pos : Bool, (∀ k ∈ c.fq S pos, k ≤ C.M) → ∀ o : C.Ob,
      (pos = true → C.J.sat c o.1 → C.dI.sat c (.inl o)) ∧
      (pos = false → C.dI.sat c (.inl o) → C.J.sat c o.1) := by
  intro c
  induction c with
  | top => intros; simp [XInterp.sat]
  | bottom => intros; simp [XInterp.sat]
  | atom a => intro _ _ _ o; exact ⟨fun _ h => h, fun _ h => h⟩
  | nom i =>
      intro hc _ _ o
      have hi : C.dI.ind i = .inl ⟨C.J.ind i, hind i hc⟩ := by simp only [dI, dif_pos (hind i hc)]
      have key : C.dI.sat (.nom i) (.inl o) ↔ C.J.sat (.nom i) o.1 := by
        simp only [XInterp.sat, hi, Sum.inl.injEq, Subtype.ext_iff]
      exact ⟨fun _ h => key.2 h, fun _ h => key.1 h⟩
  | not c ih =>
      intro hc pos hq o
      have h := ih hc (!pos) (fun k hk => hq k (by simpa [XC.fq] using hk)) o
      cases pos
      · exact ⟨fun h' => absurd h' (by simp), fun _ hn hj => hn (h.1 rfl hj)⟩
      · exact ⟨fun _ hn hd => hn (h.2 rfl hd), fun h' => absurd h' (by simp)⟩
  | and c d ihc ihd =>
      intro hc pos hq o
      have h1 := ihc hc.1 pos (fun k hk => hq k (by simp [XC.fq, hk])) o
      have h2 := ihd hc.2 pos (fun k hk => hq k (by simp [XC.fq, hk])) o
      exact ⟨fun hp h => ⟨h1.1 hp h.1, h2.1 hp h.2⟩, fun hp h => ⟨h1.2 hp h.1, h2.2 hp h.2⟩⟩
  | or c d ihc ihd =>
      intro hc pos hq o
      have h1 := ihc hc.1 pos (fun k hk => hq k (by simp [XC.fq, hk])) o
      have h2 := ihd hc.2 pos (fun k hk => hq k (by simp [XC.fq, hk])) o
      exact ⟨fun hp h => h.imp (h1.1 hp) (h2.1 hp), fun hp h => h.imp (h1.2 hp) (h2.2 hp)⟩
  | self r =>
      intro hc _ _ o
      have key : C.dI.sat (.self r) (.inl o) ↔ C.J.sat (.self r) o.1 := by
        simp only [XInterp.sat, C.dI_relO hc]
        constructor
        · rintro ⟨o1, o2, h1, h2, h⟩; cases h1; cases h2; exact h
        · intro h; exact ⟨o, o, rfl, rfl, h⟩
      exact ⟨fun _ h => key.2 h, fun _ h => key.1 h⟩
  | allw w c _ => intro hc; exact absurd hc id
  | some r c ih =>
      intro hc pos hq o
      have hq1 : ∀ k ∈ c.fq S pos, k ≤ C.M := fun k hk => hq k (by simpa [XC.fq] using hk)
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · rintro hp ⟨y, hy, hs⟩
          have hy' := C.ndt_of_obj hJ hr hy
          exact ⟨.inl ⟨y, hy'⟩, (C.dI_relO hr _ _).2 ⟨o, ⟨y, hy'⟩, rfl, rfl, hy⟩,
            (ih hc pos hq1 ⟨y, hy'⟩).1 hp hs⟩
        · rintro hp ⟨y, hy, hs⟩
          obtain ⟨o1, o', h1, rfl, h⟩ := (C.dI_relO hr _ _).1 hy
          cases h1
          exact ⟨o'.1, h, (ih hc pos hq1 o').2 hp hs⟩
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        constructor
        · rintro _ ⟨e, he, hs⟩
          obtain ⟨u, -, hl, hu⟩ := C.toD hJ hax hcD hn (List.nodup_singleton e)
            (by simpa using (rel_pos _ _ _ _).1 he) (by simpa using C.hM1)
          obtain ⟨y, hy⟩ : ∃ y, y ∈ u := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hry, e', he', hlk⟩ := hu y hy
          simp only [List.mem_singleton] at he'; subst he'
          exact ⟨y, hry, (C.link hlk hc).2 hs⟩
        · rintro _ ⟨y, hy, hs⟩
          obtain ⟨w, -, hl, hw⟩ := C.fromD hJ hax hcD hn (List.nodup_singleton y) (by simpa using hy)
          obtain ⟨e, he⟩ : ∃ e, e ∈ w := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hre, y', hy', hlk⟩ := hw e he
          simp only [List.mem_singleton] at hy'; subst hy'
          exact ⟨e, (rel_pos _ _ _ _).2 hre, (C.link hlk hc).1 hs⟩
  | all r c ih =>
      intro hc pos hq o
      have hq1 : ∀ k ∈ c.fq S pos, k ≤ C.M := fun k hk => hq k (by simpa [XC.fq] using hk)
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · intro hp h y hy
          obtain ⟨o1, o', h1, rfl, hj⟩ := (C.dI_relO hr _ _).1 hy
          cases h1
          exact (ih hc pos hq1 o').1 hp (h _ hj)
        · intro hp h y hy
          have hy' := C.ndt_of_obj hJ hr hy
          exact (ih hc pos hq1 ⟨y, hy'⟩).2 hp (h _ ((C.dI_relO hr _ _).2 ⟨o, ⟨y, hy'⟩, rfl, rfl, hy⟩))
      · rcases r with ⟨n, b⟩
        obtain ⟨hb, hn⟩ := hr
        simp only at hb hn; subst hb
        constructor
        · intro _ h y hy
          obtain ⟨w, -, hl, hw⟩ := C.fromD hJ hax hcD hn (List.nodup_singleton y) (by simpa using hy)
          obtain ⟨e, he⟩ : ∃ e, e ∈ w := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hre, y', hy', hlk⟩ := hw e he
          simp only [List.mem_singleton] at hy'; subst hy'
          exact (C.link hlk hc).2 (h e ((rel_pos _ _ _ _).2 hre))
        · intro _ h e he
          obtain ⟨u, -, hl, hu⟩ := C.toD hJ hax hcD hn (List.nodup_singleton e)
            (by simpa using (rel_pos _ _ _ _).1 he) (by simpa using C.hM1)
          obtain ⟨y, hy⟩ : ∃ y, y ∈ u := List.exists_mem_of_length_pos (by simp [hl])
          obtain ⟨hry, e', he', hlk⟩ := hu y hy
          simp only [List.mem_singleton] at he'; subst he'
          exact (C.link hlk hc).1 (h y hry)
  | atLeast n r c ih =>
      intro hc pos hq o
      have hq1 : ∀ k ∈ c.fq S pos, k ≤ C.M := fun k hk => hq k (by simp [XC.fq, hk])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · rintro hp ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.obj_from hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc pos hq1 o').1 hp h) hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
        · rintro hp ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.obj_to hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc pos hq1 o').2 hp h) hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
      · rcases r with ⟨m, b⟩
        obtain ⟨hb, hm⟩ := hr
        simp only at hb hm; subst hb
        constructor
        · rintro hp ⟨w, hnd, hlen, hall⟩
          subst hp
          have hM : n ≤ C.M := hq n (by simp [XC.fq, hm])
          obtain ⟨u, h1, h2, h3⟩ := C.toD hJ hax hcD hm hnd
            (fun e he => (rel_pos _ _ _ _).1 (hall e he).1) (by omega)
          refine ⟨u, h1, h2.trans hlen, fun y hy => ?_⟩
          obtain ⟨hry, e, he, hlk⟩ := h3 y hy
          exact ⟨hry, (C.link hlk hc).2 (hall e he).2⟩
        · rintro _ ⟨l, hnd, hlen, hall⟩
          obtain ⟨w, h1, h2, h3⟩ := C.fromD hJ hax hcD hm hnd (fun y hy => (hall y hy).1)
          refine ⟨w, h1, h2.trans hlen, fun e he => ?_⟩
          obtain ⟨hre, y, hy, hlk⟩ := h3 e he
          exact ⟨(rel_pos _ _ _ _).2 hre, (C.link hlk hc).1 (hall y hy).2⟩
  | atMost n r c ih =>
      intro hc pos hq o
      have hq1 : ∀ k ∈ c.fq S (!pos), k ≤ C.M := fun k hk => hq k (by simp [XC.fq, hk])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · intro hp h l' hnd hall
          subst hp
          obtain ⟨l, h1, h2, h3⟩ := C.obj_to hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc false hq1 o').2 rfl h) hnd hall
          have := h l h1 h3; omega
        · intro hp h l hnd hall
          subst hp
          obtain ⟨l', h1, h2, h3⟩ := C.obj_from hJ hax hcD hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc true hq1 o').1 rfl h) hnd hall
          have := h l' h1 h3; omega
      · rcases r with ⟨m, b⟩
        obtain ⟨hb, hm⟩ := hr
        simp only at hb hm; subst hb
        constructor
        · intro _ h l hnd hall
          obtain ⟨w, h1, h2, h3⟩ := C.fromD hJ hax hcD hm hnd (fun y hy => (hall y hy).1)
          have := h w h1 fun e he => by
            obtain ⟨hre, y, hy, hlk⟩ := h3 e he
            exact ⟨(rel_pos _ _ _ _).2 hre, (C.link hlk hc).1 (hall y hy).2⟩
          omega
        · intro hp h w hnd hall
          subst hp
          by_contra hlt
          have hM : n + 1 ≤ C.M := hq (n + 1) (by simp [XC.fq, hm])
          have ht : (w.take (n + 1)).length = n + 1 := by simp; omega
          obtain ⟨u, h1, h2, h3⟩ := C.toD hJ hax hcD hm (w := w.take (n + 1))
            (hnd.sublist (List.take_sublist _ _))
            (fun e he => (rel_pos _ _ _ _).1 (hall e (List.mem_of_mem_take he)).1) (by omega)
          have := h u h1 fun y hy => by
            obtain ⟨hry, e, he, hlk⟩ := h3 y hy
            exact ⟨hry, (C.link hlk hc).2 (hall e (List.mem_of_mem_take he)).2⟩
          omega

/-- **Completeness of the translation with count axioms, forced counts
only.** -/
theorem modelP {O : XTBox} {A : XABox} (hF : DFrag S C.axD O A)
    (hcD : ∀ p ∈ C.cax, p.1.DataC S.da)
    (hfq : ∀ k ∈ fqL S O A, k ≤ C.M)
    (hJ : C.J.modelsTBox (dElimC S C.axD C.cax O)) (hJA : C.J.modelsABox (dElimA S A)) :
    IsDModel S C.ext O A C.dI := by
  have hax := hF.axD
  have hind : ∀ i ∈ S.ainds, ¬ C.Dt (C.J.ind i) := by
    intro i hi
    exact hJA.1 (i, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩))
  have hieq : ∀ i (hi : i ∈ S.ainds), C.dI.ind i = .inl ⟨C.J.ind i, hind i hi⟩ := by
    intro i hi; simp only [dI, dif_pos (hind i hi)]
  have htr := C.truthP hJ hax hcD hind
  have hgl : ∀ g ∈ O.gcis, ∀ k ∈ g.lhs.fq S false, k ≤ C.M := fun g hg k hk =>
    hfq k (by simp only [fqL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inl hk⟩)
  have hgr : ∀ g ∈ O.gcis, ∀ k ∈ g.rhs.fq S true, k ≤ C.M := fun g hg k hk =>
    hfq k (by simp only [fqL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inr hk⟩)
  have hta : ∀ p ∈ A.types, ∀ k ∈ p.2.fq S true, k ≤ C.M := fun p hp k hk =>
    hfq k (by simp only [fqL, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨p, hp, hk⟩)
  refine ⟨?_, ?_, fun _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dI] at h
    · exact absurd hn h.1
    · exact ⟨o, v', rfl, rfl⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dI] at h
    · exact ⟨o, o', rfl, rfl⟩
    · exact absurd h.1 hn
  · intro i
    by_cases h : ¬ C.Dt (C.J.ind i)
    · exact ⟨⟨C.J.ind i, h⟩, by simp only [dI, dif_pos h]⟩
    · exact ⟨⟨C.o₀, C.ho₀⟩, by simp only [dI, dif_neg h]⟩
  · intro g hg o hl
    have hl' := (htr _ (hF.gcis g hg).1 false (hgl g hg) o).2 rfl hl
    exact (htr _ (hF.gcis g hg).2 true (hgr g hg) o).1 rfl
      (C.mem_dElim hJ (g := dGuard S.dat g) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨g, hg, rfl⟩))) o.1 ⟨o.2, hl'⟩)
  · intro a ha x y h
    rcases hF.rias a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨o, o', rfl, rfl, hj⟩ := (C.dI_relO h1 _ _).1 h
      exact (C.dI_relO h2 _ _).2 ⟨o, o', rfl, rfl, hJ.2.1 a ha _ _ hj⟩
    · rcases a with ⟨⟨n₁, b₁⟩, ⟨n₂, b₂⟩⟩
      obtain ⟨hb₁, hn₁⟩ := h1
      obtain ⟨hb₂, hn₂⟩ := h2
      simp only at hb₁ hb₂ hn₁ hn₂; subst hb₁; subst hb₂
      obtain ⟨o, v, rfl, rfl, P, hP, hv⟩ := (C.dI_relD hn₁ _ _).1 h
      have hria : ∀ e, C.J.role n₁ o.1 e → C.J.role n₂ o.1 e := fun e he =>
        (rel_pos _ _ _ _).1 (hJ.2.1 _ ha o.1 e ((rel_pos _ _ _ _).2 he))
      have hle : C.mc o.1 n₁ P ≤ C.mc o.1 n₂ P := by
        obtain ⟨w, h1, h2, h3⟩ := C.mc_spec o.1 n₁ P
        exact C.le_mc (C.mc_le_cap _ _ _) ⟨w, h1, h2, fun e he => ⟨hria e (h3 e he).1, (h3 e he).2⟩⟩
      exact (C.dI_relD hn₂ _ _).2 ⟨o, v, rfl, rfl, P, hP, List.take_subset_take_left _ hle hv⟩
  · intro n hn x y z h1 h2
    have hnd := hF.trans n hn
    rcases x with o | v <;> rcases y with o' | v' <;> rcases z with o'' | v'' <;>
      simp [dI, hnd] at h1 h2 ⊢
    exact hJ.2.2.1 n hn _ _ _ h1 h2
  · intro p hp
    have hp1 := (hF.types p hp)
    show C.dI.sat p.2 (C.dI.ind p.1)
    rw [hieq _ hp1.1]
    exact (htr _ hp1.2 true (hta p hp) _).1 rfl (hJA.1 p (List.mem_append_left _ hp))
  · intro p hp
    obtain ⟨hr, h1, h2⟩ := hF.roles p hp
    rw [hieq _ h1, hieq _ h2]
    exact (C.dI_relO hr _ _).2 ⟨_, _, rfl, rfl, hJA.2.1 p hp⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := hF.diff p hp
    rw [hieq _ h1, hieq _ h2]
    intro h
    simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
    exact hJA.2.2 p hp h

end CCtx

section Search

variable {S : DSig} {axD : List XGCI} {cax : List (XC × Nat)} {O : XTBox} {A : XABox}
  {inds : List Nat}

/-- The translation with count axioms has a model exactly when the input has
a two-sorted model, with `qForce` values per uncapped type. -/
theorem dElimC_iffP {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hD : DMapOK S ext axD cax (qForce S O A))
    {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    (∀ (D : Type) (J : XInterp D), J.modelsTBox (dElimC S axD cax O) → ¬ J.modelsABox (dElimA S A)) ↔
      ¬ HasDModel S ext O A := by
  constructor
  · rintro h ⟨Ob, I, hM⟩
    obtain ⟨h1, h2, -⟩ := dElimC_sound hF hcD hM hD.valid hD.count
    exact h _ _ h1 h2
  · intro h D J hJ hJA
    have ho₀ : ¬ J.atom S.dat (J.ind i₀) :=
      hJA.1 (i₀, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i₀, hi₀, rfl⟩))
    let C : CCtx S D V := ⟨J, ext, axD, cax, [], qForce S O A, one_le_qForce S O A,
      fun _ hq => absurd hq List.not_mem_nil, hD.real, J.ind i₀, ho₀⟩
    exact h ⟨_, _, C.modelP hF hcD (fun _ hk => fq_le_qForce hk) hJ hJA⟩

/-- **Exact consistency of the datatype fragment with value counts, forced
counts only.** -/
theorem ddataC_exactP {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hD : DMapOK S ext axD cax (qForce S O A)) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    Acc (fun T' T => RNextC (xtop (dElimC S axD cax O))
        (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) T T') (NS.init (dElimA S A) inds) ∧
    (RCloses (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ∨
      ∃ S', Relation.ReflTransGen (RNextC (xtop (dElimC S axD cax O))
          (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])) (NS.init (dElimA S A) inds) S' ∧
        RComplete (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds []) S' ∧
        ¬ S'.Clash (xtop (dElimC S axD cax O)).rias) ∧
    (RCloses (xtop (dElimC S axD cax O)) (nclFrag (dElimC S axD cax O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ↔ ¬ HasDModel S ext O A) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  obtain ⟨hacc, hdec, hiff⟩ := owl_rport_exact_full RChainNV.nmS_inj RChainNV.nmS_inj
    RChainNV.nmS_inj (dFragC_shoiq hF hcD hsimp hSO) (dFragC_types hSA) ht hr hd (hai i₀ hi₀)
  refine ⟨hacc, hdec, hiff.trans ?_⟩
  rw [← xinc_iff_owl RChainNV.nmS_inj RChainNV.nmS_inj RChainNV.nmS_inj]
  exact dElimC_iffP hF hcD hD hi₀

/-- **Exact subsumption for the datatype fragment with value counts, forced
counts only.** -/
theorem ddataC_subsumptionP {V : Type} {ext : Nat → V → Prop} {j a b : Nat} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hjn : j ∈ inds) (hj : j ∉ S.ainds) (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j)
    (hAj : A.FreshInd j) (ha : a ∈ S.oa) (hb : b ≠ S.dat)
    (hD : DMapOK S ext axD cax (qForce S O A)) :
    Acc (fun T' T => RNextC (xtop (dElimC S axD cax O))
      (nclFrag (dElimC S axD cax O) (aAdd (dElimA S A) j (subT a b)) inds []) T T')
      (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ∧
    (RCloses (xtop (dElimC S axD cax O))
        (nclFrag (dElimC S axD cax O) (aAdd (dElimA S A) j (subT a b)) inds [])
        (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ↔ DEntails S ext O A a b) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  have hfresh' : ∀ g ∈ (dElimC S axD cax O).gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact dElim_gci_prop (P := XC.NoNom j) (fun c h => ⟨trivial, h⟩) (fun c h => ⟨trivial, h⟩) hfresh
        (fun g hg => ⟨dataC_noNom _ (hF.axD g hg).1, dataC_noNom _ (hF.axD g hg).2⟩)
        (dAx_prop trivial trivial (fun _ => trivial) (fun _ h => h) (fun _ _ h => h)) g hg
    · exact cAx_prop (P := XC.NoNom j) (fun p hp n _ => ⟨trivial, (dataC_noNom _ (hcD p hp) : p.1.NoNom j)⟩) g hg
  have hAj' : (dElimA S A).FreshInd j := by
    refine ⟨fun p hp => ?_, hAj.2.1, hAj.2.2⟩
    simp only [dElimA, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨i, hi, rfl⟩
    · exact hAj.1 p hp
    · exact ⟨fun h => hj (h ▸ hi), trivial⟩
  obtain ⟨hacc, -, hiff⟩ := r_subsumption_exactA (a := a) (b := b) (E := [])
    (dFragC_shoiq hF hcD hsimp hSO) hjn hfresh' hAj' (dFragC_types hSA) ht hr hd
  refine ⟨hacc, hiff.trans ⟨?_, ?_⟩⟩
  · intro h Ob I hM o hao
    obtain ⟨h1, h2, h3⟩ := dElimC_sound hF hcD hM hD.valid hD.count
    exact (h3 b hb o).1 (h _ _ h1 h2 _ ((h3 a (hF.oa a ha).2 o).2 hao))
  · intro h D J hJ hJA x hxa
    have hx : ¬ J.atom S.dat x := hJ.1 ⟨.atom a, .not (.atom S.dat)⟩
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))))) x hxa
    let C : CCtx S D V := ⟨J, ext, axD, cax, [], qForce S O A, one_le_qForce S O A,
      fun _ hq => absurd hq List.not_mem_nil, hD.real, x, hx⟩
    exact h _ _ (C.modelP hF hcD (fun _ hk => fq_le_qForce hk) hJ hJA) ⟨x, hx⟩ hxa

end Search

end

end ContextCalculus.KoncludeHT
