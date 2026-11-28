import ContextCalculus.KoncludeHT.NInvStep

/-!
# The strategy-free SHOIQ search does not terminate

`NStep` lets rules fire in states that already clash.  Then the run below
never ends: the individual `o` has `≥2 R.C` and the terminology the rule
`C → {o}`.  The generating rule creates two unequal `R`-successors with `C`;
both get `{o}` and the nominal rule merges each into `o`.  The second merge
merges two unequal nodes, so `(o, o)` becomes an inequality (a clash), and
the `≥2 R.C` requirement at `o` is lost; the generating rule fires again at
fresh positions, and so on (`nnext_not_acc`).

Konclude stops a branch at its first clash, so this is not a defect of the
port; it shows that a termination theorem for the SHOIQ search must restrict
the relation, at least to clash-free states (`NNextC`).
-/

namespace ContextCalculus.KoncludeHT

open NS

/-- The terminology `C → {o}` (`C = A₁`, `o` the individual `0`). -/
def tLoop : XTerm := ⟨[⟨[⟨.atom 1, false⟩], ⟨.nom 0, false⟩⟩], [], [], [], []⟩

/-- `≥2 R.C` with `R` the role `0`. -/
def sLoop : XS := ⟨.atLeast 2 ⟨0, false⟩ (.atom 1), false⟩

/-- The ABox `(≥2 R.C)(o)`. -/
def aLoop : XABox := ⟨[(0, .atLeast 2 ⟨0, false⟩ (.atom 1))], [], []⟩

/-- The states of the loop: `o` is the only alive node, carries `≥2 R.C`
and is the node of the individual. -/
def LoopP (S : NS) : Prop :=
  indPos 0 ∈ S.alive ∧ (∀ v ∈ S.alive, v = indPos 0) ∧ sLoop ∈ S.label (indPos 0) ∧
    S.ind 0 = indPos 0

theorem loopP_init : LoopP (NS.init aLoop [0]) := by
  refine ⟨by simp [NS.init], by simp [NS.init], ?_, by simp [NS.init]⟩
  simp [NS.init, aLoop, sLoop]

theorem indPos_length (i : Nat) : (indPos i).length = 1 := rfl

theorem not_prefix_of_len {a b : QNode} (h : a.length = b.length) (hne : a ≠ b) : ¬ a <+: b :=
  fun hp => hne (hp.eq_of_length h)

theorem not_prefix_longer {a b : QNode} (h : b.length < a.length) : ¬ a <+: b :=
  fun hp => by have := hp.length_le; omega

/-- One round of the loop: generate, add `{o}` twice, merge twice. -/
theorem loop_round (cl : List XS) {S : NS} (hP : LoopP S) :
    ∃ S', Relation.TransGen (NNext tLoop cl) S S' ∧ LoopP S' := by
  classical
  obtain ⟨ho, honly, hs, hind⟩ := hP
  set o := indPos 0 with ho_def
  set k := cl.idxOf sLoop
  obtain ⟨g, hg⟩ := exists_fresh_gen S.created o k 2
  set y1 := o ++ [Nat.pair k (Nat.pair g 0)]
  set y2 := o ++ [Nat.pair k (Nat.pair g 1)]
  have hps : genPosG o k g 2 = [y1, y2] := rfl
  have hy12 : y1 ≠ y2 := by
    intro h
    have := List.append_cancel_left h
    simp only [List.cons.injEq, and_true] at this
    have := Nat.pair_eq_pair.1 this
    have := Nat.pair_eq_pair.1 this.2
    omega
  have hy1o : y1 ≠ o := fun h => by have := congrArg List.length h; simp [y1, o, indPos] at this
  have hy2o : y2 ≠ o := fun h => by have := congrArg List.length h; simp [y2, o, indPos] at this
  have hl1 : y1.length = 2 := by simp [y1, o, indPos]
  have hl2 : y2.length = 2 := by simp [y2, o, indPos]
  let f : XS := ⟨.atom 1, false⟩
  let nomO : XS := ⟨.nom 0, false⟩
  have hfn : nomO ≠ f := by simp [nomO, f]
  -- generation
  set S1 := S.mkN o ⟨0, false⟩ f [y1, y2]
  have hgen : NStep tLoop cl S [S1] := by
    have := NStep.gen (T := tLoop) (cl := cl) (S := S) (x := o) (s := sLoop) (n := 2)
      (r := ⟨0, false⟩) (f := f) g ho (not_blk_short (by simp [o, indPos])) hs
      (by simp [sLoop, XS.genPart, XS.exFiller, XS.atLeastPart, f]) ?_ hg
    · rw [hps] at this; exact this
    · rintro ⟨zs, hnd, hlen, hz, -⟩
      match zs, hlen with
      | [a, b], _ =>
        have ha := honly a (hz a (by simp)).1.1.2.1
        have hb := honly b (hz b (by simp)).1.1.2.1
        simp [ha, hb] at hnd
  have a1 : ∀ v, v ∈ S1.alive ↔ v ∈ S.alive ∨ v = y1 ∨ v = y2 := by
    intro v; simp [S1, NS.mkN, NS.addE, NS.mk0, or_comm, or_left_comm]
  have l1 : ∀ v, S1.label v = if v = y1 ∨ v = y2 then {f} else S.label v := by
    intro v; simp [S1, NS.mkN, NS.addE, NS.mk0]
  have i1 : S1.ind = S.ind := rfl
  -- `{o}` at `y1` and `y2`
  have hrule : ∀ (S' : NS) (y : QNode), y ∈ S'.alive → y.length = 2 → S'.label y = {f} →
      NStep tLoop cl S' [S'.addLabel y nomO] := by
    intro S' y hy hl hlab
    exact NStep.rule (ρ := ⟨[f], nomO⟩) hy (not_ind_of_not_blk (not_blk_short (by omega)))
      (by simp [tLoop, f, nomO]) (by simp [hlab]) (by rw [hlab]; simpa using hfn)
  set S2 := S1.addLabel y1 nomO
  set S3 := S2.addLabel y2 nomO
  have hS2 : NStep tLoop cl S1 [S2] :=
    hrule S1 y1 ((a1 y1).2 (Or.inr (Or.inl rfl))) hl1 (by rw [l1]; simp)
  have hS3 : NStep tLoop cl S2 [S3] := by
    refine hrule S2 y2 ((a1 y2).2 (Or.inr (Or.inr rfl))) hl2 ?_
    simp only [S2, NS.addLabel, Function.update_of_ne (Ne.symm hy12)]
    rw [l1]; simp
  have hlab3 : ∀ y, y = y1 ∨ y = y2 → nomO ∈ S3.label y := by
    rintro y (rfl | rfl)
    · simp [S3, S2, NS.addLabel, Function.update_of_ne hy12]
    · simp [S3, NS.addLabel]
  have a3 : ∀ v, v ∈ S3.alive ↔ v ∈ S1.alive := fun v => Iff.rfl
  have i3 : S3.ind 0 = o := by rw [← hind]; rfl
  -- the two merges into `o`
  set S4 := S3.merge y1 (S3.ind 0)
  have hS4 : NStep tLoop cl S3 [S4] :=
    NStep.nom ((a3 y1).2 ((a1 y1).2 (Or.inr (Or.inl rfl))))
      (not_ind_of_not_blk (not_blk_short (by omega))) (hlab3 y1 (Or.inl rfl))
      (by rw [i3, a3, a1]; exact Or.inl ho) (by rw [i3]; exact hy1o)
  have i4 : S4.ind 0 = o := by
    simp only [S4, NS.merge, NS.addE, NS.merge0, redirect, i3, if_neg (Ne.symm hy1o)]
  have hy2a4 : y2 ∈ S4.alive := by
    rw [merge_alive]
    exact ⟨(a3 y2).2 ((a1 y2).2 (Or.inr (Or.inr rfl))),
      not_prefix_of_len (by rw [hl1, hl2]) hy12⟩
  have hoa4 : o ∈ S4.alive := by
    rw [merge_alive]
    exact ⟨(a3 o).2 ((a1 o).2 (Or.inl ho)), not_prefix_longer (by rw [hl1, ho_def, indPos_length]; omega)⟩
  set S5 := S4.merge y2 (S4.ind 0)
  have hS5 : NStep tLoop cl S4 [S5] := by
    refine NStep.nom hy2a4 (not_ind_of_not_blk (not_blk_short (by omega))) ?_
      (by rw [i4]; exact hoa4) (by rw [i4]; exact hy2o)
    rw [merge_label, if_neg (by rw [i3]; exact hy2o)]
    exact hlab3 y2 (Or.inr rfl)
  refine ⟨S5, ?_, ?_⟩
  · refine Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail
      (Relation.TransGen.tail (Relation.TransGen.single ⟨_, hgen, List.mem_singleton_self _⟩)
        ⟨_, hS2, List.mem_singleton_self _⟩) ⟨_, hS3, List.mem_singleton_self _⟩)
        ⟨_, hS4, List.mem_singleton_self _⟩) ⟨_, hS5, List.mem_singleton_self _⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [merge_alive]
      exact ⟨hoa4, not_prefix_longer (by rw [hl2, indPos_length]; omega)⟩
    · intro v hv
      rw [merge_alive, merge_alive, a3, a1] at hv
      obtain ⟨⟨hv | rfl | rfl, h1⟩, h2⟩ := hv
      · exact honly v hv
      · exact absurd List.prefix_rfl h1
      · exact absurd List.prefix_rfl h2
    · rw [merge_label, i4, if_pos rfl, merge_label, i3, if_pos rfl]
      simp only [Finset.mem_union]
      left; left; left; left
      show sLoop ∈ S3.label o
      simp only [S3, S2, NS.addLabel, Function.update_of_ne (Ne.symm hy2o),
        Function.update_of_ne (Ne.symm hy1o)]
      rw [l1, if_neg (by rintro (h | h) <;> [exact hy1o h.symm; exact hy2o h.symm])]
      exact hs
    · show redirect y2 (S4.ind 0) (S4.ind 0) = indPos 0
      unfold redirect; split_ifs <;> exact i4

/-- **The strategy-free SHOIQ + Self search has an infinite run** from the
initial state of `(≥2 R.C)(o)` over `C → {o}`, for every closure list. -/
theorem nnext_not_acc (cl : List XS) :
    ¬ Acc (fun S' S => NNext tLoop cl S S') (NS.init aLoop [0]) := by
  suffices h : ∀ S, Acc (fun S' S => NNext tLoop cl S S') S → ¬ LoopP S from
    fun hA => h _ hA loopP_init
  intro S hA
  have hT := hA.transGen
  clear hA
  induction hT with
  | intro S _ ih =>
      intro hP
      obtain ⟨S', hS', hP'⟩ := loop_round cl hP
      refine ih S' ?_ hP'
      exact (Relation.transGen_swap).2 hS'

end ContextCalculus.KoncludeHT
