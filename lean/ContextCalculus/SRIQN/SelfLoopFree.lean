import ContextCalculus.SRIQN.Self
import ContextCalculus.SRIQN.ModelGuidedLoopFree

/-! The existing Self number-shift encoding is exact when its encoded
model is explicitly loop-free on the controlled roles. Unlike LoopNom,
this property does not require every promoted root to have a nominal name.
The bounded realisation search enforces it on finite core diagonals. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQD (DataTheory DInterp)
open SelfE
variable {n m p q : Nat} {D : Type}

/-- Data consistency with a specified set of loop-free object roles. -/
def ConsistentDLF (Θ : DataTheory (Fin q))
    (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) (lam : List (RoleT (Fin m))) : Prop :=
  ∃ (D V : Type) (_ : Nonempty D) (atom : Fin q → V → Prop), Θ V atom ∧
    ∃ I : DInterp D V (Fin n) (Fin m) (Fin p), SRIQD.models atom I (dbase O) ∧
      (∀ a ∈ dnoms O, NomAt I.toInterp a) ∧ LoopFreeOn lam I.toInterp

section Down
variable {V : Type} {atom : Fin q → V → Prop}
variable {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
  {SC : List (SClause (Fin n) (Fin m))} {lam irr : List (RoleT (Fin m))}
variable {F : DInterp D V (NC (SRIQD.objPart (dbase O))) (Fin m) (Fin p)}
  (hok : LamOK (SRIQD.objPart (dbase O)) SC lam irr)
  (hF : SRIQ.models F.toInterp (objCls (SRIQD.objPart (dbase O)) lam irr SC (dnoms O)))
  (hL : LoopFreeOn lam F.toInterp)
include hok hF hL

theorem downS_obj_loopFree (hA : SRIQ.IsALCHIQ (SRIQD.objPart (dbase O))) : SRIQ.models (downS F lam).toInterp (SRIQD.objPart (dbase O)) := by
  classical
  intro cl0 hcl0
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hcl0
  have hsat : ∀ cl ∈ encObj (SRIQD.objPart (dbase O)) lam irr i cl0, SRIQ.satClause F.toInterp cl := fun cl hcl =>
    sat_of_mem hF (mem_encObj_cl (SC := SC) (by rw [hi]; exact hcl))
  have hrt := downS_rt hok hF
  cases cl0 with
  | gci body head =>
    intro x hx
    obtain ⟨b, hb, hbx⟩ := hsat (.gci (body.map (oldN _)) (head.map (oldN _))) (by simp [encObj]) x (by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact hx)
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact ⟨b', hb', hbx⟩
  | chain body S =>
    have hlen := hA body S hcl0
    match body, hlen, hcl0, hsat with
    | [R], _, hcl0, hsat =>
      intro x y hp
      rw [SROIQ.path_single] at hp
      rw [hrt] at hp ⊢
      rcases hp with hp | ⟨rfl, hl⟩
      · refine Or.inl ?_
        exact hsat (.chain [R] S) (by simp [encObj]) x y ((SROIQ.path_single _ _ _ _).2 hp)
      · obtain ⟨R', hR', hle, hs⟩ := hl
        exact Or.inr ⟨rfl, R', hR', SRIQ.RoleLe.trans hle (SRIQ.roleLe_single hcl0), hs⟩
  | exRight a T b =>
    intro x hx
    by_cases hs : splitB lam irr T = true
    · have hT : T ∈ lam := by simp [splitB] at hs; exact hs.1
      simp only [encObj, if_pos hs] at hsat
      obtain ⟨c, hc, hcx⟩ := hsat (.gci [oldN _ a] [zN _ i, wN _ i]) (by simp) x (by simpa using hx)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · obtain ⟨y, hy, hby⟩ := hsat (.exRight (zN _ i) T (oldN _ b)) (by simp) x hcx
        exact ⟨y, (hrt T x y).2 (Or.inl hy), hby⟩
      · obtain ⟨c', hc', h1⟩ := hsat (.gci [wN _ i] [sN _ T]) (by simp) x (by simpa using hcx)
        obtain ⟨c'', hc'', h2⟩ := hsat (.gci [wN _ i] [oldN _ b]) (by simp) x (by simpa using hcx)
        simp only [List.mem_singleton] at hc' hc''
        subst hc' hc''
        exact ⟨x, (hrt T x x).2 (Or.inr ⟨rfl, (Lp_iff hok hF hT).2 h1⟩), h2⟩
    · simp only [encObj, if_neg hs] at hsat
      obtain ⟨y, hy, hby⟩ := hsat (.exRight (oldN _ a) T (oldN _ b)) (by simp) x hx
      exact ⟨y, (hrt T x y).2 (Or.inl hy), hby⟩
  | atLeast a k T b =>
    intro x hx
    by_cases hs : splitB lam irr T = true
    · have hT : T ∈ lam := by simp [splitB] at hs; exact hs.1
      simp only [encObj, if_pos hs] at hsat
      obtain ⟨c, hc, hcx⟩ := hsat (.gci [oldN _ a] [zN _ i, wN _ i]) (by simp) x (by simpa using hx)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · obtain ⟨l, hnd, hlen, hl⟩ := hsat (.atLeast (zN _ i) k T (oldN _ b)) (by simp) x hcx
        exact ⟨l, hnd, hlen, fun y hy => ⟨(hrt T x y).2 (Or.inl (hl y hy).1), (hl y hy).2⟩⟩
      · obtain ⟨c', hc', h1⟩ := hsat (.gci [wN _ i] [sN _ T]) (by simp) x (by simpa using hcx)
        obtain ⟨c'', hc'', h2⟩ := hsat (.gci [wN _ i] [oldN _ b]) (by simp) x (by simpa using hcx)
        simp only [List.mem_singleton] at hc' hc''
        subst hc' hc''
        obtain ⟨l, hnd, hlen, hl⟩ := hsat (.atLeast (wN _ i) (k - 1) T (oldN _ b)) (by simp) x hcx
        rcases Nat.eq_zero_or_pos k with hk | hk
        · exact ⟨[], List.nodup_nil, by simp [hk], by simp⟩
        refine ⟨x :: l, List.nodup_cons.2 ⟨fun hxl => hL _ hT x (hl x hxl).1, hnd⟩,
          by simp [hlen]; omega, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨(hrt T y y).2 (Or.inr ⟨rfl, (Lp_iff hok hF hT).2 h1⟩), h2⟩
        · exact ⟨(hrt T x y).2 (Or.inl (hl y hy).1), (hl y hy).2⟩
    · simp only [encObj, if_neg hs] at hsat
      obtain ⟨l, hnd, hlen, hl⟩ := hsat (.atLeast (oldN _ a) k T (oldN _ b)) (by simp) x hx
      exact ⟨l, hnd, hlen, fun y hy => ⟨(hrt T x y).2 (Or.inl (hl y hy).1), (hl y hy).2⟩⟩
  | atMost a k T b =>
    intro x hx l hnd hl
    have hmain := hsat (.atMost (oldN _ a) k T (oldN _ b)) List.mem_cons_self x hx
    by_cases hT : T ∈ lam
    · by_cases hxl : x ∈ l
      · have hloop : F.c (sN _ T) x := by
          rcases (hrt T x x).1 (hl x hxl).1 with h | ⟨-, h⟩
          · exact absurd h (hL _ hT x)
          · exact (Lp_iff hok hF hT).1 h
        have hbx : F.c (oldN _ b) x := (hl x hxl).2
        have hF' : ∀ y ∈ l.erase x, F.rt T x y ∧ F.c (oldN _ b) y := by
          intro y hy
          have hy' := (List.Nodup.mem_erase_iff hnd).1 hy
          rcases (hrt T x y).1 (hl y hy'.2).1 with h | ⟨h, -⟩
          · exact ⟨h, (hl y hy'.2).2⟩
          · exact absurd h.symm hy'.1
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          obtain ⟨c, hc, -⟩ := hsat (.gci [oldN _ a, sN _ T, oldN _ b] []) (by simp [encObj, hT]) x
            (by simp [show F.c (oldN _ a) x from hx, hloop, hbx])
          simp at hc
        · have hk0 : k ≠ 0 := by omega
          obtain ⟨c, hc, hcx⟩ := hsat (.gci [oldN _ a, sN _ T, oldN _ b] [yN _ i])
            (by simp [encObj, hT, hk0]) x (by simp [show F.c (oldN _ a) x from hx, hloop, hbx])
          simp only [List.mem_singleton] at hc
          subst hc
          have := hsat (.atMost (yN _ i) (k - 1) T (oldN _ b)) (by simp [encObj, hT, hk0]) x hcx
            (l.erase x) (hnd.erase x) hF'
          rw [List.length_erase_of_mem hxl] at this
          have hl0 : 0 < l.length := List.length_pos_of_mem hxl
          omega
      · refine hmain l hnd fun y hy => ?_
        rcases (hrt T x y).1 (hl y hy).1 with h | ⟨rfl, -⟩
        · exact ⟨h, (hl y hy).2⟩
        · exact absurd hy hxl
    · refine hmain l hnd fun y hy => ?_
      rcases (hrt T x y).1 (hl y hy).1 with h | ⟨-, R, hR, hle, -⟩
      · exact ⟨h, (hl y hy).2⟩
      · exact absurd hle (hok.atMost a k T b hcl0 hT R hR)
  | allRight a T c =>
    intro x hx y hy
    rcases (hrt T x y).1 hy with h | ⟨rfl, R, hR, hle, hs⟩
    · exact hsat (.allRight (oldN _ a) T (oldN _ c)) List.mem_cons_self x hx y h
    · have hm : SRIQ.Clause.gci [oldN _ a, sN _ R] [oldN _ c] ∈
          encObj (SRIQD.objPart (dbase O)) lam irr i (.allRight a T c) := by
        refine List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨R, hR, ?_⟩)
        rw [if_pos (SROIQ.Proc.leB_iff.2 hle)]
      obtain ⟨c', hc', h'⟩ := hsat _ hm x (by simp [show F.c (oldN _ a) x from hx, hs])
      simp only [List.mem_singleton] at hc'
      subst hc'; exact h'

include hok hF hL in
theorem downS_self_loopFree : ∀ sc ∈ SC, satS (downS F lam).toInterp sc := by
  intro sc hsc
  have hsat := sat_of_mem hF (mem_objCls.2 (Or.inr (Or.inr (Or.inl (List.mem_map.2 ⟨sc, hsc, rfl⟩)))))
  have hrole := hok.self sc hsc
  cases sc with
  | selfR body R =>
    intro x hx
    obtain ⟨b, hb, hbx⟩ := hsat x (by
      simp only [selfCl, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact hx)
    simp only [List.mem_singleton] at hb
    subst hb
    exact (downS_rt hok hF R x x).2 (Or.inr ⟨rfl, (Lp_iff hok hF hrole).2 hbx⟩)
  | selfL R head =>
    intro x hx
    rcases (downS_rt hok hF R x x).1 hx with h | ⟨-, h⟩
    · exact absurd h (hL _ hrole x)
    · obtain ⟨b, hb, hbx⟩ := hsat x (by simpa [selfCl] using (Lp_iff hok hF hrole).1 h)
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact ⟨b', hb', hbx⟩

end Down

theorem encSelf_down_loopFree {Θ : DataTheory (Fin q)} {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    {SC : List (SClause (Fin n) (Fin m))} {lam irr : List (RoleT (Fin m))}
    (hok : LamOK (SRIQD.objPart (dbase O)) SC lam irr) (hA : SRIQ.IsALCHIQ (SRIQD.objPart (dbase O)))
    (h : ConsistentDLF Θ (encSelfD O SC lam irr) lam) : ConsistentDS Θ O SC := by
  obtain ⟨D, V, hD, atom, hΘ, F, hFm, hn, hL⟩ := h
  rw [dnoms_encSelfD] at hn
  obtain ⟨hFo, hFd⟩ := SRIQD.models_iff.1 hFm
  rw [objPart_encSelfD] at hFo
  refine ⟨D, V, hD, atom, hΘ, downS F lam, SRIQD.models_iff.2 ⟨downS_obj_loopFree hok hFo hL hA,
    fun cl hcl y => ?_⟩, fun a ha => ?_, downS_self_loopFree hok hFo hL⟩
  · cases hl : SRIQD.Proc.liftData (kF n m (SRIQD.objPart (dbase O)).length) cl with
    | none =>
      cases cl <;> simp only [SRIQD.Proc.liftData, reduceCtorEq] at hl
      trivial
    | some cl' =>
      have hm : cl' ∈ dbase (encSelfD O SC lam irr) := by
        rw [dbase_encSelfD]
        exact List.mem_append_right _ (List.mem_filterMap.2 ⟨cl, hcl, hl⟩)
      exact (SRIQD.Proc.dLocal_liftData atom hl _ _).1 (hFd cl' hm y)
  · exact hn _ (mem_nomL.2 (Or.inl ⟨a, ha, rfl⟩))

theorem encSelf_up_loopFree {Θ : DataTheory (Fin q)} {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    {SC : List (SClause (Fin n) (Fin m))} {lam irr : List (RoleT (Fin m))}
    (hok : LamOK (SRIQD.objPart (dbase O)) SC lam irr) (hA : SRIQ.IsALCHIQ (SRIQD.objPart (dbase O)))
    (h : ConsistentDS Θ O SC) : ConsistentDLF Θ (encSelfD O SC lam irr) lam := by
  obtain ⟨D, V, hD, atom, hΘ, I, hI, hn, hS⟩ := h
  obtain ⟨x0⟩ := hD
  refine ⟨D, V, ⟨x0⟩, atom, hΘ, upS I (SRIQD.objPart (dbase O)) lam x0, ?_, ?_, ?_⟩
  · refine SRIQD.models_iff.2 ⟨?_, fun cl hcl y => ?_⟩
    · rw [objPart_encSelfD]
      exact upS_obj hok x0 hI hn hS hA
    · rw [dbase_encSelfD] at hcl
      rcases List.mem_append.1 hcl with h1 | h1
      · obtain ⟨cl0, -, rfl⟩ := List.mem_map.1 h1
        trivial
      · obtain ⟨cl0, h0, hl⟩ := List.mem_filterMap.1 h1
        refine (SRIQD.Proc.dLocal_liftData atom hl _ (fun u => I.d u y)).2 ?_
        have hc : (fun a => (upS I (SRIQD.objPart (dbase O)) lam x0).c (Fin.castAdd _ a) y) =
            fun a => I.c a y := funext fun a => propext (upS_old x0 _ a y)
        show SRIQD.dLocal atom
          (fun a => (upS I (SRIQD.objPart (dbase O)) lam x0).c (Fin.castAdd _ a) y)
          (fun u => I.d u y) cl0
        rw [hc]
        exact (SRIQD.models_iff.1 hI).2 cl0 h0 y
  · intro a ha
    rw [dnoms_encSelfD, mem_nomL] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · obtain ⟨x, hx⟩ := hn b hb
      exact ⟨x, fun y => (upS_old x0 _ b y).trans (hx y)⟩
    · exact ⟨x0, fun y => upS_star x0 _ y⟩

  · intro T hT x hx
    exact ((upS_rt hok x0 T x x).1 hx).2 ⟨rfl, hT⟩

theorem consistentDS_iff_encSelf_loopFree {Θ : DataTheory (Fin q)}
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    {SC : List (SClause (Fin n) (Fin m))} {lam irr : List (RoleT (Fin m))}
    (hok : LamOK (SRIQD.objPart (dbase O)) SC lam irr)
    (hA : SRIQ.IsALCHIQ (SRIQD.objPart (dbase O))) :
    ConsistentDS Θ O SC ↔ ConsistentDLF Θ (encSelfD O SC lam irr) lam :=
  ⟨encSelf_up_loopFree hok hA, encSelf_down_loopFree hok hA⟩

end ContextCalculus.SRIQN
#print axioms ContextCalculus.SRIQN.encSelf_up_loopFree
#print axioms ContextCalculus.SRIQN.encSelf_down_loopFree
#print axioms ContextCalculus.SRIQN.consistentDS_iff_encSelf_loopFree
