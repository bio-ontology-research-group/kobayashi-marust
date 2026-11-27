import ContextCalculus.SROIQ.AutomatonFin

/-! Canonical role representatives, with original role relations retained.
Equivalent names at recursive chain positions become literally equal, as
required by finite role-grammar compilation. Both directions preserve the
whole interpretation; aliases remain connected by explicit inclusions. -/
namespace ContextCalculus.SROIQ.RoleEquivalenceNormalize
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology RoleLe satClause models)
open Proc (RT)
variable {n m : Nat} {D : Type}

private theorem find_exists (O : Ontology (Fin n) (Fin m)) (R : RT m) :
    ∃ S, (Proc.allRT m).find? (Proc.eqvB O R) = some S := by
  cases h : (Proc.allRT m).find? (Proc.eqvB O R) with
  | some S => exact ⟨S,rfl⟩
  | none =>
    have hf := List.find?_eq_none.1 h R (Proc.mem_allRT R)
    exact (hf (Proc.eqvB_iff.2 ⟨.refl,.refl⟩)).elim

def representative (O : Ontology (Fin n) (Fin m)) (R : RT m) : RT m :=
  ((Proc.allRT m).find? (Proc.eqvB O R)).getD R

theorem representative_eqv (O : Ontology (Fin n) (Fin m)) (R : RT m) :
    Eqv O R (representative O R) := by
  obtain ⟨S,hS⟩ := find_exists O R
  simpa [representative,hS] using Proc.eqvB_iff.1 (List.find?_some hS)

theorem representative_eq {O : Ontology (Fin n) (Fin m)} {R S : RT m} (h : Eqv O R S) :
    representative O R = representative O S := by
  have hp : Proc.eqvB O R = Proc.eqvB O S := by
    funext T
    apply Bool.eq_iff_iff.2
    rw [Proc.eqvB_iff,Proc.eqvB_iff]
    exact ⟨fun ⟨hRT,hTR⟩ => ⟨h.2.trans hRT,hTR.trans h.1⟩,
      fun ⟨hST,hTS⟩ => ⟨h.1.trans hST,hTS.trans h.2⟩⟩
  obtain ⟨T,hT⟩ := find_exists O S
  simp [representative,hp,hT]

def mapRoles (f : RT m → RT m) : Clause (Fin n) (Fin m) → Clause (Fin n) (Fin m)
  | .gci a b => .gci a b
  | .exRight a R b => .exRight a (f R) b
  | .allRight a R b => .allRight a (f R) b
  | .atLeast a k R b => .atLeast a k (f R) b
  | .atMost a k R b => .atMost a k (f R) b
  | .chain body R => .chain (body.map f) (f R)

def links (O : Ontology (Fin n) (Fin m)) : Ontology (Fin n) (Fin m) :=
  (Proc.allRT m).flatMap fun R =>
    [.chain [R] (representative O R), .chain [representative O R] R]

def normalize (O : Ontology (Fin n) (Fin m)) : Ontology (Fin n) (Fin m) :=
  O.map (mapRoles (representative O)) ++ links O

private theorem path_map (I : Interp D (Fin n) (Fin m)) (f : RT m → RT m)
    (h : ∀ R x y, I.rt (f R) x y ↔ I.rt R x y) :
    ∀ body x y, I.path (body.map f) x y ↔ I.path body x y
  | [],_,_ => Iff.rfl
  | R::body,x,y => by simp only [List.map_cons,Interp.path,h,path_map I f h body]

private theorem sat_map (I : Interp D (Fin n) (Fin m)) (f : RT m → RT m)
    (h : ∀ R x y, I.rt (f R) x y ↔ I.rt R x y) (cl : Clause (Fin n) (Fin m)) :
    satClause I (mapRoles f cl) ↔ satClause I cl := by
  cases cl <;> simp only [mapRoles,satClause,h,path_map I f h]

theorem link_forward (O : Ontology (Fin n) (Fin m)) (R : RT m) :
    Clause.chain [R] (representative O R) ∈ normalize O := by
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨R,Proc.mem_allRT R,by simp⟩

theorem link_backward (O : Ontology (Fin n) (Fin m)) (R : RT m) :
    Clause.chain [representative O R] R ∈ normalize O := by
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨R,Proc.mem_allRT R,by simp⟩

/-- Every old concept and role has exactly its original interpretation. -/
theorem models_normalize_iff (I : Interp D (Fin n) (Fin m)) (O : Ontology (Fin n) (Fin m)) :
    models I (normalize O) ↔ models I O := by
  constructor
  · intro hI
    have hr : ∀ R x y, I.rt (representative O R) x y ↔ I.rt R x y := by
      intro R x y
      exact ⟨fun h => hI _ (link_backward O R) x y ((path_single I _ x y).2 h),
        fun h => hI _ (link_forward O R) x y ((path_single I _ x y).2 h)⟩
    intro cl hcl
    exact (sat_map I _ hr cl).1 (hI _ (List.mem_append_left _ (List.mem_map.2 ⟨cl,hcl,rfl⟩)))
  · intro hI
    have hr : ∀ R x y, I.rt (representative O R) x y ↔ I.rt R x y := by
      intro R x y
      exact ⟨SRIQ.roleLe_sound hI (representative_eqv O R).2 x y,
        SRIQ.roleLe_sound hI (representative_eqv O R).1 x y⟩
    intro cl hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    · obtain ⟨old,hold,rfl⟩ := List.mem_map.1 hcl
      exact (sat_map I _ hr old).2 (hI old hold)
    · obtain ⟨R,_,hcl⟩ := List.mem_flatMap.1 hcl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hcl
      rcases hcl with rfl | rfl
      · intro x y h; exact (hr R x y).2 ((path_single I R x y).1 h)
      · intro x y h; exact (hr R x y).1 ((path_single I _ x y).1 h)

private theorem chain_to_old {O : Ontology (Fin n) (Fin m)} {R S : RT m}
    (h : Clause.chain [R] S ∈ normalize O) : RoleLe O R S := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨cl,hcl,he⟩ := List.mem_map.1 h
    cases cl <;> simp only [mapRoles,Clause.chain.injEq,reduceCtorEq] at he
    rename_i body T
    obtain ⟨hbody,hT⟩ := he
    have hlen : body.length = 1 := by simpa using congrArg List.length hbody
    obtain ⟨U,rfl⟩ := List.length_eq_one_iff.1 hlen
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hbody
    subst R; subst S
    exact (representative_eqv O U).2.trans
      ((SRIQ.roleLe_single hcl).trans (representative_eqv O T).1)
  · obtain ⟨T,_,h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Clause.chain.injEq,
      List.cons.injEq,and_true] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (representative_eqv O _).1
    · exact (representative_eqv O _).2

private theorem chain_to_new {O : Ontology (Fin n) (Fin m)} {R S : RT m}
    (h : Clause.chain [R] S ∈ O) : RoleLe (normalize O) R S := by
  have hm : Clause.chain [representative O R] (representative O S) ∈ normalize O :=
    List.mem_append_left _ (List.mem_map.2 ⟨_,h,rfl⟩)
  exact (SRIQ.roleLe_single (link_forward O R)).trans
    ((SRIQ.roleLe_single hm).trans (SRIQ.roleLe_single (link_backward O S)))

/-- Hierarchy equivalence classes and strict inclusions are unchanged. -/
theorem roleLe_normalize_iff {O : Ontology (Fin n) (Fin m)} {R S : RT m} :
    RoleLe (normalize O) R S ↔ RoleLe O R S := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hs ih =>
      apply ih.trans
      rcases hs with hs | hs
      · exact chain_to_old (SRIQ.mem_sriPart.1 hs)
      · simpa using SRIQ.roleLe_flip (chain_to_old (SRIQ.mem_sriPart.1 hs))
  · intro h
    induction h with
    | refl => exact .refl
    | tail h hs ih =>
      apply ih.trans
      rcases hs with hs | hs
      · exact chain_to_new (SRIQ.mem_sriPart.1 hs)
      · simpa using SRIQ.roleLe_flip (chain_to_new (SRIQ.mem_sriPart.1 hs))
end ContextCalculus.SROIQ.RoleEquivalenceNormalize
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.representative_eqv
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.representative_eq
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.models_normalize_iff
#print axioms ContextCalculus.SROIQ.RoleEquivalenceNormalize.roleLe_normalize_iff
