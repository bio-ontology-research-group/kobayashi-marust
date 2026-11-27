import ContextCalculus.SROIQ.Regular

/-! The role-word grammar depends only on chain clauses. This permits an
exact finite recognizer to be reused with arbitrary concept constraints. -/
namespace ContextCalculus.SROIQ
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
variable {C1 C2 Role : Type} {O : Ontology C1 Role} {P : Ontology C2 Role}

private theorem roleLe_of_chains
    (hchain : ∀ body S, Clause.chain body S ∈ O → Clause.chain body S ∈ P)
    {R S : RoleT Role} (h : RoleLe O R S) : RoleLe P R S := by
  induction h with
  | refl => exact .refl
  | @tail S T h hst ih =>
    apply ih.trans
    rcases hst with hs | hs
    · exact SRIQ.roleLe_single (hchain _ _ (SRIQ.mem_sriPart.1 hs))
    · simpa using SRIQ.roleLe_flip (SRIQ.roleLe_single (hchain _ _ (SRIQ.mem_sriPart.1 hs)))

theorem gen_of_chains
    (hchain : ∀ body S, Clause.chain body S ∈ O → Clause.chain body S ∈ P)
    {w : List (RoleT Role)} {R : RoleT Role} (h : Gen O w R) : Gen P w R := by
  induction h with
  | letter hle => exact .letter (roleLe_of_chains hchain hle)
  | @rule T G body ws hr hle hl hc ih =>
    have hr' : (T,body) ∈ rules P := by
      rcases mem_rules.1 hr with ⟨hlen,hm | hm⟩
      · exact mem_rules.2 ⟨hlen,Or.inl (hchain _ _ hm)⟩
      · exact mem_rules.2 ⟨hlen,Or.inr (hchain _ _ hm)⟩
    exact .rule ws hr' (roleLe_of_chains hchain hle) hl ih

theorem gen_iff_of_chains
    (hchain : ∀ body S, Clause.chain body S ∈ O ↔ Clause.chain body S ∈ P)
    (w : List (RoleT Role)) (R : RoleT Role) : Gen O w R ↔ Gen P w R :=
  ⟨gen_of_chains (fun body S => (hchain body S).1),
   gen_of_chains (fun body S => (hchain body S).2)⟩
end ContextCalculus.SROIQ
#print axioms ContextCalculus.SROIQ.gen_of_chains
#print axioms ContextCalculus.SROIQ.gen_iff_of_chains
