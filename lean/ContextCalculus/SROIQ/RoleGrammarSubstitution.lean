import ContextCalculus.SROIQ.Regular

/-! Substitution and derived-production transport for role-word grammars. -/
namespace ContextCalculus.SROIQ
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
variable {C1 C2 Role : Type} {O : Ontology C1 Role} {P : Ontology C2 Role}

private theorem substitute_sequence (ws : List (List (RoleT Role)))
    (body : List (RoleT Role)) (hl : ws.length = body.length)
    (ih : ∀ p ∈ ws.zip body, ∀ u, GenSeq O u p.1 → Gen O u p.2)
    (w : List (RoleT Role)) (hw : GenSeq O w ws.flatten) : GenSeq O w body := by
  induction ws generalizing body w with
  | nil =>
    cases body with
    | nil => exact hw
    | cons _ _ => simp at hl
  | cons u us ihu =>
    cases body with
    | nil => simp at hl
    | cons R body =>
      obtain ⟨x,y,rfl,hx,hy⟩ := genSeq_append_iff.1 hw
      exact genSeq_cons (ih (u,R) (by simp) x hx)
        (ihu body (by simpa using hl) (fun p hp => ih p (List.mem_cons_of_mem _ hp)) y hy)

/-- Replace each letter of a derived word by any word of that letter. -/
theorem gen_substitute {body : List (RoleT Role)} {R : RoleT Role}
    (h : Gen O body R) (w : List (RoleT Role)) (hw : GenSeq O w body) : Gen O w R := by
  induction h generalizing w with
  | letter hle => exact gen_mono (genSeq_single.1 hw) hle
  | rule ws hr hle hl hc ih =>
    exact gen_rule hr hle (substitute_sequence ws _ hl ih w hw)

private theorem hierarchy_derived
    (hchain : ∀ body S, Clause.chain body S ∈ O → Gen P body S)
    {R S : RoleT Role} (h : RoleLe O R S) : Gen P [R] S := by
  induction h with
  | refl => exact gen_self _
  | @tail S T h hs ih =>
    have hg : Gen P [S] T := by
      rcases hs with hs | hs
      · exact hchain _ _ (SRIQ.mem_sriPart.1 hs)
      · simpa [flipW] using gen_flip_of (hchain _ _ (SRIQ.mem_sriPart.1 hs))
    exact gen_substitute hg _ (genSeq_single.2 ih)

/-- A grammar may replace its productions by any derivable productions,
including flipped ones; the complete generated language transports. -/
theorem gen_of_derived_chains
    (hchain : ∀ body S, Clause.chain body S ∈ O → Gen P body S)
    {w : List (RoleT Role)} {R : RoleT Role} (h : Gen O w R) : Gen P w R := by
  induction h with
  | letter hle => exact hierarchy_derived hchain hle
  | @rule T G body ws hr hle hl hc ih =>
    have hp : Gen P body T := by
      rcases (mem_rules.1 hr).2 with hh | hh
      · exact hchain body T hh
      · simpa using gen_flip_of (hchain _ _ hh)
    have hg := gen_substitute hp ws.flatten ⟨ws,hl,ih,rfl⟩
    exact gen_substitute (hierarchy_derived hchain hle) _ (genSeq_single.2 hg)
end ContextCalculus.SROIQ
#print axioms ContextCalculus.SROIQ.gen_substitute
#print axioms ContextCalculus.SROIQ.gen_of_derived_chains
