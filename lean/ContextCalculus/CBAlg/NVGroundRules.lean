import ContextCalculus.CBAlg.GroundRules
import ContextCalculus.CBAlg.NVRedirectInv

/-!
# Non-vacuity of `inv_of_rules`

The element `w` of `NVRedirect` / `NVRedirectInv` (`A ⊑ ∃r.({o} ⊓ (B ⊔ C))`,
`{o} ⊑ ∀r⁻.D`, `o ∈ C`), its extended clauses `SEw`, and the ground
context's clauses in `w`'s coordinates: the r-Succ hypotheses of `A(x)`,
`D(x)`, `r(x, o)`, the Hyper conclusion `{o}(o) ∧ r(x, o) → D(x)` of the
inverse universal with the centre at `o`, and `A(o) → ⊥`.  r-Succ, Hyper and
r-Pred closure hold, and `inv_of_rules` gives `RealOK.inv` at `w` from the
separate rules.
-/

namespace ContextCalculus.CBAlg.NVGroundRules

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.NVRedirect
  ContextCalculus.CBAlg.NVRedirectInv ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules

def cInst : PClause NVRedirect.XAn := ⟨{.g 0 (), .ro () ()}, {.l (.cx 4)}⟩

def Sr : Finset (PClause NVRedirect.XAn) :=
  {hypA (.l (.cx 3)), hypA (.l (.cx 4)), hypA (.ro () ()), cInst, ⟨{.g 3 ()}, ∅⟩}

def ltF : NVRedirect.XAn → NVRedirect.XAn → Prop := fun _ _ => False

theorem rsucc : RSuccCl ltF (fun _ => False) TrigX SEw Sr := by
  intro c hc a ht hmax _
  have hpos := hmax.1
  simp only [SEw, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [unitX, Finset.mem_singleton, Finset.notMem_empty] at hpos
  all_goals first
    | (subst hpos; simp only [TrigX] at ht; done)
    | (subst hpos; simp [Sr])

/-- r-Pred of a hypothesis is subsumed by its premise. -/
theorem rpred_hyp {S : Finset (PClause NVRedirect.XAn)} {a : NVRedirect.XAn} {prem : NVRedirect.XAn → PClause NVRedirect.XAn}
    (hp : prem a ∈ S) (_ha : a ∈ (prem a).pos) (hf : ¬ IsG a) :
    SubX' (resA IsG (hypA a).neg (hypA a).pos prem) S := by
  refine ⟨prem a, hp, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [resA, hypA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_singleton]
    exact Or.inr ⟨a, ⟨rfl, hf⟩, hx⟩
  · simp only [resA, hypA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_singleton, Finset.mem_erase]
    by_cases hxa : x = a
    · exact Or.inr hxa
    · exact Or.inl ⟨a, ⟨rfl, hf⟩, hxa, hx⟩

theorem prem_ro {prem : NVRedirect.XAn → PClause NVRedirect.XAn} (hp : prem (.ro () ()) ∈ SEw)
    (ha : (.ro () ()) ∈ (prem (.ro () ())).pos) : prem (.ro () ()) = unitX (.ro () ()) := by
  generalize prem (.ro () ()) = d at hp ha
  simp only [SEw, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [unitX] at ha ⊢

theorem rpred : RPredCl IsG ltF (fun _ => False) SEw Sr := by
  intro d hd prem hp
  simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact rpred_hyp (hp _ (by simp [hypA]) (by simp [IsG])).1
      (hp _ (by simp [hypA]) (by simp [IsG])).2.1.1 (by simp [IsG])
  · exact rpred_hyp (hp _ (by simp [hypA]) (by simp [IsG])).1
      (hp _ (by simp [hypA]) (by simp [IsG])).2.1.1 (by simp [IsG])
  · exact rpred_hyp (hp _ (by simp [hypA]) (by simp [IsG])).1
      (hp _ (by simp [hypA]) (by simp [IsG])).2.1.1 (by simp [IsG])
  · have h := hp (.ro () ()) (by simp [cInst]) (by simp [IsG])
    have he := prem_ro h.1 h.2.1.1
    refine ⟨⟨{.g 0 ()}, {.l (.cx 4)}⟩, by simp [SEw], fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Finset.mem_singleton] at hx; subst hx
      simp [resA, cInst, IsG]
    · simp only [Finset.mem_singleton] at hx; subst hx
      simp [resA, cInst]
  · exact ⟨⟨{.g 3 ()}, ∅⟩, by simp [SEw], fun x hx => by
      simp only [Finset.mem_singleton] at hx; subst hx; simp [resA, IsG], by simp⟩

theorem prem_ro_r {prem : NVRedirect.XAn → PClause NVRedirect.XAn} (hp : prem (.ro () ()) ∈ Sr)
    (ha : (.ro () ()) ∈ (prem (.ro () ())).pos) : prem (.ro () ()) = hypA (.ro () ()) := by
  generalize prem (.ro () ()) = d at hp ha
  simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [hypA, cInst] at ha ⊢

theorem hyper : ∀ oc ∈ O, ∀ o : Unit, HyperCl IsG ltF Sr (oc.body.map (invX o)).toFinset
    (oc.head.map (invX o)).toFinset := by
  intro oc hoc o prem hp
  cases o
  simp only [O, List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  rotate_left 3
  · have h := hp (.ro () ()) (by simp [c4, invX]) (by simp [IsG])
    have he := prem_ro_r h.1 h.2.1
    refine ⟨cInst, by simp [Sr], fun x hx => ?_, fun x hx => ?_⟩
    · simp only [cInst, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [resA, IsG, invX, c4]
      · simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
        exact Or.inr ⟨.ro () (), ⟨by simp [invX, c4], by simp [IsG]⟩, by rw [he]; simp [hypA]⟩
    · simp only [cInst, Finset.mem_singleton] at hx; subst hx
      simp [resA, invX, c4]
  all_goals exact ⟨⟨{.g 3 ()}, ∅⟩, by simp [Sr], by
    intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    simp [resA, IsG, invX, c1, c2, c3], by simp⟩

/-- **Non-vacuity.**  `inv_of_rules` applies to `w`. -/
theorem nv_inv_rules :
    ∀ oc ∈ O, ∀ o : Unit, (∀ a ∈ oc.body, rN.V false (invX o a)) →
      ∃ a ∈ oc.head, rN.V false (invX o a) :=
  inv_of_rules (ltr := ltF) (fun _ => id) rsucc hyper rpred ⟨sat_w, supp_w⟩ (fun _ h => h.elim)

end ContextCalculus.CBAlg.NVGroundRules
