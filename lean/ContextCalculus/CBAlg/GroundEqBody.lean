import ContextCalculus.CBAlg.GroundEqSound

/-!
# H5 (d): the body-free part of a ground state (generic part)

The definitions and closure lemmas of `GroundEqNBody` that do not depend on
the merged model: `NoBody`, `noBody`, the rules keep body atoms, and
`kclosedC_noBody`, `khyp_noBody`, `kforest_noBody`.  Split off so that
`GroundEqRun` (whose ground context, since the forty-sixth session, also
holds the hypothesis clauses offered by successor contexts) can read its
state out through the body-free part.
-/

namespace ContextCalculus.CBAlg.GroundEqNBody

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM GroundEqC GroundEqForest

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- No ground atom in the body (equations may occur there). -/
def NoBody (c : KC F Con Rol Ind) : Prop := ∀ x, KA.a x ∉ c.neg

open Classical in
/-- The body-free part of a ground state. -/
noncomputable def noBody (KS : Finset (KC F Con Rol Ind)) : Finset (KC F Con Rol Ind) :=
  KS.filter NoBody

theorem mem_noBody {KS : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind} :
    c ∈ noBody KS ↔ c ∈ KS ∧ NoBody c := by
  classical
  unfold noBody; exact Finset.mem_filter

theorem noBody_sub (KS : Finset (KC F Con Rol Ind)) : noBody KS ⊆ KS :=
  fun _ h => (mem_noBody.1 h).1

theorem noBody_of_sub {c d : KC F Con Rol Ind} (h : d.neg ⊆ c.neg) (hc : NoBody c) : NoBody d :=
  fun x hx => hc x (h hx)

/-- A subsumer of a body-free clause is body-free. -/
theorem subsumed_noBody {KS : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind}
    (h : SubsumedK c KS) (hc : NoBody c) : SubsumedK c (noBody KS) := by
  obtain ⟨d, hd, hn, hp⟩ := h
  exact ⟨d, mem_noBody.2 ⟨hd, noBody_of_sub hn hc⟩, hn, hp⟩

theorem subsumedK_mono {KS KS' : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind}
    (hK : KS ⊆ KS') (h : SubsumedK c KS) : SubsumedK c KS' := by
  obtain ⟨d, hd, hn, hp⟩ := h
  exact ⟨d, hK hd, hn, hp⟩

/-! ## The rules keep body atoms -/

section Rules

variable {tr : GT F Ind → ℕ}

theorem oriK_ne_a (s t : GT F Ind) (x : GA F Con Rol Ind) : KA.a x ≠ oriK tr s t := by
  simp [oriK]

theorem noBody_supPK {c₀ c : KC F Con Rol Ind} (h₀ : NoBody c₀) (h : NoBody c) (s t u : GT F Ind) :
    NoBody (supPK tr c₀ c s t u) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · exact h₀ x h'
  · exact h x h'

theorem noBody_supNK {c₀ c : KC F Con Rol Ind} (h₀ : NoBody c₀) (h : NoBody c) (s t u : GT F Ind) :
    NoBody (supNK tr c₀ c s t u) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · exact h₀ x h'
  · split_ifs at h' with hut
    · exact h x (Finset.mem_of_mem_erase h')
    · rcases Finset.mem_insert.1 h' with h'' | h''
      · exact oriK_ne_a _ _ x h''
      · exact h x (Finset.mem_of_mem_erase h'')

theorem noBody_factK {c : KC F Con Rol Ind} (h : NoBody c) (s t t' : GT F Ind) :
    NoBody (factK tr c s t t') := by
  intro x hx
  rcases Finset.mem_insert.1 hx with h' | h'
  · exact oriK_ne_a _ _ x h'
  · exact h x h'

theorem noBody_supRK {c₀ c : KC F Con Rol Ind} (h₀ : NoBody c₀) (h : NoBody c) (s t : GT F Ind)
    (y : GA F Con Rol Ind) : NoBody (supRK c₀ c s t y) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · exact h₀ x h'
  · exact h x h'

theorem noBody_hypResK {o : Ind} {σ : ℕ → GT F Ind} {oc : OClauseE F Con Rol}
    {prem : OA F Con Rol → KC F Con Rol Ind} (h : ∀ a ∈ oc.body, NoBody (prem a)) :
    NoBody (hypResK tr o σ oc prem) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h'
    exact h a (List.mem_toFinset.1 ha) x hxa
  · obtain ⟨q, -, hq⟩ := List.mem_map.1 (List.mem_toFinset.1 h')
    exact oriK_ne_a _ _ x hq.symm

theorem noBody_predK {o : Ind} {k : F} {c : EqGlobal.GC F Con Rol} {K : Finset (GroundEqForest.LA F Con Rol)}
    {prem : GroundEqForest.LA F Con Rol → KC F Con Rol Ind} (h : ∀ a ∈ c.neg ∪ K, NoBody (prem a)) :
    NoBody (predK o k c K prem) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  exact h a ha x hxa

end Rules

/-! ## The closure conditions pass to the body-free part -/

section Closure

variable {tr : GT F Ind → ℕ} {lr : Bool × EqPred.MA (GT F Ind) (GP Con Rol Ind) → ℕ}
  {KS : Finset (KC F Con Rol Ind)}

/-- **KM's Eq rules keep the body-free part closed.** -/
theorem kclosedC_noBody (h : KClosedC tr lr KS) : KClosedC tr lr (noBody KS) := by
  refine ⟨fun c₀ h₀ c hc s t u m₀ m hne => ?_, fun c₀ h₀ c hc s t u m₀ m => ?_,
    fun c hc s t t' m hm hne => ?_, fun c₀ h₀ c hc s t x m₀ m hon => ?_⟩
  · rw [mem_noBody] at h₀ hc
    exact subsumed_noBody (h.supP c₀ h₀.1 c hc.1 s t u m₀ m hne) (noBody_supPK h₀.2 hc.2 s t u)
  · rw [mem_noBody] at h₀ hc
    exact subsumed_noBody (h.supN c₀ h₀.1 c hc.1 s t u m₀ m) (noBody_supNK h₀.2 hc.2 s t u)
  · rw [mem_noBody] at hc
    exact subsumed_noBody (h.fact c hc.1 s t t' m hm hne) (noBody_factK hc.2 s t t')
  · rw [mem_noBody] at h₀ hc
    exact subsumed_noBody (h.supR c₀ h₀.1 c hc.1 s t x m₀ m hon) (noBody_supRK h₀.2 hc.2 s t x)

/-- **Hyper keeps the body-free part closed.** -/
theorem khyp_noBody {O : List (OClauseE F Con Rol)} (h : KHypClosed tr lr O KS) :
    KHypClosed tr lr O (noBody KS) := by
  intro o oc hoc σ prem hprem hne
  have hp : ∀ a ∈ oc.body, prem a ∈ KS ∧ NoBody (prem a) := fun a ha => mem_noBody.1 (hprem a ha).1
  exact subsumed_noBody (h o oc hoc σ prem (fun a ha => ⟨(hp a ha).1, (hprem a ha).2⟩) hne)
    (noBody_hypResK fun a ha => (hp a ha).2)

/-- **The exchange with the successor contexts keeps the body-free part
closed.** -/
theorem kforest_noBody {Ctx : Type} {st : EqGlobal.CS F Con Rol Ctx} {gsucc : Ind → F → Option Ctx}
    (h : KForestClosed tr lr st gsucc KS) : KForestClosed tr lr st gsucc (noBody KS) := by
  refine ⟨fun c hc o k x m hx => h.succ c (noBody_sub KS hc) o k x m hx,
    fun c hc o B m k v hv => h.offer c (noBody_sub KS hc) o B m k v hv,
    fun o k v hv c hc hI prem hprem hinj => ?_, fun o k v hv a ha => ?_⟩
  · have hp : ∀ a ∈ c.neg ∪ st.core v, prem a ∈ KS ∧ NoBody (prem a) :=
      fun a ha => mem_noBody.1 (hprem a ha).1
    exact subsumed_noBody (h.pred o k v hv c hc hI prem (fun a ha => ⟨(hp a ha).1, (hprem a ha).2⟩) hinj)
      (noBody_predK fun a ha => (hp a ha).2)
  · exact subsumed_noBody (h.core o k v hv a ha) (fun x hx => Finset.notMem_empty _ hx)


end Closure

end ContextCalculus.CBAlg.GroundEqNBody
