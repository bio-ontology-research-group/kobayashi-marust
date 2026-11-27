import ContextCalculus.SRIQN.ModelGuidedCompleteness

/-! Finite-core reindexing preserves supports, their multiplicities, and
nominal uniqueness. It connects the constructed core to the `Fin k`
carrier used by executable certificate and search procedures. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Nbr flipL nbrs)
open Classical
variable {CName Role K J : Type}
variable [DecidableEq CName] [DecidableEq Role] [Fintype K] [Fintype J]

noncomputable def reindexRec (e : K ≃ J) (ρ : RecN CName Role K) : RecN CName Role J :=
  (ρ.1, match ρ.2 with
    | .inl p => .inl p
    | .inr (c, L) => .inr (e c, L))

/-- Reindexing enumerates the same core entries, in possibly another order. -/
theorem cEntries_reindex_perm (e : K ≃ J) (ty : K → Finset CName)
    (ce : K → Finset (RoleT Role)) :
    (cEntries ty ce).Perm (cEntries (fun d => ty (e.symm d)) (fun d => ce (e.symm d))) := by
  let xs := (Finset.univ.filter fun c : K => ce c ≠ ∅).toList
  let ys := (Finset.univ.filter fun d : J => ce (e.symm d) ≠ ∅).toList
  have hp : xs.Perm (ys.map e.symm) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map e.symm.injective)).2
    intro c
    simp only [xs, ys, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map]
    constructor
    · intro hc
      exact ⟨e c, by simpa using hc, e.symm_apply_apply c⟩
    · rintro ⟨d, hd, rfl⟩; exact hd
  simpa only [cEntries, xs, ys, List.map_map, Function.comp_def] using
    hp.map (fun c => (ce c, ty c))

theorem supportsN_reindex (B : SRIQ.Ontology CName Role) (N : List CName)
    (ty : K → Finset CName) (e : K ≃ J) {G : Set (RecN CName Role K)}
    {ρ : RecN CName Role K} {ce : K → Finset (RoleT Role)} {C : List (Nbr CName Role)}
    (h : SupportsN B N ty G ρ ce C) :
    SupportsN B N (fun d => ty (e.symm d)) (reindexRec e '' G) (reindexRec e ρ)
      (fun d => ce (e.symm d)) C := by
  refine ⟨h.noNom, ?_, fun d => h.unc (e.symm d), ?_, ?_⟩
  · intro d L hd
    cases hρ : ρ.2 with
    | inl p => simp [reindexRec, hρ] at hd
    | inr p =>
        obtain ⟨c, L'⟩ := p
        simp only [reindexRec, hρ, Sum.inr.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        simpa using h.anchor c L' hρ
  · have hp : parentE (fun d => ty (e.symm d)) (reindexRec e ρ).2 = parentE ty ρ.2 := by
      cases hρ : ρ.2 with
      | inl p => simp [reindexRec, hρ, parentE]
      | inr p => rcases p with ⟨c,L⟩; simp [reindexRec, hρ, parentE]
    rw [hp]
    exact starOK_perm' ((List.Perm.cons _ (cEntries_reindex_perm e ty ce)).append_right C) h.star
  · intro x hx
    exact ⟨childRecN ρ.1 x, h.kids x hx, rfl⟩

theorem goodN_reindex (B : SRIQ.Ontology CName Role) (N : List CName)
    (ty : K → Finset CName) (e : K ≃ J) {ρ : RecN CName Role K}
    (h : GoodN B N ty ρ) : GoodN B N (fun d => ty (e.symm d)) (reindexRec e ρ) := by
  obtain ⟨G, hρ, hs⟩ := h
  refine ⟨reindexRec e '' G, ⟨ρ, hρ, rfl⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨⟨ce,C⟩, hc⟩ := hs σ hσ
  exact ⟨(fun d => ce (e.symm d), C), supportsN_reindex B N ty e hc⟩

noncomputable def RealisationN.reindex {B : SRIQ.Ontology CName Role} {N : List CName}
    (r : RealisationN B N K) (e : K ≃ J) : RealisationN B N J where
  ty d := r.ty (e.symm d)
  lab c d := r.lab (e.symm c) (e.symm d)
  symm c d := r.symm _ _
  nom a ha := by
    obtain ⟨c, hc, hu⟩ := r.nom a ha
    refine ⟨e c, by simpa using hc, ?_⟩
    intro d hd
    have heq := hu (e.symm d) hd
    exact e.symm.injective (by simpa using heq)
  kids d := by
    obtain ⟨C, hstar, hkids⟩ := r.kids (e.symm d)
    refine ⟨C, ?_, ?_⟩
    · exact starOK_perm' ((cEntries_reindex_perm e r.ty (r.lab (e.symm d))).append_right C) hstar
    · intro x hx
      simpa [reindexRec, anchorRec] using goodN_reindex B N r.ty e (hkids x hx)

variable [Fintype CName] [Fintype Role]

/-- General nominal completeness over the exact finite carrier accepted
by the certificate checker. -/
theorem general_nominal_complete {O : Ontology CName Role} (hc : ConsistentN O) :
    ∃ k, 0 < k ∧ k ≤ nominalCoreBound O ∧
      Nonempty (RealisationN (basePart O) (noms O) (Fin k)) := by
  obtain ⟨D, hD, I, hI⟩ := hc
  letI := hD
  obtain ⟨roots, hpos, hb, ⟨r⟩⟩ := model_has_bounded_realisation I hI
  exact ⟨roots.card, hpos, hb, ⟨r.reindex roots.equivFin⟩⟩

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.RealisationN.reindex
#print axioms ContextCalculus.SRIQN.general_nominal_complete
