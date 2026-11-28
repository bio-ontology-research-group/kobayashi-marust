import ContextCalculus.KoncludeHT.KPortN

/-!
# Non-vacuity of the port search with nominals

`kportN_gen_nonvacuous`: from the initial state of the ABox `a : ∃R.A`, the
generating step of `KPStepN` (Konclude's test as the blocking, the ancestor
guard) applies at the individual, for every terminology and closure list;
`nkB_anc` (in `KPortN`) gives the blocking hypothesis of the termination and
soundness theorems.
-/

namespace ContextCalculus.KoncludeHT

open NS

def aExN : XABox := ⟨[(0, .some ⟨0, false⟩ (.atom 0))], [], []⟩

theorem kportN_gen_nonvacuous (T : XTerm) (cl : List XS) :
    ∃ Gs, KPStepN (nkB T) T cl (NS.init aExN [0]) Gs := by
  have hal : (NS.init aExN [0]).alive = {indPos 0} := by simp [NS.init]
  have hlab : (NS.init aExN [0]).label (indPos 0) =
      {⟨.nom 0, false⟩, ⟨.some ⟨0, false⟩ (.atom 0), false⟩} := by
    ext s; simp [NS.init, aExN]
  have hlen : (indPos 0).length = 1 := rfl
  have short : ∀ v : QNode, v <+: indPos 0 → v ≠ [] → v = indPos 0 := by
    intro v hv hne
    have h1 := hv.length_le
    have h2 : v.length ≠ 0 := by simpa using hne
    exact hv.eq_of_length (by rw [hlen] at h1 ⊢; omega)
  obtain ⟨g, hg⟩ := exists_fresh_gen (NS.init aExN [0]).created (indPos 0)
    (cl.idxOf ⟨.some ⟨0, false⟩ (.atom 0), false⟩) 1
  refine ⟨_, KPStepN.gen (x := indPos 0) (s := ⟨.some ⟨0, false⟩ (.atom 0), false⟩) (n := 1)
    (r := ⟨0, false⟩) (f := ⟨.atom 0, false⟩) g ?_ ?_ (by simp [hal]) ?_ (by simp [hlab])
    (by simp [XS.genPart, XS.exFiller]) ?_ hg⟩
  · rintro ⟨x, hx, h⟩
    simp only [hal, Finset.mem_singleton] at hx; subst hx
    rw [hlab] at h
    simp [NS.Neq, NS.init, aExN, XS.atMostPart] at h
  · intro v hv hne hn; exact absurd (short v hv hn) hne
  · rintro ⟨z, hz, w, hw, hw2, -⟩
    have h1 := hz.length_le; have h2 := hw.length_le
    rw [List.length_dropLast] at h2; rw [hlen] at h1; omega
  · rintro ⟨zs, -, hzl, hall, -⟩
    obtain ⟨z, hz⟩ : ∃ z, z ∈ zs := List.exists_mem_of_length_pos (by omega)
    obtain ⟨⟨⟨-, hza, hn⟩, -⟩, -⟩ := hall z hz
    simp only [hal, Finset.mem_singleton] at hza; subst hza
    rcases hn with ⟨k, hk, -⟩ | ⟨k, hk, -⟩ | ⟨r', hr', -⟩ | ⟨-, r', hr', -⟩
    · have := congrArg List.length hk; simp at this
    · have := congrArg List.length hk; simp at this
    · simp [NS.init, aExN] at hr'
    · rw [hlab] at hr'; simp at hr'

end ContextCalculus.KoncludeHT
