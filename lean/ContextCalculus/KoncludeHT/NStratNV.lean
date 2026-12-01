import ContextCalculus.KoncludeHT.NStrat
import ContextCalculus.KoncludeHT.NLazyNV

/-!
# Non-vacuity of the restricted new-nominal step

On the input of `NLazyNV` (individuals `o`, `p`; `(≤1 s⁻.C)(o)`,
`(∃r.C)(p)`, `C ⊑ ∃s.N`, `N ⊑ {o}`), the state reached after the generating
rules and the nominal rule has a blockable lateral candidate of `o`, so the
restricted step `RStep.ni` applies there, and its conversion branch creates
one nominal position.  The five steps before it (two generating rules, two
rule applications, the nominal rule) are steps of the restricted relation
too (`RStep.base`, `RStep.nom`); the reachability proved here is the one of
`NLazyNV` (through `NNext`).
-/

namespace ContextCalculus.KoncludeHT

open NS LazyNV

noncomputable section

open Classical

theorem ni_nonvacuous : ∃ S : NS, ∃ Gs : List NS,
    Relation.ReflTransGen (NNext tW clW) (NS.init aW [0, 1]) S ∧ NInv clW [0, 1] aW S ∧
    RStep tW clW S Gs ∧ ∃ S' ∈ Gs, nomC S' = nomC S + 1 := by
  obtain ⟨S, S', hr, hI, hst, -, hnom⟩ := lazyNN_nonvacuous
  cases hst with
  | base _ hk => have := hk S' (by simp); omega
  | @lazyNN x y s n r c p hx hl hs hp hnb hy2 hyx hc _ _ =>
      obtain ⟨i, hi⟩ := exists_fresh_niPos S.created x (clW.idxOf s)
      refine ⟨S, _, hr, hI, RStep.ni
        (ms := (S.alive.filter fun z => S.NIW tW.rias x r c z ∧ ¬ S.Neq y z).toList)
        (ws := (S.alive.filter fun z => S.NIW tW.rias x r c z).toList) hx hl hs hp hnb hy2 hyx hc
        ?_ ?_ hi, _, List.mem_append_right _ (List.mem_singleton_self _),
        convertW_nomC (niPos_length _ _ _) hi⟩
      · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1.1.2.1, h⟩⟩
      · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

theorem BaseOrNom.rnextC {T : XTerm} {cl : List XS} {S S' : NS} (h : BaseOrNom T cl S S') :
    RNextC T cl S S' := by
  rcases h.2 with ⟨Gs, hs, hm, hk⟩ | ⟨x, i, hx, hi, hn, hia, hne, rfl⟩
  · exact ⟨h.1, Gs, .base hs hk, hm⟩
  · exact ⟨h.1, _, .nom hx hi hn hia hne, List.mem_singleton_self _⟩

/-- **Non-vacuity of the restricted NI step, reachable through the
restricted relation itself**: the five steps before it (two generating
rules, two rule applications, the nominal rule) are clash-free `RStep`s. -/
theorem ni_nonvacuous_r : ∃ S : NS, ∃ Gs : List NS,
    Relation.ReflTransGen (RNextC tW clW) (NS.init aW [0, 1]) S ∧ NInv clW [0, 1] aW S ∧
    ¬ S.Clash tW.rias ∧ RStep tW clW S Gs ∧ ∃ S' ∈ Gs, nomC S' = nomC S + 1 := by
  obtain ⟨S, S', hr, hI, hnc, hst, -, hnom⟩ := lazyNN_nonvacuous'
  have hr' := hr.mono fun _ _ h => h.rnextC
  cases hst with
  | base _ hk => have := hk S' (by simp); omega
  | @lazyNN x y s n r c p hx hl hs hp hnb hy2 hyx hc _ _ =>
      obtain ⟨i, hi⟩ := exists_fresh_niPos S.created x (clW.idxOf s)
      refine ⟨S, _, hr', hI, hnc, RStep.ni
        (ms := (S.alive.filter fun z => S.NIW tW.rias x r c z ∧ ¬ S.Neq y z).toList)
        (ws := (S.alive.filter fun z => S.NIW tW.rias x r c z).toList) hx hl hs hp hnb hy2 hyx hc
        ?_ ?_ hi, _, List.mem_append_right _ (List.mem_singleton_self _),
        convertW_nomC (niPos_length _ _ _) hi⟩
      · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1.1.2.1, h⟩⟩
      · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

end

end ContextCalculus.KoncludeHT

