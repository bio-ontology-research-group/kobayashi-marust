import ContextCalculus.CBAlg.FrontCheckQ

/-!
# Non-vacuity of `FrontCheckQ.frontOKQ`

`nvQ`: the source constraint `A ⊑ ≤1 r.⊤` (`A` = 0) and KM's clauses for it:
`A(x) → Q(x)`, `→ P(x)` (the definers `Q` = 1 read as `A`, `P` = 2 read as
`⊤`) and the schema `Q(x) ∧ r(x,z₀) ∧ r(x,z₁) ∧ P(z₀) ∧ P(z₁) → z₀ ≈ z₁`.
`frontOKQ` accepts it (`nv_frontOKQ`), so `front_entailsQ` applies.
-/

namespace ContextCalculus.CBAlg.FrontCheck.NVQ

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal

def nvQ : FInQ (Fin 1) (Fin 3) (Fin 1) where
  t := { fi := { S := #[]
                 O := #[⟨[.cx 0], [.cx 1]⟩, ⟨[], [.cx 2]⟩]
                 psi := fun c => if c = 1 then some (.atom 0) else if c = 2 then some .top else none
                 owner := fun _ => none
                 shint := #[[], []]
                 chint := #[]
                 fuel := 4 }
         OE := [⟨[.cx 0], [.cx 1], [], []⟩, ⟨[], [.cx 2], [], []⟩,
           ⟨[.cx 1, .out 0 (.z 0), .out 0 (.z 1), .cn 2 (.z 0), .cn 2 (.z 1)], [], [(.z 0, .z 1)], []⟩]
         Fs := []
         Ts := [] }
  Lq := [(.atom 0, .nm 0, .top)]

theorem nv_frontOKQ : frontOKQ nvQ = true := by decide +kernel

theorem nv_front_entailsQ :
    EntailsE nvQ.t.OE 0 0 ↔ DEntailsQ nvQ.t.fi.S.toList nvQ.t.Fs nvQ.t.Ts nvQ.Lq 0 0 :=
  front_entailsQ nv_frontOKQ (by decide) (by decide)

end ContextCalculus.CBAlg.FrontCheck.NVQ
