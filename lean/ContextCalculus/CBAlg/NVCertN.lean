import ContextCalculus.CBAlg.FrontCheckN

/-!
# Non-vacuity of `FrontCheckN.frontOKN`

`nvN`: the source constraints `A ⊑ ≤2 r.C` and `B ⊑ ≥2 r.C` (`A` = 0, `C` = 2,
`B` = 3, role `r` = 0) and KM's clauses for them: `A(x) → Q(x)` (the at-most
definer `Q` = 1 read as `A`), the schema
`Q(x) ∧ ⋀_{i<3} (r(x,z_i) ∧ C(z_i)) → z₀ ≈ z₁ ∨ z₀ ≈ z₂ ∨ z₁ ≈ z₂`, and two
Skolem functions `f₀`, `f₁` of `B` with `B(x) → r(x,f_k(x))`,
`B(x) → C(f_k(x))` and `B(x) → f₀(x) ≉ f₁(x)`.  `frontOKN` accepts it
(`nv_frontOKN`), so `front_entailsN` applies (`nv_front_entailsN`).
-/

namespace ContextCalculus.CBAlg.FrontCheck.NVN

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal

def ocsN : List (OClauseE (Fin 2) (Fin 4) (Fin 1)) :=
  [⟨[.cx 0], [.cx 1], [], []⟩,
   ⟨[.cx 1, .out 0 (.z 0), .out 0 (.z 1), .out 0 (.z 2), .cn 2 (.z 0), .cn 2 (.z 1), .cn 2 (.z 2)],
     [], [(.z 0, .z 1), (.z 0, .z 2), (.z 1, .z 2)], []⟩,
   ⟨[.cx 3], [.out 0 (.f 0)], [], []⟩, ⟨[.cx 3], [.cn 2 (.f 0)], [], []⟩,
   ⟨[.cx 3], [.out 0 (.f 1)], [], []⟩, ⟨[.cx 3], [.cn 2 (.f 1)], [], []⟩,
   ⟨[.cx 3], [], [], [(.f 0, .f 1)]⟩]

def nvN : FInN (Fin 2) (Fin 4) (Fin 1) where
  t := { fi := { S := #[]
                 O := #[⟨[.cx 0], [.cx 1]⟩]
                 psi := fun c => if c = 1 then some (.atom 0) else none
                 owner := fun _ => none
                 shint := #[[]]
                 chint := #[]
                 fuel := 4 }
         OE := ocsN
         Fs := []
         Ts := [] }
  Ln := [(.atom 0, .nm 0, .atom 2, 2)]
  Lg := [(.atom 3, .nm 0, .atom 2, 2)]
  gtab := fun g => some (0, g.val)

def gwN : List (Fin 4 × List (Fin 2)) := [(3, [0, 1])]

theorem nv_frontOKN : frontOKN nvN gwN = true := by decide +kernel

theorem nv_front_entailsN :
    EntailsE nvN.t.OE 0 3 ↔ DEntailsN nvN.t.fi.S.toList nvN.t.Fs nvN.t.Ts nvN.Ln nvN.Lg 0 3 :=
  front_entailsN nv_frontOKN (by decide) (by decide)

end ContextCalculus.CBAlg.FrontCheck.NVN
