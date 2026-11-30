import ContextCalculus.CBAlg.FrontCheckR

/-!
# Non-vacuity of `FrontCheckR.frontOKR`

`nvR`: roles `S` (0, not transitive) and `T` (1, transitive, `T ⊑ S`), the
consumer `∃S.C ⊑ Q` (`C` = 0, the definer `Q` = 1 read as `∃S.C`) and KM's
`__ria__` automaton for it (markers `q₀ … q₅` = 2 … 7, the shape of 3231's
`P7`/`P26`): `C → q₁`, `q₁ → q₃`, `q₃ → q₅`, `q₄ → q₅`, `q₃(z₀) ∧ S(x,z₀) → q₂`,
`q₅(z₀) ∧ T(x,z₀) → q₄`, `q₄ → q₂`, `q₂ → q₀`, `q₀ → Q`, with the readings
`q₁ = q₃ = C`, `q₅ = C ⊔ ∃T.C`, `q₄ = ∃T.C`, `q₂ = q₀ = ∃S.C ⊔ ∃T.C`.
`frontOKR` accepts it (`nv_frontOKR`): the move over `T` is justified by
transitivity, `q₀ → Q` by `T ⊑ S`, and the closure argument needs every word
of `S` (`S`, and `T`-paths of any length) to have a run from `Q` to the
filler (`goodB`).  `front_entailsR` then applies (`nv_front_entailsR`).
-/

namespace ContextCalculus.CBAlg.FrontCheck.NVR

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal

abbrev C : Fin 8 := 0
abbrev Q : Fin 8 := 1
abbrev q0 : Fin 8 := 2
abbrev q1 : Fin 8 := 3
abbrev q2 : Fin 8 := 4
abbrev q3 : Fin 8 := 5
abbrev q4 : Fin 8 := 6
abbrev q5 : Fin 8 := 7
abbrev S : Fin 2 := 0
abbrev T : Fin 2 := 1

def exS : DC (Fin 8) (Fin 2) := .ex (.nm S) (.atom C)
def exT : DC (Fin 8) (Fin 2) := .ex (.nm T) (.atom C)

def psiR : Fin 8 → Option (DC (Fin 8) (Fin 2))
  | 1 => some exS
  | 2 => some (.or exS exT)
  | 3 => some (.atom C)
  | 4 => some (.or exS exT)
  | 5 => some (.atom C)
  | 6 => some exT
  | 7 => some (.or (.atom C) exT)
  | _ => none

def eps (a b : Fin 8) : OClause (Fin 1) (Fin 8) (Fin 2) := ⟨[.cx a], [.cx b]⟩

def ocs : List (OClause (Fin 1) (Fin 8) (Fin 2)) :=
  [⟨[.out T (.z 0)], [.out S (.z 0)]⟩,
   ⟨[.cn C (.z 0), .out S (.z 0)], [.cx Q]⟩,
   eps C q1, eps q1 q3, eps q3 q5, eps q4 q5,
   ⟨[.cn q3 (.z 0), .out S (.z 0)], [.cx q2]⟩,
   ⟨[.cn q5 (.z 0), .out T (.z 0)], [.cx q4]⟩,
   eps q4 q2, eps q2 q0, eps q0 Q]

def nvR : FInR (Fin 1) (Fin 8) (Fin 2) where
  t := { fi := { S := #[.rsub (.nm T) (.nm S)]
                 O := #[⟨[.out T (.z 0)], [.out S (.z 0)]⟩, ⟨[.cn C (.z 0), .out S (.z 0)], [.cx Q]⟩]
                 psi := psiR
                 owner := fun _ => none
                 shint := #[[0], []]
                 chint := #[[.cl 0]]
                 fuel := 4 }
         OE := ocs.map liftE
         Fs := []
         Ts := [T]
         Tc := [T, S] }
  Tx := [T]

theorem nv_frontOKR : frontOKR nvR = true := by decide +kernel

theorem nv_front_entailsR :
    EntailsE nvR.t.OE C C ↔ DEntailsR nvR.t.fi.S.toList nvR.t.Fs nvR.t.Ts nvR.Ch C C :=
  front_entailsR nv_frontOKR (by decide) (by decide)

/-- A role chain `r ∘ s ⊑ t` (roles 0, 1, 2), the consumer `∃t.C ⊑ Q`
(`C` = 0, `Q` = 1 read as `∃t.C`) and KM's `__chain__` marker `M` = 2 read as
`∃s.C`: `C(z₀) ∧ s(x,z₀) → M(x)`, `M(z₀) ∧ r(x,z₀) → Q(x)` (the shape of
probe `ch1`). -/
def nvC : FInR (Fin 1) (Fin 3) (Fin 3) where
  t := { fi := { S := #[]
                 O := #[⟨[.cn 0 (.z 0), .out 2 (.z 0)], [.cx 1]⟩]
                 psi := fun c => if c = 1 then some (.ex (.nm 2) (.atom 0))
                   else if c = 2 then some (.ex (.nm 1) (.atom 0)) else none
                 owner := fun _ => none
                 shint := #[[]]
                 chint := #[]
                 fuel := 4 }
         OE := [⟨[.cn 0 (.z 0), .out 2 (.z 0)], [.cx 1], [], []⟩,
           ⟨[.cn 0 (.z 0), .out 1 (.z 0)], [.cx 2], [], []⟩,
           ⟨[.cn 2 (.z 0), .out 0 (.z 0)], [.cx 1], [], []⟩]
         Fs := []
         Ts := []
         Tc := [2] }
  Tx := []
  Ch := [(0, 1, 2)]
  Xc := [2]

theorem nv_frontOKR_chain : frontOKR nvC = true := by decide +kernel

theorem nv_front_entailsR_chain :
    EntailsE nvC.t.OE 0 0 ↔ DEntailsR nvC.t.fi.S.toList nvC.t.Fs nvC.t.Ts nvC.Ch 0 0 :=
  front_entailsR nv_frontOKR_chain (by decide) (by decide)

end ContextCalculus.CBAlg.FrontCheck.NVR
