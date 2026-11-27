import ContextCalculus.SRIQN.NormalForm

/-! Sound facts about the existing named elements. These facts can narrow a
complete search but never replace it with an incomplete positive-only procedure.
No fresh individual or implicit named-domain extension is introduced. -/
namespace ContextCalculus.SRIQN.NominalFacts
open ContextCalculus.SRI (Interp RoleT)
variable {n m : Nat} {D : Type}

inductive Fact (n m : Nat) where
  | pos (a c : Fin n)
  | neg (a c : Fin n)
  | edge (a b : Fin n) (R : RoleT (Fin m))
  deriving DecidableEq, Repr

def satFact (I : Interp D (Fin n) (Fin m)) : Fact n m → Prop
  | .pos a c => ∀ x, I.c a x → I.c c x
  | .neg a c => ∀ x, I.c a x → ¬ I.c c x
  | .edge a b R => ∀ x y, I.c a x → I.c b y → I.rt R x y

def FactsHold (I : Interp D (Fin n) (Fin m)) (facts : Finset (Fact n m)) : Prop :=
  ∀ f ∈ facts, satFact I f

variable {O : Ontology (Fin n) (Fin m)} {I : Interp D (Fin n) (Fin m)}

theorem nominal_exists (hI : models I O) {a : Fin n} (ha : a ∈ noms O) :
    ∃ x, I.c a x := by
  obtain ⟨x,hx⟩ := (models_iff.1 hI).2 a ha
  exact ⟨x,(hx x).2 rfl⟩

theorem nominal_eq (hI : models I O) {a : Fin n} (ha : a ∈ noms O)
    {x y : D} (hx : I.c a x) (hy : I.c a y) : x = y := by
  obtain ⟨z,hz⟩ := (models_iff.1 hI).2 a ha
  exact ((hz x).1 hx).trans ((hz y).1 hy).symm

theorem pos_refl (I : Interp D (Fin n) (Fin m)) (a : Fin n) : satFact I (.pos a a) :=
  fun _ h => h

theorem pos_trans {a b c : Fin n} (hab : satFact I (.pos a b)) (hbc : satFact I (.pos b c)) :
    satFact I (.pos a c) := fun x hx => hbc x (hab x hx)

theorem neg_transfer {a b c : Fin n} (hab : satFact I (.pos a b)) (hbc : satFact I (.neg b c)) :
    satFact I (.neg a c) := fun x hx => hbc x (hab x hx)

/-- A positive unit of a GCI at an existing nominal subject. The proof itself
also holds for arbitrary subjects, including empty ones. -/
theorem pos_gci (hI : models I O) {a c : Fin n} {body head : List (Fin n)}
    (hcl : SRIQ.Clause.gci body head ∈ basePart O)
    (hb : ∀ b ∈ body, satFact I (.pos a b))
    (hh : ∀ b ∈ head, b ≠ c → satFact I (.neg a b)) : satFact I (.pos a c) := by
  intro x hx
  obtain ⟨b,hbm,hbx⟩ := (models_iff.1 hI).1 _ hcl x (fun b hm => hb b hm x hx)
  by_cases he : b = c
  · exact he ▸ hbx
  · exact False.elim (hh b hbm he x hx hbx)

theorem neg_gci (hI : models I O) {a c : Fin n} {body head : List (Fin n)}
    (hcl : SRIQ.Clause.gci body head ∈ basePart O)
    (hb : ∀ b ∈ body, b ≠ c → satFact I (.pos a b))
    (hh : ∀ b ∈ head, satFact I (.neg a b)) : satFact I (.neg a c) := by
  intro x hx hcx
  obtain ⟨b,hbm,hbx⟩ := (models_iff.1 hI).1 _ hcl x (fun b hm => by
    by_cases he : b = c
    · exact he ▸ hcx
    · exact hb b hm he x hx)
  exact hh b hbm x hx hbx

/-- Store a detected contradiction as the negative self fact. -/
theorem clash_gci (hI : models I O) {a : Fin n} {body head : List (Fin n)}
    (hcl : SRIQ.Clause.gci body head ∈ basePart O)
    (hb : ∀ b ∈ body, satFact I (.pos a b))
    (hh : ∀ b ∈ head, satFact I (.neg a b)) : satFact I (.neg a a) :=
  neg_gci hI hcl (fun b hm _ => hb b hm) hh

theorem no_negative_self (hI : models I O) {a : Fin n} (ha : a ∈ noms O)
    (h : satFact I (.neg a a)) : False := by
  obtain ⟨x,hx⟩ := nominal_exists hI ha
  exact h x hx hx

/-- The target is a true nominal, so the existential witness is every element
of its singleton interpretation. This is not valid for an arbitrary class. -/
theorem ex_edge (hI : models I O) {a b c : Fin n} {R : RoleT (Fin m)}
    (hb : b ∈ noms O) (hcl : SRIQ.Clause.exRight c R b ∈ basePart O)
    (hc : satFact I (.pos a c)) : satFact I (.edge a b R) := by
  intro x y hx hy
  obtain ⟨z,hxz,hz⟩ := (models_iff.1 hI).1 _ hcl x (hc x hx)
  have he := nominal_eq hI hb hz hy
  exact he ▸ hxz

theorem atLeast_edge (hI : models I O) {a b c : Fin n} {R : RoleT (Fin m)} {k : Nat}
    (hk : 0 < k) (hb : b ∈ noms O) (hcl : SRIQ.Clause.atLeast c k R b ∈ basePart O)
    (hc : satFact I (.pos a c)) : satFact I (.edge a b R) := by
  intro x y hx hy
  obtain ⟨zs,_,hlen,hzs⟩ := (models_iff.1 hI).1 _ hcl x (hc x hx)
  cases zs with
  | nil => simp at hlen; omega
  | cons z zs =>
    obtain ⟨hxz,hz⟩ := hzs z (by simp)
    exact (nominal_eq hI hb hz hy) ▸ hxz

theorem edge_flip {a b : Fin n} {R : RoleT (Fin m)}
    (h : satFact I (.edge a b R)) : satFact I (.edge b a R.flip) := by
  intro x y hx hy
  cases R <;> exact h y x hy hx

theorem edge_roleLe (hI : models I O) {a b : Fin n} {R S : RoleT (Fin m)}
    (hrs : SRIQ.RoleLe (basePart O) R S) (h : satFact I (.edge a b R)) :
    satFact I (.edge a b S) := by
  intro x y hx hy
  exact SRIQ.roleLe_sound ((models_iff.1 hI).1) hrs x y (h x y hx hy)

/-- A source nominal exists. Without that premise a universally quantified edge
from an empty source would not justify a target concept fact. -/
theorem all_transfer (hI : models I O) {a b c d : Fin n} {R : RoleT (Fin m)}
    (ha : a ∈ noms O) (hcl : SRIQ.Clause.allRight c R d ∈ basePart O)
    (hc : satFact I (.pos a c)) (he : satFact I (.edge a b R)) : satFact I (.pos b d) := by
  intro y hy
  obtain ⟨x,hx⟩ := nominal_exists hI ha
  exact (models_iff.1 hI).1 _ hcl x (hc x hx) y (he x y hx hy)

/-- Inclusion between two nonempty singleton names is equality. -/
theorem nominal_reverse (hI : models I O) {a b : Fin n}
    (ha : a ∈ noms O) (hb : b ∈ noms O) (h : satFact I (.pos a b)) : satFact I (.pos b a) := by
  intro y hy
  obtain ⟨x,hx⟩ := nominal_exists hI ha
  exact (nominal_eq hI hb (h x hx) hy) ▸ hx

theorem edge_left {a b c : Fin n} {R : RoleT (Fin m)}
    (hab : satFact I (.pos a b)) (he : satFact I (.edge b c R)) : satFact I (.edge a c R) :=
  fun x y hx hy => he x y (hab x hx) hy

theorem edge_right {a b c : Fin n} {R : RoleT (Fin m)}
    (hab : satFact I (.pos a b)) (he : satFact I (.edge c b R)) : satFact I (.edge c a R) :=
  fun x y hx hy => he x y hx (hab y hy)

def factGCI : Fact n m → Option (Clause (Fin n) (Fin m))
  | .pos a c => some (.base (.gci [a] [c]))
  | .neg a c => some (.base (.gci [a,c] []))
  | .edge _ _ _ => none

theorem factGCI_sound {f : Fact n m} {cl : Clause (Fin n) (Fin m)}
    (h : factGCI f = some cl) (hs : satFact I f) : satClause I cl := by
  cases f with
  | pos a c =>
    simp only [factGCI,Option.some.injEq] at h
    subst cl
    intro x hx
    exact ⟨c,by simp,hs x (hx a (by simp))⟩
  | neg a c =>
    simp only [factGCI,Option.some.injEq] at h
    subst cl
    intro x hx
    exact False.elim (hs x (hx a (by simp)) (hx c (by simp)))
  | edge a b R => simp [factGCI] at h

end ContextCalculus.SRIQN.NominalFacts
#print axioms ContextCalculus.SRIQN.NominalFacts.pos_gci
#print axioms ContextCalculus.SRIQN.NominalFacts.neg_gci
#print axioms ContextCalculus.SRIQN.NominalFacts.ex_edge
#print axioms ContextCalculus.SRIQN.NominalFacts.atLeast_edge
#print axioms ContextCalculus.SRIQN.NominalFacts.all_transfer
#print axioms ContextCalculus.SRIQN.NominalFacts.nominal_reverse
#print axioms ContextCalculus.SRIQN.NominalFacts.factGCI_sound
