import ContextCalculus.ELSparseHorn

/-!
# Nominal definitions in the sparse-Horn reader (`equivalent_named_one_of`)

`classify_sparse_horn_reader` accepts `D ≡ {i1, …, in}` when each enumerand's
only explicit type is `D`, and then ignores the definition. C9
(`docs/EL-ALGORITHM-PROOF.md`) shows this is wrong with existentials; the
reader now declines a nominal together with any existential. This file proves
the remaining case exact: on the existential-free fragment (`NoEx`: named
edges, conjunctive rules with or without head, mixed rules without
existential operands), restricting the models to those where `D` denotes a
single element changes no subsumption, provided `D` itself is satisfiable
(its closure fires no headless rule; otherwise the asserted enumerand makes
the ontology inconsistent, which the reader's typing check declines).

Singleton models are models of `D ≡ {i1, …, in}` with all enumerands equal
(OWL has no unique-name assumption), so the theorem covers every `n ≥ 1`
without `DifferentIndividuals`.
-/

namespace ContextCalculus.ELSparseHorn

/-- The existential-free fragment. -/
def NoEx (sh : SH) : Prop := sh.ex = [] ∧ sh.exr = [] ∧ ∀ m ∈ sh.mixed, m.2.1 = []

/-- A type closed under the class rules. -/
structure Closed (sh : SH) (T : Nat → Prop) : Prop where
  edge : ∀ e ∈ sh.E, T e.1 → T e.2
  horn : ∀ h ∈ sh.horn, ∀ hd, h.2 = some hd → (∀ b ∈ h.1, T b) → T hd
  mixed : ∀ m ∈ sh.mixed, (∀ n ∈ m.1, T n) → T m.2.2

/-- The least closed type containing `S`. -/
def cl (sh : SH) (S : Nat → Prop) (c : Nat) : Prop :=
  ∀ T, Closed sh T → (∀ s, S s → T s) → T c

theorem cl_closed (sh : SH) (S : Nat → Prop) : Closed sh (cl sh S) :=
  ⟨fun e he h T hT hS => hT.edge e he (h T hT hS),
   fun h hh hd hsome hb T hT hS => hT.horn h hh hd hsome (fun b hbm => hb b hbm T hT hS),
   fun m hm hn T hT hS => hT.mixed m hm (fun n hnm => hn n hnm T hT hS)⟩

theorem cl_ext {sh : SH} {S : Nat → Prop} {s : Nat} (h : S s) : cl sh S s :=
  fun _ _ hS => hS s h

/-- A headless rule fires on the type. -/
def Clash (sh : SH) (T : Nat → Prop) : Prop := ∃ h ∈ sh.horn, h.2 = none ∧ ∀ b ∈ h.1, T b

/-- A model whose elements are types; no role edges. -/
def typeModel {ι : Type} (ty : ι → Nat → Prop) : Model ι := ⟨fun c x => ty x c, fun _ _ _ => False⟩

theorem typeModel_sat {sh : SH} (hne : NoEx sh) {ι : Type} {ty : ι → Nat → Prop}
    (hty : ∀ x, Closed sh (ty x)) (hcl : ∀ x, ¬ Clash sh (ty x)) : Sat sh (typeModel ty) where
  edge e he x h := (hty x).edge e he h
  ex e he := by rw [hne.1] at he; simp at he
  horn h hh x hb := by
    obtain ⟨body, hd⟩ := h
    cases hd with
    | none => exact hcl x ⟨_, hh, rfl, hb⟩
    | some hd => exact (hty x).horn _ hh hd rfl hb
  exr e he := by rw [hne.2.1] at he; simp at he
  mixed m hm x hn _ := (hty x).mixed m hm hn
  trans _ _ _ _ _ h := h.elim

/-- In a model of the fragment, every element's type is closed and clash-free. -/
theorem type_closed {sh : SH} (hne : NoEx sh) {D : Type} {M : Model D} (hs : Sat sh M) (x : D) :
    Closed sh (fun c => M.c c x) ∧ ¬ Clash sh (fun c => M.c c x) := by
  refine ⟨⟨fun e he h => hs.edge e he x h, fun h hh hd hsome hb => ?_,
    fun m hm hn => hs.mixed m hm x hn (fun p hp => by rw [hne.2.2 m hm] at hp; simp at hp)⟩, ?_⟩
  · have := hs.horn h hh x hb
    rw [hsome] at this
    exact this
  · rintro ⟨h, hh, hnone, hb⟩
    have := hs.horn h hh x hb
    rw [hnone] at this
    exact this

/-- Entailment over the models in which `d` denotes exactly one element. -/
def EntailsNom (sh : SH) (d a b : Nat) : Prop :=
  ∀ (D : Type) (M : Model D), Sat sh M → (∃ e, ∀ x, M.c d x ↔ x = e) → ∀ x, M.c a x → M.c b x

/-- **Nominal definitions are inert without existentials.** -/
theorem nominal_inert {sh : SH} (hne : NoEx sh) {d : Nat} (hd : ¬ Clash sh (cl sh (· = d)))
    (a b : Nat) : EntailsNom sh d a b ↔ Entails sh a b := by
  constructor
  · intro h D M hs x hx
    have ⟨hcx, hnx⟩ := type_closed hne hs x
    let Ta := cl sh (· = a)
    have hTa : ∀ c, Ta c → M.c c x := fun c hc => hc _ hcx (fun s hs' => hs' ▸ hx)
    have hca : ¬ Clash sh Ta := fun ⟨r, hr, hn, hb⟩ => hnx ⟨r, hr, hn, fun b' hb' => hTa b' (hb b' hb')⟩
    suffices hb : Ta b from hTa b hb
    by_cases hdin : Ta d
    · -- one element of type `Ta`; `d` holds there
      have := h Unit (typeModel fun _ => Ta) (typeModel_sat hne (fun _ => cl_closed sh _)
        (fun _ => hca)) ⟨(), fun _ => ⟨fun _ => rfl, fun _ => hdin⟩⟩ () (cl_ext rfl)
      exact this
    · -- `true` of type `Ta`, `false` of type `cl {d}`, which alone is in `d`
      let ty : Bool → Nat → Prop := fun x => if x then Ta else cl sh (· = d)
      have := h Bool (typeModel ty)
        (typeModel_sat hne (fun x => by cases x <;> exact cl_closed sh _)
          (fun x => by cases x; exact hd; exact hca))
        ⟨false, fun x => by
          cases x
          · exact ⟨fun _ => rfl, fun _ => cl_ext rfl⟩
          · exact ⟨fun h' => absurd h' hdin, fun h' => absurd h' (by decide)⟩⟩
        true (cl_ext rfl)
      exact this
  · intro h D M hs _ x hx
    exact h D M hs x hx

#print axioms nominal_inert

end ContextCalculus.ELSparseHorn
