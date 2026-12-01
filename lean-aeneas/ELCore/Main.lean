import ELCore.EdgeArm

/-!
# End-to-end statement for the translated rule loop

For trait instances meeting the contracts of `Spec.lean` over normal forms
`O` (with `⊤ = 0`, `⊥ = 1` as in `elcomplete.rs`), and a start store that is
good and has every stored fact still queued (what `init_state` and
`seed_reflexive_edges` build), seeded on a context set `U` that contains every
NF3 filler: the Aeneas translation of `core_saturate` returns, and for
every context `a ∈ U` and every concept `b`, `b` (or `⊥`) is in the returned
label of `a` exactly when the normal forms entail `a ⊑ b`, and `⊥ ∈ L(⊤)`
exactly when they are inconsistent. Total correctness (`spec`): the loop
terminates and does not panic. `Good W` includes that every id of the normal
forms, of `⊤`/`⊥` and of the start store is below the table width `W`; the
trait contracts are required only for ids below `W`, and the proof shows
that the loop never passes a larger one.
-/

namespace ELCore

open Aeneas Aeneas.Std Result ControlFlow
open elcore
open ContextCalculus.ELCompletion

variable {R L K : Type} {W : Nat}
  {IR : elcore.CoreRules R} {IL : elcore.CoreLabels L} {IK : elcore.CoreLinks K}
  {rules : R} {O : Ontology Nat Nat}
  {sub : L → Nat → Nat → Prop} {queue : L → List Item}
  {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}

theorem core_saturate_exact (hL : LabelsOK W IL sub queue) (hK : LinksOK W IK edge prop)
    (hR : RulesOK IR rules O) (l : L) (k : K) {U : Nat → Prop}
    (hgood : Good W TOP BOT O (stOf sub queue edge prop l k))
    (hall : ∀ x, (stOf sub queue edge prop l k).stored x → x ∈ queue l)
    (hfill : ∀ {s r f}, Clause.nf3 s r f ∈ O → U f)
    (hrefl : ∀ a, U a → sub l a a) (htop : ∀ a, U a → sub l a TOP)
    (hreflexive : ∀ a, U a → ∀ {r}, Clause.reflexive r ∈ O → edge k a r a) :
    WP.spec (elcore.core_saturate IR IL IK rules l k) fun p =>
      (∀ {a b}, U a →
        (EntailsSub (top := TOP) (bottom := BOT) O a b ↔ sub p.1 a BOT ∨ sub p.1 a b)) ∧
      (U TOP → (Unsatisfiable (top := TOP) (bottom := BOT) O ↔ sub p.1 TOP BOT)) := by
  have hinv := inv_of_all_queued hgood (fun x hx => hall x hx)
  apply WP.spec_mono (saturate_loop_inv hL (armsOK hL hK hR) l k hinv
    (stOf sub queue edge prop l k) (fun _ h => h))
  rintro ⟨l', k'⟩ ⟨hinv', hempty, hmono⟩
  exact final_exact hinv' hempty hfill
    (fun a ha => hmono (.sub a a) (hrefl a ha))
    (fun a ha => hmono (.sub a TOP) (htop a ha))
    (fun a ha r hr => hmono (.edge a r a) (hreflexive a ha hr))

end ELCore
