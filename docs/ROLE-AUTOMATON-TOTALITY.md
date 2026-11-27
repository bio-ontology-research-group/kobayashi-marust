# Role-automaton totality: obstruction and construction plan

Source baseline: `v1.7.0`, `b576a3a8bebe5413dd202f4e6e9d99a9d6e6c769`.
Investigation date: 2026-11-27.

The fixed `reachIt O 4096 64` exploration cannot be replaced by unbounded
enumeration on the assumption that `regularB O = true` ensures termination.
The new module
`lean/ContextCalculus/SROIQ/AutomatonClosureObstacle.lean` proves a counterexample
against the existing definitions. Its checked theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Verified obstruction

For four distinct positive roles, take these four chain axioms:

```text
A A ⊑ B
C C ⊑ D
B   ⊑ C
D   ⊑ A
```

`accepted_regularity` proves `regularB ontology = true`; `regular` derives
the actual `Regular ontology` predicate. The forced strict dependencies are
`A < B` and `C < D` (with inverse-left variants), and neither directly
contradicts the unary hierarchy.

`grow rest` proves a silent run from `(A,initial)::rest` to
`(A,initial)::pending++rest`, where

```text
pending = [A_initial, B_final, C_final, C_initial, D_final, A_final]
```

It composes a hierarchy call to D, expansion of D to CC, a hierarchy call
from C to B, and expansion of B to AA. `reach k` repeats this loop; the
resulting stack has length `1 + 6*k`. `no_closed_list` proves that **no finite
list containing the initial A state can be closed under these moves**.
`reachL_not_closed` then proves the current guard must decline this start role.
This holds for every possible finite exploration budget, not just 64/4096.

The same module checks that ordinary right recursion, left recursion, and
transitivity have closed reachable-state lists in the existing implementation.
Those cases already use suitable loop transitions. The obstruction is a cycle
mixing hierarchy calls and chain expansions.

This result concerns raw-stack finiteness. It does not prove that this example's
accepted language is nonregular or that guarded chain elimination is unsound.

Rebuild the proof module from `lean/` with
`lake build ContextCalculus.SROIQ.AutomatonClosureObstacle`. The module prints
the axiom dependencies of the accepted-regularity and nonclosure theorems.
The 2026-11-27 direct Lean 4.30.0-rc2 compile passed, including the positive
recursion controls, with no `sorryAx`; its log is retained in the goal audit.

## Do not silently redefine regularity

The current `RegOrder` follows the stated order conditions in the
[OWL 2 structural specification, section 11.2](https://www.w3.org/TR/owl2-syntax/#Global_Restrictions_on_Axioms_in_OWL_2_DL):
inverse compatibility, exclusion of a reverse hierarchy path, and allowed
chain shapes. Reading that text does not justify adding hierarchy closure
to the order and still claiming the exact same input domain.

The existing `V1.7.0-C3-ROLES-DESIGN.md`, sections 2 and 3.4, already identifies
this issue and proposes a stronger order for a finite-stack construction;
that construction was a pen proof. The new Lean result makes the obstruction
precise. Changing `regularB` to reject the example would narrow admission and
would not establish the original full completeness goal.

## Implemented total construction for an explicit sufficient domain

The new construction keeps `Regular`, `regularB`, `reachL`, and the published
chain encoding's executable definitions unchanged. It introduces a distinct
ranked domain; membership is sufficient for this construction and is **not**
claimed equivalent to OWL 2 regularity.

* `AutomatonRanked.StackRank` requires strict descent for every child actually
  pushed by `Move`: a strict hierarchy call to a rule head, an ordinary chain
  body, the nonrecursive prefix of a right-recursive chain, or the nonrecursive
  suffix of a left-recursive chain. These conditions inspect equivalent heads
  and inverse rules too. The positive width bounds one push; it is not a run
  limit. Owner continuations, transitivity loops, letters, and pops need no
  strict descent.
* `AutomatonRanked.Tree` represents a continuation owner below at most `width`
  child computations. Each child has smaller rank than its owner; empty
  children represent completed calls. `Tree.step` proves all eight existing
  raw-stack move constructors preserve this invariant. `move_split` and
  `forest_step` isolate the active child without changing its pending suffix.
* `AutomatonRanked.states` is an executable enumeration by well-founded
  recursion on rank. `states_spec` proves membership exactly equivalent to
  the structured invariant. `init_total` and `closed_total` establish an
  initial-containing, closed finite list for any checked rank. The list is a
  **superset** of reachable stacks, which is sufficient for chain elimination.
  Neither the 64-round limit nor the 4096-state cap occurs in this construction.
* `AutomatonRankCheck.rankCheck` validates supplied natural-number annotations
  against all finitely many role terms and rules. `rankCheck_iff` proves it
  equivalent to `StackRank`; `checked_listing` supplies both listing obligations.
  Ranks are untrusted input, not a theorem assumption hidden inside execution.
* `ChainEncodingWithListing` generalizes the existing chain proof to an
  arbitrary list per start role. Its down direction explicitly requires initial
  membership, closure, and simple counting roles. `ChainEnc` retains the exact
  legacy definitions and exported theorem statements, specializing this shared
  proof to `reachL`; the proof bodies are not duplicated.
* `ChainRanked.encode_correct` connects the total ranked listing to that shared
  proof: a successful rank check and simple counting roles preserve subsumption
  between all old concept names. `encode_isALCHIQ` proves the result has only
  unary role inclusions, connecting it to the existing target calculus.

`AutomatonRankedTests` uses kernel reduction to accept ordinary right recursion,
left recursion plus transitivity, and hierarchy calls. It rejects zero ranks,
zero width, and insufficient push width. More strongly, `obstacle_no_rank`
proves the accepted-regular counterexample has **no** `StackRank` at any natural
rank assignment or width, using its no-finite-closed-list theorem;
`obstacle_refused` derives rejection by the checker for every annotation.
Positive closure tests use the proved construction rather than evaluating a
large state enumeration.

## Verification and practical limits

The new modules and the legacy chain specialization were compiled directly
with Lean 4.30.0-rc2, one thread. The central invariance, enumeration, checker,
encoding, and domain-separation theorems report only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx` or native decision axiom.
The detailed compile record is in `results/goal-audit/role-ranked-totality/`.

The constructor is total mathematically, but exhaustive tree enumeration can
be very large and includes duplicates. It has not been advertised as a fast
production path, and no large enumeration benchmark was run. The existing
production encoder still uses its original guarded list. No arbitrary limit
was enlarged and no additional regular input was silently rejected.

Remaining work, in order:

1. Compute ranks from an acyclic finite dependency graph, with a proof that
   the synthesis succeeds whenever a `StackRank` exists. This implementation
   checks supplied ranks; it does not yet synthesize them automatically.
2. Optimize the proved finite listing (for example deduplicated reachable
   search inside the invariant) while preserving its closure and initial-state
   proofs. Add practical allocation measurements before runtime adoption.
3. Transport the ranked construction through nominal, self-role, datatype,
   and frontend wrappers, then connect it to a mandatory production check.
   Existing wrappers compile against the unchanged legacy interface; they
   have not yet been generalized to the ranked listing.
4. For **all currently `Regular` inputs**, prove an exact finite language
   quotient/compiler or provide another complete decision construction. The
   mixed-cycle counterexample excludes a finite raw-stack proof for that
   domain, and the ranked-domain result does not close this gap.
