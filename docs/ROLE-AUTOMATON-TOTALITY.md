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

## Next implementable construction

Add a separate sufficient predicate and total constructor while retaining the
existing guarded path. Avoid modifying the meaning of `Regular`.

1. Define `StackRank O rank` for `rank : RoleT (Fin m) → Nat`. Require
   strict descent for each child actually pushed by a transition:
   a strict hierarchy call from S to a rule head R; each ordinary body
   member when its head is equivalent to S; each member of `dropLast` for
   right recursion; and each member of `tail` for left recursion. No descent
   is required for owner continuations, transitivity loops, letters, or pops.
   This follows the actual `Move` constructors, including inverse rules.

2. Compute that finite dependency graph on the `2*m` role terms. Its
   acyclicity supplies a rank: the number of strict predecessors gives a
   strictly increasing natural rank along each dependency. Prove the Boolean
   check equivalent to rank existence. It must reject the mixed cycle above
   and accept the left/right/transitive fixtures. A cyclic graph does not
   itself prove that no alternative finite language automaton exists.

3. Replace the informal stack argument by a structured configuration with an
   active item and continuation frames. A frame stores an owner item and a
   suffix of its rule body. All child items have smaller rank than the owner;
   owner ranks increase toward the bottom of the frame stack. Define
   `flatten` into the existing `Stack` type and prove each raw `Move` from a
   well-formed flattened configuration has a corresponding structured move.
   Calls/expansions push frames, right/left continuations resume their owner,
   letters/transitivity change the active flag, and pops resume a sibling or
   owner. The empty stack represents acceptance.

4. If the largest push-body length is B and the largest rank is H, this
   invariant yields at most H continuation frames and a conservative raw
   length bound `1 + (B+1)*H`. Prove the bound, then enumerate all valid
   configurations (or all raw stacks below the proved bound). The resulting
   finite set supplies a terminating closure calculation with no arbitrary
   fuel/cap. Required endpoint:

   ```text
   closed_total : StackRank O rank →
     closedB O (reachTotal O rank S) = true
   init_total : [(S,false)] ∈ reachTotal O rank S
   ```

5. Parameterize the chain encoding by a state listing with initial-membership
   and closure proofs, or add a separately named total encoding. Transport
   `models_upC`, `models_downC`, and the nominal/data wrappers to this listing.
   Preserve the existing language theorem `acc_iff_gen`. Prove semantics and
   total publication for this domain; do not merely substitute a larger cap.

These steps remove resource-independent closure refusals on the rankable
domain. **They do not complete all currently `Regular` inputs.** For the larger
domain, a further theorem giving an exact finite language quotient/compiler
or a different complete decision construction is required. The counterexample
rules out the attempted raw-stack proof but does not supply that missing
theorem. Report the distinction in any completeness release.
