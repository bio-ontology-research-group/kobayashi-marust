# Exact finite machines for one-sided mutually recursive role chains

The new compiler handles mutual recursion that the rank-based compiler cannot
accept. It automatically builds a finite epsilon automaton, removes epsilon
transitions, and determinizes it, with an exact theorem for the original generated
language of every role, including inverse roles. This is an additional explicit
domain; it neither replaces existing admission nor claims the entire printed
OWL 2 regularity boundary is covered.

## Source domain and construction

`LeftLinear.admittedB` checks every role inclusion in the input ontology. The
allowed forms, for ordinary positive role names B, C, T, are:

```text
ε ⊑ T
B ⊑ T
B C ⊑ T          where SimpleC O C
```

Non-role clauses are retained for later encoding and do not affect this grammar
guard. `SimpleC` has its existing strengthened meaning: no zero-length or
multi-letter rule has a head below C. Consequently, every word generated for C
is exactly one letter below C in the unary hierarchy. This is a checked semantic
word-shape condition, not merely the weaker printed OWL notion of a simple role.
There is no rank, acyclic-dependency, externally supplied state list, fuel, model,
or assumed regular-language premise. Arbitrarily many mutually recursive roles
and arbitrary unary cycles are permitted.

For m named roles, the epsilon machine has an initial state and one state per
named role. A positive letter B leads from the initial state to B. Unary hierarchy
reachability gives epsilon transitions between role states; a reflexive inclusion
gives an epsilon transition from the initial state to its head. Each binary
production B C below T gives a transition from state B to T for every letter below
C. The initial state has no incoming transition. A positive head R accepts at
state R. Inverse heads reverse the graph, swap initial/final states, and invert
each letter. All state and edge collections are computed from the source.

The existing constructive epsilon-elimination/subset compiler then produces an
ordinary finite DFA. Its bound comes from the finite state type, not a caller
budget. The complete powerset can still grow exponentially; practical performance
for arbitrary inputs is not asserted.

## Exact proofs

[FiniteEpsilonReverse.lean](../lean/ContextCalculus/SROIQ/FiniteEpsilonReverse.lean)
is independent reusable infrastructure. `reverseFlip_path` proves exact reversal
of labelled paths, including epsilon paths; `reverseFlip_exact` identifies its
language with `flipW` of the original language. Neither theorem assumes a stack
machine or role-grammar invariant.

[LeftLinearRoleCompiler.lean](../lean/ContextCalculus/SROIQ/LeftLinearRoleCompiler.lean)
provides:

* `chain_shape` and `hierarchy_forward`: the executable guard implies the source
  production shape and preservation of positive/inverse orientation by unary
  hierarchy paths.
* `base_sound`: every forward-machine run denotes a generated role word. The
  invariant at a role state R is exactly `Gen O prefix R`.
* `gen_path`: induction over any positive-head grammar derivation constructs an
  actual finite path. For a binary production, the simple second child is proved
  to be a singleton word. No derivation-depth bound is assumed.
* `family_exact` and `compiled_exact`: exact original generated-word languages
  for every positive and inverse head and every word.
* `compiled_certificate` and `languages_regular`: a certificate consumable by
  the existing generic chain encoder, and regularity as a proved consequence of
  the constructed machine.
* `model_exists_iff` and `encode_correct`: compatibility with the existing
  arbitrary-DFA model transport, preserving the original object domain and
  old-concept subsumption. Number constraints retain the existing source
  `SimpleCounts` premise. No finite-object-model premise is added.

## Concrete extension and controls

The omitted example from the [scope audit](REGULARITY-SCOPE-AUDIT.md) has six
roles and four inclusions:

```text
P ⊑ A
Q ⊑ B
B C ⊑ P
A D ⊑ Q
```

C and D have only singleton generated words. The new guard accepts the example;
the previous strong-rank compiler rejects it. The computed epsilon machine has
7 states, and the explicit deterministic powerset listing has 128 states.
`LeftLinear.Tests.omitted_exact` proves exactness for **every** original role
language, not just the A-language established by the earlier specialized
four-state recognizer.

[LeftLinearRoleTests.lean](../lean/ContextCalculus/SROIQ/LeftLinearRoleTests.lean)
has 33 evaluated controls: direct and recursive words, incorrect-order and
mixed-orientation refusals, all six positive heads, inverse words, empty paths,
unary equivalence cycles, a reflexive recursive component, guard refusals, and
actual generic chain encoding with one universal restriction. That last encoding
has 1,604 clauses, checked by evaluation. The example/reflexive/alias admission
lemmas also use kernel reduction; no native-decision axiom is introduced.

## Remaining boundary and integration

This initial general construction handles positive binary left-linear source
productions and their automatically induced right-linear inverse productions.
It does not yet compile arbitrary longer tails, non-simple lower regular tails,
explicit cross-orientation unary inclusions, or recursive components mixing
left- and right-linear source productions. Transitivity itself is deliberately
outside this new guard, because its second role is not simple; it remains covered
by the existing compiler. The whole accepted-input goal remains unchanged.

All three modules are new and unimported by the frozen root. No current runtime,
source dispatch, gate, or existing imported module was edited. Parent integration
can import `ContextCalculus.SROIQ.LeftLinearRoleTests`; the role-encoding entry
points are `LeftLinear.admittedB`, `LeftLinear.compiled`, and
`LeftLinear.compiled_certificate`. A later preserving source fallback must use
the guard together with the existing numeric/nominal/data/Self transports and
source conditions. This slice does not claim that runtime publication is already
wired to the new compiler.

The direct-compilation receipt is `.work/left-linear-role-state.json`, with source
and log hashes, 17 printed standard-axiom audits, and the test count. Exact-source
Lake/native integration and complete release gates remain separate obligations.
