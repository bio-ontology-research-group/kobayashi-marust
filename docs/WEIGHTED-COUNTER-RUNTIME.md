# Weighted string counter runtime repair

The first length-facet native candidate passed 26 of 28 cases. The language
range-positive and NCName min-tail fixtures exceeded 30 seconds. The separate
refined-string maxLength-three control also timed out. These are failed runtime
checks, not semantic answers. The original 28-case output is retained under
`results/goal-audit/string-length-integration/native-after-attempt1.jsonl`.

## Cause and repair

`weightedDP` returns a function of the automaton state. Its source-level local
`previous` binding therefore denotes a function, not an array that has already
been computed. The native compiler uncurries the state argument: each query of
`previous` reconstructs all the preceding layer's states. Generated C confirms
that the recursive call occurs inside the character-class summation lambda.
The language counter has nineteen states and four classes; repeated oracle
queries amplify this unwanted branching even at length three.

`WeightedArrayDP.weightedLayers` instead returns `Array Nat`. It recursively
materializes the previous layer before constructing the next layer. The theorem
`weightedDPArray_correct` proves equality for every finite class alphabet,
state count, weights, transition function, accepting predicate, length and
initial state. `weightedDP_eq_array`, registered with `csimp`, directs Lean's
compiler to use the proved equivalent implementation. There is no new semantic
assumption, finite bound or Unicode restriction.

Generated C for new regression call sites shows one recursive array-producing
call before allocation of the per-state closure; the inner character lambda
only reads the stored array. Tests check empty/one-character counts in the
kernel, exact length-three token and language counts at runtime, and positive
length-sixteen counts. The language length-three count is
`52^3 + 52*62`: a three-letter initial subtag or one letter, a hyphen, and one
alphanumeric character. The token count is `1112029^2 * 1112030`.

For one requested length n, the implementation uses O(n*m*k) arithmetic
operations for m states and k character classes, excluding growing integer
arithmetic costs. Separate length requests still recompute their earlier
layers; no cross-query memoization is claimed. The recursion also has depth n.

## Integration boundary

Importing the replacement only from the project root is insufficient: already
compiled counter definitions retain their old code. `StringLengthCounters`
must import `WeightedArrayDP` before defining `tokenCount` and `languageCount`,
then its native dependents must be rebuilt. The new finite-DFA weighted module
should import the replacement before its own counting definitions as well.
Both imports were added after the audit freeze ended. Production generated C
confirms the array replacement at both actual string-counter call sites.

The rebuilt production checker now passes all 28 length cases and all 15
refined-string cases. The language range and NCName tail cases finish in about
1.2 seconds rather than exceeding 30 seconds. The separate legacy TBox probe
still exceeded 30 seconds: its remaining delay is repeated oracle and valid-type
computation inside the reasoning procedure, addressed independently in
`docs/SHARED-DATA-RUNTIME.md`. The original failed 26/28 attempt is preserved.

Reproducible source hashes, axiom logs and generated-code excerpts are in
`results/goal-audit/weighted-array-dp/`.
