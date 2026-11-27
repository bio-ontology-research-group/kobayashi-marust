# Automatic rank synthesis for the total role compiler

The total ranked chain compiler no longer needs externally supplied ranks or
a push-width annotation. The new synthesis check succeeds exactly when some
`StackRank` exists for the source ontology. This is an exact decision of the
previously defined sufficient domain; it neither changes `Regular` nor makes
that domain cover every currently admitted hierarchy.

The implementation and proofs are in
[`AutomatonRankSynthesis.lean`](../lean/ContextCalculus/SROIQ/AutomatonRankSynthesis.lean).
For each owner role, `pushDependencies` lists every role whose initial item
can be pushed below that owner by the existing machine:

* a strict hierarchy call to a rule head;
* ordinary-body members under an equivalent head;
* the nonrecursive prefix/suffix in right/left recursion.

Reflexive and transitive loops add no children. Inverse rules are included by
the existing `rules` function. The graph therefore reflects the actual stack
machine, including hierarchy calls, rather than the weaker printed-order test.

`dependencyBelow` reuses `Proc.closeF` to compute transitive descendants in this
finite graph. Its iteration bound comes from the proved finite role universe,
not a discretionary search budget. `synthesizedRank` counts the strict
descendants of each role. In an acyclic graph a child's descendant set is a
strict subset of its owner's, so the computed rank decreases on every push.
Any valid rank annotation forbids a cycle; this gives synthesis completeness.

`sourceWidth` is the maximum length of an actually pushed nonrecursive body,
with a minimum of one for hierarchy calls. It does not sum rule lengths or
include recursive owner occurrences. For the right/left recursion controls it
is one; for the two-child hierarchy control it is two.

The exported API is:

* `synthesisCheck O : Bool`: validate the computed ranks and width through the
  existing proved `rankCheck`.
* `synthesis_complete`: any `StackRank O ranking width` implies success.
* `synthesisCheck_iff`: success iff `∃ ranking width, StackRank O ranking width`.
* `synthesized_listing`: success gives initial-state membership and closure of
  the existing total listing with `synthesizedRank O` and `sourceWidth O`.
* `synthesized_encode_correct`: success and the existing simple-counting-role
  premise preserve subsumption between old concept names under that encoding.

[`AutomatonRankSynthesisTests.lean`](../lean/ContextCalculus/SROIQ/AutomatonRankSynthesisTests.lean)
checks the executable synthesis by kernel reduction on right recursion, left
recursion plus transitivity, hierarchy calls, reflexivity, transitivity alone,
and an empty role universe. It rejects both the four-role infinite-stack
example and the six-role nonregular-language example. Closure for the positive
example follows from the theorem; no large continuation-state list is evaluated.
The four capstones and four selected test endpoints report only `propext`,
`Classical.choice`, and `Quot.sound`.

This is mathematical and API progress toward runtime adoption, not production
integration or a measured speed claim. The graph computations currently reuse
plain finite-set closure and may recompute ranks; the descendant-count rank is
valid but need not minimize depth. The subsequent exhaustive continuation-tree
enumeration can still be large. Memoized graph/rank tables, a smaller reachable
listing with proofs, allocation measurements, transport through nominal/data
wrappers, and production wiring remain separate work. The general completeness
goal remains open; the proved nonregular-language obstruction rules out filling
that gap with a universal exact finite-word-automaton compiler.

Evidence and reproduction:
[`results/goal-audit/rank-synthesis/`](../results/goal-audit/rank-synthesis/README.md).
