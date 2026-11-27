# Exact support and nominal ownership pruning

Two new proof modules support the repair of the general nominal search. They do not change the accepted ontology fragment or introduce search budgets. `SupportedConcepts` proves that unused concept positions may be false. `NominalPartition` gives the exact invariant needed to enforce nominal ownership while generating core types, rather than rejecting an entire assignment afterward.

## Supported concepts

`SRIQN.Support.names O` includes nominal names and every concept-bearing position in all base clauses: both GCI lists, existential and universal subjects/fillers, and both endpoints of lower and upper number restrictions. Role chains have no concept-bearing positions. `restrictSupport O` adds a negative unit GCI for each other index of the finite concept signature.

The model transformation keeps the same domain and every role relation, and interprets each concept outside this support as false. `consistent_restrictSupport` proves consistency equivalence in both directions. `loopFreeConsistent_restrictSupport` also preserves every specified loop exclusion. `isALCHOIQ_restrictSupport`, `isC2a_restrictSupport` and `noms_restrictSupport` preserve the checked small-core conditions and nominal list. `closed_restrictSupport` characterizes generated closed types exactly as original closed types contained in the support.

This transformation belongs **after the query counterexample is included**. It preserves consistency of the supplied ontology; it does not assert preservation of arbitrary later queries mentioning omitted concept names. The current typed-query path constructs the counterexample before normalized core search.

## Recursive nominal ownership

`SRIQN.Proc.NominalPartition N todo ty` says that every nominal in `todo` occurs in exactly one remaining core type, and that no nominal outside `todo` appears in those types. Nonnominal concepts remain unrestricted by this invariant.

`nominalPartition_nil` identifies the empty tail with an empty pending set. `nominalPartition_cons` removes the first type's owned nominals and forbids reuse in the tail, assuming `todo ⊆ N`. `nominalPartition_root` identifies the initial invariant exactly with the original `NomOK` condition, including duplicate entries in the source nominal list. The executable recursive generator and its integration are owned by the complementary search work; this module supplies the algebra, not an alternate decision procedure.

## Concrete diagnosis and limits

The actual fresh-Self rule-query counterexample normalizes from 15 concepts to 81 concept positions with two roles, four nominals, and no data atoms. Only 22 positions occur in the normalized ontology; 59 are unused. Bounded native stack samples locate the timeout in recursive closed-type generation on the checked small-loop-free route, not in anonymous-record construction or fallback routing.

Support restriction plus the first nominal-covered generator still timed out after 30 seconds under a 3 GiB address-space limit, with about 71 MiB resident memory. That failure remains in the receipt. A diagnostic that additionally forces all four nominals into the one-element core finds a model in 0.713 seconds wall time, including 634 milliseconds of search, at the same limit. The latter is deliberately a diagnostic restriction, not a complete algorithm: negative results under that restriction would not decide the original problem. It motivates exact ownership propagation, whose required invariant is proved above.

The four new proof/test modules compile, with nine printed capstones using only `propext`, `Classical.choice` and `Quot.sound`. Kernel controls cover every concept-bearing clause position, actual elimination of unused types, duplicate/missing nominal ownership, already assigned nominals, and unrestricted nonnominal names. Root test import is `ContextCalculus.SRIQN.NominalPartitionTests`. Evidence is in `results/goal-audit/core-support-partition`; no full production runtime success is claimed by this receipt.

The subsequent standalone check using the **exact fused ownership generator**, with no forced-nominal diagnostic GCIs, finds the actual normalized Self countermodel in **0.667 seconds** wall time (590 milliseconds of search), about 72 MiB resident memory under the same 3 GiB cap. This validates the normalized helper; the parent production rebuild and end-to-end query suite are separate checks. The earlier timeout and forced-ownership diagnostic remain unchanged in the receipt.
