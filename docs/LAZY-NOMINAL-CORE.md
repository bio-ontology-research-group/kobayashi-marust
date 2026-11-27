# Exact core checks without anonymous-record enumeration

The native rule-query failures exhausted 3 GiB while `tyCheck` constructed
`aliveN`, before useful finite-core checks. The normalized failing cases have
14–43 concepts and one role; their lower-bound targets are nominal concepts.
This permits an exact decision without constructing the anonymous-record set.

`LazyCoreCheck.NoAnonymousLower B N ty` checks that every lower requirement
active at a candidate core type targets a member of the nominal list N.
`alive_anchor_no_nominal` derives that an alive anonymous child contains no
nominal. Thus its contribution to each such lower bound is zero. Dropping those
children preserves lower counts and cannot violate upper bounds or the existing
edge checks. `supBlkN_core_iff` proves that full support is equivalent to checking
only the core neighbors, for every candidate label assignment.

`tyCheckLazy_eq` proves equality with the original Boolean checker for all
ontologies and core assignments. On the checked domain, both true and false
answers avoid `aliveN`. Outside it the existing checker remains the fallback.
This is stronger than trying a finite-model witness and falling back whenever
that witness fails. `LazyCoreLoopFree.tyCheckLoopFreeLazy_eq` proves the same
result with the original forbidden diagonal-role checks retained.

An early version still invoked the legacy `StarOK` decider, which enumerates
concept subsets. The existing proved `CheckFast` replacement must be imported
before the new decider is compiled. The final generated C calls `starOKB` and
places `aliveN` only in the guard-false branch. Importing the replacement late
from a project root would not repair already compiled checker code.

Five standalone native controls with 43 concepts pass: a satisfiable nominal
lower bound, a contradictory lower/upper pair, a missing nominal, an allowed
nominal loop, and a forbidden nominal loop. Together they finish in 0.072 seconds
with peak child RSS 64,552 KiB (about 63 MiB), under a 3 GiB address-space cap and
30-second deadline. The logical equality proofs use only the standard axioms.
No native binary is retained in the receipt.

This helper does not prune the concept-type list, reduce the general core-size
bound, or change OWL admissibility. The complementary pruned-type and justified
small-bound search integration is separate. Core label enumeration is still
finite and potentially exponential in the core size and number of roles; the
three-GiB observation applies to these controls, not arbitrary ontologies.
Production whole-query regression validation follows the coordinated rebuild.

Source/hash/axiom/runtime evidence: `results/goal-audit/lazy-nominal-core/`.
