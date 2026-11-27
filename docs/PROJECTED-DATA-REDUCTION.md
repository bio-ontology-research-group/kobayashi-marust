# Projecting datatype constraints before general nominal search

The old general datatype reduction enumerated every object-concept type before
checking its datatype obligations. A retained rule/property-query diagnostic has
132 object concepts but only two concepts that activate datatype constraints.
The old native query checker exhausted a 3 GiB address-space limit during
`allTypes → badQF → reduceNQ`, before the optimized nominal search started.

`SRIQD/DataSubjectProjection` collects the subject concepts of data existential,
universal, lower-count and upper-count clauses. Data satisfaction depends only
on the intersection of an object type with those subjects. Satisfaction is
downward closed; failure is upward closed. Consequently each failing projected
pattern can be forbidden by its positive conjunction implying bottom. This
produces the same models as the full reduction without claiming that the two
clause lists are equal. Object clauses and unconditional data-role inclusions
remain in their original semantic obligations.

`SRIQN/ProjectedDataReduction` transports this equivalence through nominal
requirements, transitivity encoding and datatype-cell partitions. The same
interpretation is retained, so excluded role diagonals are preserved. Both
Boolean outcomes and every hint are preserved. Outside the loop-free solver's
admitted object fragment its old implementation remains the fallback.

Two independent preprocessing repairs accompany the projection:

- `NominalFactShared` computes each nominal's positive/negative bounds once per
  propagation step. Exact equality theorems cover the step, finite iteration and
  prepared ontology.
- `NominalFactRoleClosure` propagates an existing nominal edge through an
  explicit singleton role inclusion. Every added fact is proved true in every
  original model. Any finite propagation prefix preserves all original models;
  failure to derive a contradiction is never a consistency answer.

`NominalFactSharedSearch` composes these facts with the existing complete
ordinary and loop-free searches. `ProjectedDataRuntime` supplies two compiler
replacement equalities for the datatype-cell wrappers. It must be imported
before frontend callers are compiled. No source-admission guard, query binding,
DL-safe rule domain or source individual is changed.

## Validation and remaining limit

Direct Lean compilation checks all new theorems with only the standard axioms
(propositional extensionality, choice and quotient soundness). Executable small
controls compare all projected/full datatype bits under zero, finite and
unbounded cardinality oracles, exercise every datatype constraint form, and
check ordinary/loop-free nominal contradictions.

Private native diagnostics preserve the exact original rule source and a
3 GiB address-space limit with a 45-second deadline. Projection removes the
allocation failure. A separate source with 136 normalized concepts and one data
assertion returns both a true and a false class-assertion answer in less than
0.2 seconds. The original positive role-inclusion query succeeds after role
propagation; reverse-inclusion still times out in type-family enumeration.
This is a memory and preprocessing repair, not evidence that every query on the
retained source now finishes. The old OOM, intermediate timeouts and current
outcomes are retained in `results/goal-audit/projected-data-reduction/`; the verifier checks
19 standard-axiom capstones, 20 direct execution controls and the recorded
positive/negative outcomes, including all six remaining role-probe timeouts. No failure or deadline produces a semantic Boolean.

The independent Java property-query reduction is a separate change. Its source
freshness proof does not by itself solve the remaining search cost, and this
slice does not remove the production nominal/inverse/number rule fence.
