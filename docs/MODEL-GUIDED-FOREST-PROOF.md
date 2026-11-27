# General nominal completeness: construction and certificate extraction

`ModelGuidedTermination.exists_quiescent` proves that every model of a
base ontology admits a finite reachable forest with no applicable
expansion or nominal-introduction operation. This closes the finite
construction/existence obligation left open in
`GENERAL-NOMINAL-PROMOTION-PROOF.md`. No `IsC2a` condition, finite semantic
domain, execution fuel, or assumed termination hypothesis occurs.

Certificate extraction is now proved too: every model supplies an actual
`RealisationN` over `Fin k`, with a nonempty core whose size has a
syntax-derived bound. Combining it with the existing forest soundness gives
completeness for the normalized ALCHOIQ nominal boundary. Executable search,
OWL transport and production refinement remain separate work; this does not
announce unrestricted SROIQ completeness or a completed release.

## Exact capstone interface

In namespace `ContextCalculus.SRIQN.ModelGuidedSlots`:

```lean
exists_quiescent
  (B : SRIQ.Ontology CName Role)
  (I : Interp D CName Role)
  (hI : SRIQ.models I B)
  (original : Finset D) :
  ∃ s, Run B I original s ∧ Quiescent B I original s
```

Concept and role types have `Fintype` and `DecidableEq` instances. The
domain `D` is arbitrary: no `Fintype D` or finite-domain premise is used.
The theorem accepts any finite initial roots, even the empty set; a
nonempty nominal core with all nominal denotations is provided separately
by `nominal_roots`. For a nominal ontology use `B = basePart O` and the
base model obtained from `models_iff`.

`Quiescent` means that none of the four defined operations applies. It is
the conclusion, not a supplied saturation assumption. `Run` is the
inductively generated relation from the specified initial forest using
the concrete Lean updates. The existence proof is classical and does not
constitute an executable search algorithm.

## Concrete state and preserved information

`ModelGuidedSlots` has finite sets of root model images, live copied
branches, and tree-to-core witness slots. Branches retain their structural
parent, slot, and original semantic image. Sibling slots are distinguished
by witness images; the parent image is excluded from other slots. All
edge labels are full labels from the fixed model. This is larger than the
older design's restricted witness labels but satisfies the same semantic
upper bounds and the finite-pattern argument.

Expansion creates an actual new root child, tree child, or core slot.
Tree expansion points directly only to original roots; a witness whose
image is a promoted root can remain a tree copy. Promotion deletes its
selected subtree, redirects its surviving parent, and deletes all
root-child subtrees with that promoted image. The deletion sets are
computed from branch ancestry, not supplied as an invariant premise.

`WellFormed` and its preservation theorems establish:

- original roots remain roots and cannot occur as tree images;
- every live branch is rooted and has a live unblocked tree parent;
- each slot uses a fixed model witness, separate from the parent image;
- core slots target current roots and occur only on unblocked nodes;
- core slots and child slots do not duplicate the same model neighbour.

`run_projection` proves that these concrete operations produce the
previously bounded promotion traces. The bound is thus no longer
conditional on a separate trace-refinement premise for this construction.
No claim of verifying the Python prototype is needed or made.

## Why a finished state exists

`ModelGuidedFinite` proves that one fixed finite universe contains all
reachable roots, nodes, and slots. Roots lie in the counted-neighbour
envelope already proved finite. Unblocked node depth is bounded by the
number of pair patterns; a blocked leaf can be one level deeper. Each
node chooses from its model element's fixed finite witness list.

Finiteness alone would permit cycles. `ModelGuidedObstruction` supplies
the missing argument: a position is obstructed when its first child image
has become a root or a tree slot on its path has become a core slot.
Live nodes are unobstructed. NI makes every removed position obstructed;
every operation preserves all previous obstructions.

A position is observed if it is live or obstructed. Both the observed and
obstructed sets grow monotonically. Every operation strictly changes at
least one finite position: expansion observes a new position, while NI
obstructs its previously live position. `step_progress_lt` proves that
the sum of the two finite cardinalities strictly increases.

`exists_quiescent` selects a reachable state of maximum progress from
the proved finite state space. An enabled operation would contradict
maximality. This establishes existence of a finite saturated run directly;
it does not assume a fair scheduler, a loop limit, or a successful test
execution of a prototype.

## Certificate extraction

`ModelGuidedRun.quiescent_coreLabel_uncounted` proves the exact formula
used by `SupportsN.unc`: no applicable NI rule implies that each extracted
core-entry label is uncounted at its target. `run_preserves_nominals`
transports nominal-denotation coverage in the initial roots to absence of
nominal names in all tree nodes.

`ModelGuidedStars` proves that quiescence covers every semantic witness
at roots and unblocked tree nodes. The resulting finite neighbour sets
satisfy `StarOK`, including at-most constraints, by their inclusion in
the original model. Separate theorems prove that parent, core, and child
positions have disjoint model images; deduplication of the semantic
neighbour set therefore does not conceal duplicate slots.

`ModelGuidedRecords.record_representative` assigns every live blocked node
an unblocked representative with the same structural record. Records inspect
anchor/child constructors; a tree parent whose image is a promoted root
remains a tree parent. `ModelGuidedExtraction.liveRecords_selfSupp` constructs
every support field, preserving multiplicities when different semantic
images have identical type/label descriptors. `realisation_of_quiescent`
constructs the actual `RealisationN` from the reached state and nominal
coverage.

`ModelGuidedCompleteness.model_has_bounded_realisation` composes this
extraction with termination, nonempty initial nominal roots and the proved
promotion bound. Its core bound depends only on the source's number bounds,
nominal names and finite concept/role vocabulary; it is not supplied fuel.
`consistentN_iff_bounded_realisation` gives both directions for `IsALCHOIQ`.

Finally, `ModelGuidedReindex.RealisationN.reindex` transports core entries by
permutation to preserve multiplicity. `general_nominal_complete` gives
`ConsistentN O` implies a realisation on some `Fin k` with
`0 < k` and `k ≤ nominalCoreBound O`. It assumes neither C2a nor finite
semantic domains, a completed run, a progress bound, or a support table.

## Validation and scope

The seven modules `ModelGuidedSlots`, `ModelGuidedInvariant`,
`ModelGuidedRun`, `ModelGuidedStars`, `ModelGuidedFinite`,
`ModelGuidedObstruction`, and `ModelGuidedTermination` are directly compiled
against the isolated project artifacts and pinned dependencies with Lean
`v4.30.0-rc2`, one worker, CPU 5, and a 65536 KiB stack. The previously
compiled promotion modules are separate dependencies. A joint import/axiom audit confirms standard
axioms only: `propext`, `Classical.choice`, and `Quot.sound`.

The four extraction/completeness modules also compile with the same permitted
axiom set. A full aggregate Lake build passes (8,896 targets), and the root
import and routing axiom gate register the capstones. Retained source and
build evidence is in `results/goal-audit/general-nominal/`.

The original C2a procedure remains intact while the new general procedure is
connected to the larger bound. Full OWL support still needs the other
translation conditions: in particular, the current Self encoding has its
own nominal-loop restriction, and the role-language obstruction is separate
from this normalized nominal proof. No practical runtime bound is claimed.
