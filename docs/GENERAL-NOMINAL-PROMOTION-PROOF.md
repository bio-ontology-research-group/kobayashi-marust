# General nominal promotion: proved bounds and remaining construction

The new Lean modules prove a bound on the number of promoted roots for the
model-guided return-edge transition system. Introduction depth is derived
from blocking and parent redirection, not assumed. These results apply to
arbitrary interpretation domains, including infinite domains, and require
no `IsC2a` restriction. Full nominal model-to-certificate completeness is
still open: the witness-slot forest and its termination/extraction remain
to be formalised.

## Mathematical interface

Fix a model `I` of the base ontology, with finite concept and role
vocabularies. `CountedEdge B I x y` means that the model edge from `x` to
`y` counts towards some applicable at-most clause at `x`. Let `b` be the
sum of all the ontology's at-most bounds. The existing
`counted_neighbours_bound` theorem supplies the exact finite set of such
`y`, of cardinality at most `b`, for each `x`.

`PromotionEnvelope` proves that model elements reached within `n` counted
edges of an initial root set of size `r` form a finite set of size at most
`B(b,r,n)`, where `B(b,r,0)=r` and
`B(b,r,n+1)=r+b*B(b,r,n)`. This does **not** assert that transitive counted
closure is finite. Infinite chains are permitted.

`PromotionTrace` derives the required depth bound. A branch records its
root, copied model elements, and slots. Its patterns are triples of child
type, fixed tree-edge label, and parent type; anchor records do not
contribute a pattern. An unblocked branch has no repeated pattern, so its
depth is at most `P+1`, where `P` is the number of all such triples.
Tree-edge labels are an explicit parameter: they can be the model labels
or the symmetric witness labels used by the construction. The bound counts
all labels, so it does not require the minimal-label restriction in the
older design's sharper estimate.

The trace's invariant is stronger than a root-depth bound: a return from
branch `p` to core element `d` has a counted path from the initial roots to
`d` of length `n`, with `n + depth(p) ≤ P+1`. Exposing an unblocked return
to an original root establishes this with `n=0`. Promoting the branch tip
extends the path by one; redirecting its tree parent consumes one tree
edge. Deletions preserve the invariant. Thus every promoted root lies in
the finite envelope of depth `P+1`.

`NominalPromotionBound` constructs initial roots from the nominal
denotations of any nominal model, using one arbitrary domain element when
there are no nominals. Aliased nominal names are allowed. Every permitted
run then has at most `B(b,max(1,number of nominal names),P+1)` roots.

## Link to the existing construction

The operation audit is against `tools/c2-proto/steer.py` and the rules in
section 3.4 of `docs/V1.7.0-C2-NOMINALS-DESIGN.md`:

- At lines 162–165, root expansion can point to any current root. This is
  a core-to-core edge, so it creates no tree return.
- At lines 171–178, tree expansion points directly only to original
  nominal elements (`nom_el`). A witness whose image is a promoted root
  still becomes a tree child. This restriction is essential: permitting
  arbitrary new returns to promoted roots would invalidate the proof.
- At lines 123–151, NI selects an unblocked node with a counted core
  return. It promotes that node's image and deletes its subtree. A core
  parent produces a core-to-core edge; a tree parent produces exactly one
  inherited tree return.
- At lines 152–156, redirecting other root children deletes their
  subtrees and modifies core slots only. It cannot create another tree
  return. It may delete the newly inherited return as well.
- At lines 140–145, existing-root reparenting changes introduction
  bookkeeping. Our invariant uses existence of counted model paths, so
  it is independent of those mutable parent pointers.

`PromotionOperations.promotionRun_nominalIntroduction` formally embeds the
combined NI update into the trace: insert the promoted image, optionally
add its counted parent return, and keep any collection of surviving
returns. It allows arbitrary ordering and deletion, including deletion of
the inherited parent. `countedEdge_of_witness` proves that counting under
any witness label contained in the model label entails model counting.
The trace can overapproximate actual returns using full model labels;
the concrete scheduler need not promote every such observed return.

There is no existing Lean witness-slot forest to instantiate this
projection with. The operation audit is therefore **not** a mechanised
refinement proof of the Python program. In particular, the Python
prototype's finite model domain and bounded execution loop are not
premises of the new Lean theorems, nor do its executions establish the
missing general theorem.

## Remaining premises and next proof

The final bound assumes a `PromotionRun`; it proves its depth and root
bound without assuming either bound. The run exposes only unblocked
returns to original roots and inherits other returns only through parent
redirection. All counted edges are checked in one fixed semantic model.
Finite vocabularies are required; finite domains, unique nominal names,
`IsC2a`, bounded execution fuel, and prebounded introduction depth are not.

The next substantive step is a Lean witness-slot forest with immutable
model images and edge labels. Prove its initial-state invariant and that
every expansion or NI operation projects to these traces, including the
subset obligation for surviving returns. That proof must also retain
local witness distinctness and role-label soundness, rather than just
root bounds. Then derive termination from finitely many bounded-depth
slot positions and the fact that a deleted position is never recreated;
finally extract a `RealisationN` satisfying counted-entry exclusion and
all star/support obligations. None of those conclusions follows from
bounded fanout alone, and none is claimed here.

## Validation

All four new promotion modules directly compile with Lean
`v4.30.0-rc2`, one worker, pinned to CPU 5, using the isolated project
output tree and pinned package dependencies. Printed theorem axioms are
only `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted
proofs. Exact hashes and build logs are recorded in
`results/goal-audit/nominal-promotion/validation.json`. A separate Lake build
of the registered capstone modules also passes (774 targets). The root import
and routing axiom gate register the new endpoints; the full production gates
remain a separate obligation. No existing nominal procedure is replaced.
