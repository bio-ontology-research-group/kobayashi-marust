# General nominal Self reference

The new Self reference handles general nominals using a proved restriction
on the finite core's diagonal labels. It removes the C2a restriction from
the existing Self encoding without assuming that promoted core elements
have nominal names. Existing routes remain unchanged.

## Why plain general consistency is insufficient

The existing number-shift encoding represents selected self edges by fresh
concept names. Its backwards direction requires the encoded model to have
no loops on the controlled roles: adding the represented self edge must
supply a new neighbour where the lower/upper counting clauses shift by one.
The previous proof obtained that property through C2a and `LoopNom`, since
the encoding forbids controlled loops at every named nominal.

General nominal models may force a loop at an unnamed singleton. Thus it
would be incorrect to erase `LoopNom` and run ordinary general consistency
on the encoded ontology. The new decision instead searches only finite
cores whose diagonal labels omit all controlled roles.

## Proved construction

`ModelGuidedLoopFree.lean` defines semantic loop exclusion (`LoopFreeOn`),
finite-core diagonal exclusion (`DiagonalFree`), and consistency with loop
exclusion (`LoopFreeConsistentN`). The existing model-guided construction
keeps full semantic labels on its finite core, including promoted roots.
Therefore a model with excluded loops produces a core with excluded
diagonal roles within the same proved nominal core bound. Reindexing the
core to `Fin k` preserves that property. Conversely, `forestN_loop` shows
that every loop in the reconstructed forest lies on a core diagonal, so
the finite diagonal condition excludes all controlled loops in that model.

`SelfLoopFree.lean` proves the existing Self encoding exact between source
Self consistency and loop-free encoded consistency. The upwards model
construction explicitly removes controlled self edges. The backwards
proof uses their absence directly for number shifts and Self clauses;
it neither assumes C2a nor requires loops on other roles to be nominal.

`GeneralLoopFreeProcedure.lean` (certification agent) implements the
constrained finite search and checks the same diagonal condition on hints.
A hint that is valid for ordinary consistency but has a forbidden core
loop cannot authorize a Self answer. Its exactness follows from the
bounded loop-free realisation theorem, not from an assumed solver property.

`GeneralLoopFreeDataParts.lean` reuses the bounded datatype-cell reduction.
Datatype completion leaves object roles unchanged and therefore preserves
loop exclusions in both directions. The Self encoding is already ALCHIQ;
this path reduces it directly, without a redundant transitivity-closure
step between the diagonal check and reconstruction.

## OWL source and queries

`GeneralSelfReference.lean` reuses existing source translations for nominal
classes, property chains, reflexivity/irreflexivity, `ObjectHasSelf` class
expressions, disjoint unions, and typed anonymous individuals. The source
checks retain role regularity screening, closed role-language exploration,
simple roles where required, the loop-role conditions, successful role/class
lookup, and supported datatype atoms. There are no C2a checks in this route.

`owlGeneralSelfConsistent O hint : Option Bool` has an exact source theorem
under `owl2MapP pat` and an exact `isSome`/`GeneralSelfAdmitted` theorem.
`generalSelfAdmittedB` evaluates just the admission checks without running
core search. Every reading of supported datatype patterns and every hint
is covered by the returned-value theorem.

`GeneralSelfRows.lean` provides `owlGeneralSelfQuery O q hint`, with the
same typed `GeneralNominalQuery` used by the non-Self general route:
named-class subsumption, class assertions with admitted class expressions,
same/different individuals, and positive/negative role assertions.
Counterexample axioms are added to the source before rewriting, so query
symbols and named/anonymous distinctions remain bound to that source.
The admission theorem concerns the actual counterexample ontology.

## Evidence and limits

All new proof capstones directly compile with only `propext`,
`Classical.choice`, and `Quot.sound`. No new axioms, `sorry`, or
`native_decide` are used. `lean/testdata/general-nominal/SelfAdmission.lean`
contains 18 interpreted parsing/admission checks. They include general
nominal forced loops, adding irreflexivity to that example, positive and
negative Self expressions, typed anonymous queries, all six query forms,
and retention of the non-simple negative-Self refusal.

The optional native `km-owl-reference --procedure sroiq-general` route
now handles consistency and named-class type queries, with optional hints;
`--check` evaluates exact source/query admission without search. It first
uses the ordinary general route when admitted, otherwise the Self route.
The default remains unchanged and unsupported row modes explicitly refuse.
Built-in class IRIs are parsed as built-ins, while bracketed short strings
such as `<owl:Nothing>` remain ordinary IRIs. Anonymous individuals and
named IRIs with the same spelling remain distinct and output records their
kind. Published results are tied to exact evaluated source/query equations.

`GeneralNominalHintFast.lean` proves hint-first compiler implementations.
These avoid constructing all forbidden datatype types before accepting a
valid supplied certificate; Self certificates still check every controlled
core diagonal. They preserve the total search definitions and impose no
arbitrary fuel bound. Resource failures do not publish negative answers.

The rebuilt native target passed 35 of 35 bounded smoke tests in 2.15 seconds
of combined child wall time. Each process had one CPU, one Lean thread, a
3 GiB address-space limit and a 45-second timeout. Tests cover actual true
and false answers, built-in binding, named/anonymous collisions, exact
admission, refusals, a supplied Self certificate and unchanged default
selection. Admission controls on larger nominal examples do not establish
that exhaustive search is practical for them. Source/binary-bound evidence
and a verifier are in `results/goal-audit/general-dispatch/`.

The independent role-language admission limitation remains; this is not
full unrestricted SROIQ completeness or refinement of the production
engine's transitions. Whole-release certification remains a separate gate.
