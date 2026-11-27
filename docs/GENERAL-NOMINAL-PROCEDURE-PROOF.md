# General nominal procedures: exactness and executable validation

The new normalized nominal procedure is exact for all ALCHOIQ ontologies
at its input boundary, without the former C2a restriction. It is backed
by model-guided finite-core construction over arbitrary interpretation
domains, including infinite ones. The existing C2a procedure remains
unchanged. Separate source-to-OWL transport and default production routing
are outside this procedure slice.

## General procedure and certificates

`GeneralProcedure.searchGeneralN_iff` proves
`searchGeneralN O = true ↔ ConsistentN O`, assuming `IsALCHOIQ O` and
finite indexed concept/role vocabularies. `consistentGeneralN_iff`
provides the same equivalence for every optional hint.
`cert_complete_general` proves that every consistent ontology has a
nonempty, bounded core certificate accepted by the existing mandatory
hint checker. This conclusion uses general nominal model construction;
it no longer assumes a small-core completeness premise or C2a.

The search reuses the existing closed-type enumeration, record
elimination, local support checks, and symmetric core labels. Its general
core bound is derived from syntax, not selected as an execution cutoff.
`searchUpTo_c2a` proves definitional agreement with the old small-bound
search, whose source and default behaviour are preserved.

## Avoiding eager construction of the bound

The geometric bound can be too large even to represent as a natural
number. `GeneralBoundCheck` compares a proposed core size against it
without constructing the bound. It computes the finite-pattern count
arithmetically and repeatedly applies the inverse geometric inequality to
the candidate size. With the nonempty initial core, the candidate strictly
decreases on every recursive comparison; zero branching exits immediately.
`coreBoundAtLeast_iff` proves that this comparison is exact.

`GeneralStreaming.streamSearch` receives a computable guard and an erased
proof that the guard defines a finite initial interval. The proof's
potentially enormous bound is used only for termination. Runtime streams
core sizes and stops after the first accepted core. `funsAny` streams type
assignments instead of constructing all functions over a core.

Individual concept types and per-core record/label checks still use the
existing enumeration machinery. The algorithm is total, but these changes
make no general practical-performance claim for its large worst-case
search space.

## Loop-free procedure for Self elimination

`GeneralLoopFreeProcedure` checks a supplied list of forbidden diagonal
roles on every core element, including promoted anonymous roots.
`searchLoopFreeGeneralN_iff` and `consistentLoopFreeGeneralN_iff` characterize
`LoopFreeConsistentN O lam`, not unrestricted consistency.

Hint acceptance checks the same diagonal restriction before the ordinary
model checker. `checkLoopFreeHint_sound` and
`checkLoopFreeHint_complete` prove both directions. The enumeration also
requires all chosen symmetric core diagonals to satisfy the exclusion.
The semantic construction preserves these restrictions through extraction,
reindexing, and forest reconstruction. This is the additional premise
needed for a sound general Self encoding; removing C2a from the older
nominal-only loop argument alone would not suffice.

## Formal and runtime regression evidence

`GeneralProcedureExamples.infiniteChain` has a named root with no
predecessor, a successor at every element, and at most one predecessor
per element. The module proves a model over the natural numbers, proves
that no finite model exists, proves the ontology is outside C2a, and
proves acceptance plus existence of an accepted certificate. Thus this
example cannot be handled by finite-model enumeration alone.

The compiled `km-general-nominal-tests` executable passed eight checks
in 0.07 seconds with one CPU, one Lean worker, a 64 MiB stack, a 3 GiB
address-space limit, and a 60-second timeout:

- exact comparison against an infeasibly large geometric bound;
- early search success with that bound present only in an erased proof;
- early success among `2^40` possible assignments without listing them;
- old and new acceptance of the empty C2a ontology;
- old and new refusal of a contradictory C2a ontology;
- actual execution accepting the proved infinite-only, non-C2a example.

The separate loop-free examples prove that a forced nominal self-loop is
consistent ordinarily and inconsistent under exclusion of its diagonal
role, while the infinite-chain example remains consistent with that role
loop-free. Its six-check native target validates ordinary versus
restricted hint acceptance, acceptance of the same hint without an
exclusion, and the forced-loop distinction; native
results are recorded separately when available.

The first attempted interpreter run could not load compiler artifacts
within the 3 GiB address-space limit and failed before running tests. It
was not counted as a semantic result. The native executable passed under
the unchanged limit. The harness treats timeouts and process failures as
failed validation, never as ontology answers.

Direct compilation and standard-axiom audits cover the new mathematical
capstones. The parent's exact-source Lake/native build passed, followed
by the bounded native checks above. Exact hashes and logs are recorded in
`.work/general-procedure-validation.json`; proof construction evidence is
in `.work/model-guided-validation.json`.
