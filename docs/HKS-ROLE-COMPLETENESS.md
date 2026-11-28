# Completeness scope: SROIQ-regular role hierarchies

Decision (Robert, 2026-11-27): the completeness release targets a complete,
always-terminating decision procedure, with role admission restricted to the
SROIQ regularity condition. Inputs admitted only by the weaker printed OWL 2
property-order bullets are outside the guarantee. Those inputs include the
context-free grammar encodings, for which no complete, always-terminating
procedure exists.

## The condition

`SROIQ/HKSRegularity.lean`, `HKSOrder`, states Definition 2 of Horrocks, Kutz
and Sattler, *The Even More Irresistible SROIQ* (KR 2006), on KM's clause form.
Roles are compared up to hierarchy equivalence, as in footnote 2 of that paper.
A strict order on roles must satisfy the following:

* irreflexive, transitive, `R ≺ S ↔ R⁻ ≺ S`, and invariant under role equivalence;
* every single-role inclusion `R ⊑ S` has `R` equivalent to `S` (this covers
  `R⁻ ⊑ R`) or `R ≺ S`. The printed OWL 2 bullets omit this condition;
* every other inclusion `w ⊑ S` is transitivity up to equivalence, or has all
  children `≺ S`, or one end equivalent to `S` with the remaining children `≺ S`.
  This includes reflexivity, where the body is empty.

## Proved results (only `propext`, `Classical.choice`, `Quot.sound`)

* `HKSRegularity.strongRanking_of_hks`: every such order yields a
  `StrongRanking`. The rank is the number of strictly lower roles under the
  order closed under inverting the larger role.
* `HKSRegularity.admittedB_of_hks`: the automatic strong role compiler accepts
  every SROIQ-regular hierarchy; `compiled_exact_of_hks` gives exact DFAs.
* `HKSRegularity.nonregular_not_hks`, `printed_order_not_hks`: the two
  boundary examples admitted by the printed OWL 2 order are not SROIQ-regular.
* `OWLFrontend/HKSCompleteness.lean`,
  `owlStrongNominalConsistent_total_of_hks` and
  `owlStrongNominalConsistent_decides_of_hks`: on every input whose translated
  role hierarchy is SROIQ-regular, with simple counting roles and supported
  datatype atoms, the general nominal procedure always returns an answer. That
  answer is exactly OWL 2 consistency at `owl2MapP pat` for every pattern
  reading. No fuel, state list, hint, finite-model or C2a premise is used.

Released in KM 1.8.0. Both modules compiled against the 18:05 full Lake build of this branch and are
imported by the root `ContextCalculus.lean`. A full root rebuild and the
whole-project axiom audit have not yet been rerun with them.

## Still open for the completeness release

1. The condition is stated on the translated clause ontology (`objC`), not on
   OWL syntax. An OWL-syntax statement, and a decidable admission check equal
   to it, would make the admission boundary easier to audit. The executable
   guard `StrongRoleCompiler.admittedB` already contains every SROIQ-regular
   hierarchy.
2. Datatype facets outside `drSupported`, notably `xsd:pattern` with its regular
   expression semantics, are still declined. They need cell/automaton proofs.
3. Production admission (Rust conformance) still implements the printed OWL 2
   order. A completeness mode must route admitted inputs to the checked
   procedure and refuse the rest.
4. Query families beyond consistency need the same HKS corollaries. The
   strong-route Self and row modules already exist.
5. Exact-source release gates and the release itself.
