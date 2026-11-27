# Checked production finite-cover classification

`KM_FINITE_COVER_CHECK=1` runs KM's production finite-cover SAT classifier and
requires an independent Lean check before publishing its class classification.
The checker reads the original Functional Syntax text and verifies the entire
candidate, including negative answers. Missing checkers, disagreement, declined
inputs, malformed checker output and timeouts produce no classification answer.

This mode is separate from the normal automatic router. It does not fall back
to an unchecked route. The default router and existing single-model exporter
keep their previous behavior.

```sh
KM_FINITE_COVER_CHECK=1 \
KM_FINITE_COVER_CHECKER=lean/.lake/build/bin/km-owl-finite-cover-publication \
  km classify ontology.ofn
```

Use `--route auto`, which is the default. The input must be plain UTF-8 OWL
Functional Syntax. The checked path reads the original file directly, and does
not certify XML/RDF conversion, import resolution or lenient source rewriting.
Only the class classification is supported: realization, property/value rows,
top rows, different-individual rows and model export are refused in this mode.

## What is checked

The production SAT search supplies consistency and one row for every source
class IRI. A `null` row claims the class is unsatisfiable. A superclass list
claims that the class is satisfiable and lists its strict named superclasses.

The independent checker parses the source itself and checks:

* The candidate class signature is exactly the source signature, including
  declaration-only classes, with no missing, extra or duplicated class rows.
* The consistency bit agrees with exhaustive model search.
* Every unsatisfiable/satisfiable class bit is correct.
* For every satisfiable source class and every other source class, membership
  **and absence** in its superclass row agree with semantic entailment.
* Superclass lists contain only source classes and omit self pairs.

Thus checking only the listed positive pairs cannot accidentally certify an
incomplete taxonomy. Inconsistent sources still require the complete source
class signature; the published unsatisfiable names come from that checked
signature, without another read of the user's file.

Both the SAT producer and checker consume one in-memory snapshot of the
original source. The checker receives a private copy of those exact bytes,
along with the candidate. Candidate names are full IRIs. The source-name
collector runs before simplification and preserves annotated declarations and
names in tautological axioms; the independent Lean signature comparison is
authoritative. The parser omits declarations of the actual OWL class constants.
The explicit IRI `<owl:Nothing>` remains an ordinary named class and is distinct
from the built-in shorthand `owl:Nothing`.

## Executable and proof boundary

`FiniteCoverPublication.checkPublication_sound` proves accepted signatures,
consistency and rows exact under `OWL.Semantics`.
`checked_inclusion_iff` gives the exact inclusion statement for each non-self
pair, including absent pairs. The checker uses the total finite-table reference
decision from `FiniteCoverDecision`, not the Rust clauses or SAT assignments.

The mathematical reference procedure searches all positive domain sizes up to
the source nominal-cover length, with no arbitrary search fuel. The production
producer retains its existing fragment and resource restrictions, including
its four-individual cover limit. The Lean checker currently requires an
explicit `SubClassOf(owl:Thing ObjectOneOf(...))` source axiom; other syntactic
ways of forcing a finite domain can therefore be declined even if Rust can
reason over them. All such declines withhold publication in this mode.

This establishes checked publication for the accepted finite-cover fragment.
It does not establish correctness of the Rust SAT search itself, completeness
outside that fragment, or correctness of the source parser/compiler. Native
execution and the existing parser remain in the trusted boundary. The
exhaustive reference is intentionally expensive and is not a performance
replacement for the production solver.

## Checker selection and interruption

The executable comes from `KM_FINITE_COVER_CHECKER`, then
`KM_LEAN_CHECKERS/km-owl-finite-cover-publication`, then the repository's normal
Lean build directory. An explicitly configured missing checker is an error.
When the shared checker log is active, acceptance or rejection is recorded as
the `finite-cover-source` family.

`KM_FINITE_COVER_CHECK_BUDGET_S` sets the checker time budget, default 300 seconds.
Expiration is an interrupted check, not a logical answer; the command publishes
nothing. The checker uses one Lean thread and a 64-MiB stack. Temporary snapshots
use KM's existing private run directory under `TMPDIR`.

## Regression checks

From the repository root, after building both executables:

```sh
python3 lean/testdata/finite-cover-publication/check.py \
  --checker lean/.lake/build/bin/km-owl-finite-cover-publication \
  --km /path/to/km \
  --work-dir .work/finite-cover-publication-tests
```

The suite checks valid candidates and semantic/signature tampering directly,
then tests production classification with the real checker and injected
missing, rejecting, declining, malformed and timed-out checkers. Wrappers also
alter the private candidate and source snapshot to ensure disagreement blocks
publication. The suite records outputs and exit codes in `results.json` and
limits each subprocess to one CPU, 3 GiB of address space and 45 seconds.
