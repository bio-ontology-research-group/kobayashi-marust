# Exhaustive finite-cover reference regressions

These checks exercise the complete object-only nominal-cover reference
procedure. They test both positive entailment and counterexamples, including
symbols introduced only by the query. They do not certify the Rust SAT solver
or unrestricted SROIQ reasoning.

## Native CLI

From the repository root, after building `km-owl-finite-cover-reference`:

```sh
python3 lean/testdata/finite-cover-reference/check.py \
  --reference lean/.lake/build/bin/km-owl-finite-cover-reference \
  --work-dir .work/finite-cover-reference-tests
```

The script records each command's output, exit status and elapsed seconds in
`results.json` under the chosen work directory. Source and query fixtures are
also kept there. It checks the JSON format, Boolean result, and exact query
metadata, and requires declined requests to emit no answer on standard output.
For general axiom queries, the output retains the exact query document; its
parsed axiom and the decision are tied by a Lean equation. Query documents may
use prefixes and annotations but must contain one axiom, without declarations.

The 77 cases cover 59 completed decisions and 18 expected refusals or usage
errors. They include consistency, arbitrary class inclusions, instance queries,
anonymous source and query individuals, fresh symbols, full IRIs and built-in
class spellings, equality, cardinalities, inverse properties, property chains,
property queries, inconsistent covers, unsupported sources and queries, and
the single-axiom query-file requirement. The explicit IRI `<owl:Nothing>` is
tested as an ordinary class separately from the shorthand `owl:Nothing`.

Each native subprocess uses one CPU, one Lean thread, a 64-MiB Lean stack,
a 3-GiB address-space limit, and a 45-second timeout. A resource failure is a
failed test, never a logical answer. These limits belong to the test harness;
the reference procedure has no arbitrary search cap. Multi-property examples
use one-object covers to keep this exhaustive regression suite small.

## Executable Lean probes

`Probe.lean` contains 61 additional interpreted checks of the same executable
decision functions. Run from `lean/` with the project's dependencies built:

```sh
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 \
  lake env lean -j1 -s65536 testdata/finite-cover-reference/Probe.lean
```

These checks include every supported object constructor family, explicit empty
covers (which the source parser does not permit), and named versus anonymous
individuals with identical text. Every mismatched result raises an error.
They use `#eval`, with no `native_decide` or added proof axioms. Loading Lean's
proof dependencies for this interpreted test needs more virtual address space
than the native CLI; the development run used a 6-GiB address-space limit.
