# Complete finite-cover reference evidence

The source in `validation.json` builds the complete Lean library and the native
finite-cover reference. All 2,516 distinct printed theorem audits use only
`propext`, `Classical.choice`, and `Quot.sound`. The build reuses pinned cached
dependencies; it is not a clean bootstrap or a completed release gate.

The native regression driver passed 77 checks: 59 completed decisions and 18
expected declines or usage/IO errors. The retained `native/results.json` records
actual exit status, stdout, stderr, and elapsed time for every case. The driver
also checks exact expected Boolean answers and query metadata; its source hash
is included. General axiom queries retain the exact query document in output,
with a typed equation connecting that document to the decided axiom. The
interpreted probe log records 61 additional checks.

The mathematical search enumerates every interpretation on domain sizes one
through the explicit nominal-cover length. It includes aliases, anonymous
individuals, query-only symbols, and arbitrary supported object-axiom queries.
There is no arbitrary fuel. Process timeout or resource exhaustion is not an
answer. This is complete for the supported object-only cover semantics, not
for unrestricted SROIQ, datatypes, or Rust's SAT implementation. Some abstract
tests exceed OWL 2 DL global syntax restrictions; no global conformance claim
is made.

`CountedNeighbours` is built and audited here too. Its bound on immediate
counted neighbours needs no C2a premise and no finite model domain. It does
not bound recursive promotion depth or prove general nominal completeness.

From the repository root, verify retained hashes and outcomes with:

```sh
python3 results/goal-audit/finite-cover-reference/verify.py
```

To rebuild and rerun, use the commands in
[`lean/testdata/finite-cover-reference/README.md`](../../../lean/testdata/finite-cover-reference/README.md).
`lean-build.log` records the successful root build. The five production
certification gates are tracked separately; this receipt does not claim they
passed or that a release was published.
