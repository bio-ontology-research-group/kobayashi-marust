# Finite-cover publication integration tests

Run from the repository root:

```sh
python3 lean/testdata/finite-cover-publication/check.py \
  --checker lean/.lake/build/bin/km-owl-finite-cover-publication \
  --km /path/to/km \
  --work-dir .work/finite-cover-publication-tests
```

Omit `--km` to run only the independent native candidate-checker tests.
For production coverage, always provide both binaries. Artifacts and the JSON
results log stay in the requested directory; subprocess temporary files stay
in its `tmp` child directory.

The suite covers complete positive/negative rows, class satisfiability,
consistency, exact source signatures, declarations and aliases, actual OWL
builtins versus ordinary builtin-looking IRIs, changed sources, and candidate
tampering. Production cases additionally require checker refusal, interruption,
missing executable and malformed output to withhold every answer. Extended
output requests and source conversion are also refused by the checked mode.

Test subprocess limits are one CPU, one Lean thread, a 64-MiB Lean stack,
3 GiB of address space and 45 seconds. Interruption is a failed test, never an
answer. The tested reference procedure has no arbitrary mathematical search cap.

The full guarantee and its limits are described in
[`docs/FINITE-COVER-PUBLICATION.md`](../../../docs/FINITE-COVER-PUBLICATION.md).
