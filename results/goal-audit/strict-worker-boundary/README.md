# Strict raw-worker publication boundary

Direct consequence-based, EL and tableau workers now refuse
`KM_CLASSIFICATION_CHECK=1` before parsing normalized input, including standalone
binary entrypoints. An original-source classification may launch unchecked
candidate workers using a private context that survives route refreshes and
thread clones; its final result still must pass the independent original-source
checker. No environment variable can grant that context to a raw worker.

The archived native controls cover all three worker families, all standalone
shims, mode-off preservation, supervised subprocess classification, forged worker
answers and missing/malformed/timed-out checkers. The initial harness attempt is
retained: tableau output used `consistent`, rather than the other workers'
`inconsistent` field, and the forced HT test needed to disable in-process HT to
exercise its subprocess. Both were test setup errors, not ignored engine failures.

Run `python3 verify.py` to check the archived evidence. Reproduce native controls
with `engine/tests/strict_worker_boundary.py --km KM --checker CHECKER --workdir
WORKDIR --cpu CPU`, where CHECKER is the original-source general classification
checker. The test constrains each invocation to one CPU, 6 GiB address space and
45 seconds, with one Lean thread.

This change closes a publication bypass. It does not certify Java transformations,
extended result rows, explanation extraction, or full OWL logical completeness.
The separate six-family candidate-query integration is not part of this receipt.
