# Exact nominal ownership: key timeouts remain

The native rule-query build passes and 12 of 14 controls pass under the
unchanged 3 GiB address-space and 45-second per-case limits. The original-source
fresh-Self query now passes. Both object-key cases still time out; no answer
is inferred. This is a historical failed validation, not a release gate pass.

The archive binds the source snapshot, harness, native binary hash and results.
Only the rule-query native target was built; the conditional whole-root build
did not run after the failing controls. Some archived source files therefore
belong to the prepared combined integration rather than this target's imports.
