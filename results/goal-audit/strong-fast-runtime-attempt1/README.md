# Rule runtime repair: three timeouts remain

The exact native build succeeds and 11 of 14 controls pass under the unchanged
3 GiB address-space and 45-second per-case limits. The preceding array-runtime
candidate passed only 6 of 14, with eight out-of-memory failures. The remaining
three cases here time out: fresh-self-role, object-key-equality, and
object-key-fresh-outside-domain. No answer is inferred from those failures.

This archive binds the full imported source snapshot, harness, native binary
hash and results. It is a historical failed validation, not a release gate pass.
The independent whole-project build and further runtime repairs are not part
of this receipt.
