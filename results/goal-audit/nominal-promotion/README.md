# Nominal promotion bounds

Four new Lean modules compile and pass 11 permitted-axiom audits. A separate
Lake build of the two importing capstone modules completes successfully.
The exact source hashes, original direct build logs and remaining premises
are recorded in `validation.json`.

The proof derives introduction depth from blocking and parent redirection,
then derives a finite bound on promoted roots without C2a or a finite model
domain. It covers the modeled return-edge operations. It does not yet prove
the full forest's termination, saturation or general model-to-certificate
construction. See
[`GENERAL-NOMINAL-PROMOTION-PROOF.md`](../../../docs/GENERAL-NOMINAL-PROMOTION-PROOF.md).

Verify the retained evidence from the repository root:

```sh
python3 results/goal-audit/nominal-promotion/verify.py
```
