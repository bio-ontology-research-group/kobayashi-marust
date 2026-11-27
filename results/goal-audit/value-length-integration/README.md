# URI/binary length integration evidence

The full 12,826-job integrated build passes with unchanged sources. All 37 before-controls and 80 after-controls pass, using a copied native executable. The default verifier checks these results. The aggregate project axiom audit is recorded separately.

`manifest.json` binds six new modules, six modified modules and their complete
local import closure, plus the 37-case fixture suite. The new main regression
import is `ContextCalculus.OWL.Datatypes.OracleValueLengthTests`. `capstones.txt`
lists the integration declarations; 36 printed audits in the successful direct
proof logs use only `propext`, `Classical.choice` and `Quot.sound`. This includes
`cellSpec`, `evalCell_correct`, `ext_iff_drEval`, `oracleSpec_owl`, preservation of
the original seven string kinds and the updated fast frontend hash consumer.

The original executable passes all 37 before-controls: newly enabled URI/binary
restrictions decline, invalid bounds still reject, pattern still declines and
previously supported controls succeed. Every record binds the actual executable
SHA256; each harness checks the executable is unchanged after the run. The broad
reference checker uses the existing 6 GiB address-space cap, one CPU, one thread
and 30 seconds per case. A timeout or process failure is never a semantic result.

Reproduce after rebuilding the parent project root and reference executable:

```
python3 lean/testdata/value-lengths/check.py BINARY --cpu 5
python3 lean/testdata/string-lengths/check.py BINARY --cpu 5
python3 lean/testdata/refined-strings/check.py BINARY --cpu 5
```

Store the JSON-lines outputs respectively as `native-after.jsonl`,
`string-lengths-after.jsonl`, and `refined-strings-after.jsonl` in this receipt.
The old string suite now expects success for its URI and hex length cases.
The new suite includes positive/contradictory lengths, empty values, infinite
tails, decoded binary aliases, exclusions, exact 255-value capacity and 256-value
overflow, constructor disjointness, URI scalar length and preserved refusals.

Run `python3 results/goal-audit/value-length-integration/verify.py --current` to
check the complete receipt. `--proofs-only` explicitly skips the pending native
after-controls. `source_commit` is initially null and should be bound to the
coherent source commit after integration; archived verification then uses that
commit, while `--current` additionally compares working sources.

See `docs/URI-BINARY-LENGTH-FACETS.md` for the exact map semantics and remaining
facets. This work neither changes literal interpretation nor claims complete
standard pattern support or full OWL completeness.
