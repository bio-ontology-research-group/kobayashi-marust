Harness for the model certificates of `docs/KONCLUDE-RUST-REFINEMENT.md`.

- `certrun2.sh FILE OUTDIR`: run `km classify --route ht_bridge` with
  `KM_HT_CERT_DIR` (set `KM_HT_NO_SATURATION=1` for certificate mode) and
  the Lean checker; prints `name fixN checker_rc first_reason`. Env `KM`,
  `CHK` (path to `lean/.lake/build/bin/km-ht-model-cert-check`), `KMT`
  (km timeout, s), `WITH_EXPORT=1` (also pass `--export-model`).
- `recheck.sh CORPUS OUTDIR NAME`: rerun only the checker.
- `unsep.py OUTDIR NAME...`: for each unseparated pair, the written
  structures (models or not) that separate it.
- `why.py NAME...` (edit `OUT`): failing axiom kinds of dropped structures.

Corpus: `python3 ../konclude-ht-nn/gen.py corpus1 300 1`.
