# Exact requested typed-query batches

`Binding.lean` contains 20 interpreted controls and `Wire.lean` contains 17, exercising exact list order, counts, source binding, all Boolean values and strict JSON decoding. Repeated queries deliberately present in a request retain their original positions; a candidate cannot introduce a repetition or reorder equally true queries.

Run the separately built native entry point with:

```sh
python3 lean/testdata/general-query-batch-publication/check.py --cpu 4
```

The harness contains 53 controls, limits each process to 3 GiB, one CPU/thread and 45 seconds, and records the executable hash and full outcomes in `.work/general-query-batch-publication-native/results.json`. Timeout/resource failure is a failed test, never a false semantic result. A failed publication must produce no stdout answer.

The target is `km-owl-general-query-batch-publication`, root `KMOWLGeneralQueryBatchPublication`. Native validation is pending its separate build. See [the contract](../../../docs/GENERAL-QUERY-BATCH-PUBLICATION.md).
