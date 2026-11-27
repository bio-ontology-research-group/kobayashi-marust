# General rules and object-key query controls

`Admission.lean` has 28 interpreted controls. It checks the original rule
named domain, fresh named/anonymous query individuals, all six typed query
forms, positive/negative Self and inverse roles, object keys, and explicit
data-key refusal. A helper-role capture control shows that the unreserved
encoding asserts a fresh role edge, whereas query-aware grounding reserves
that role and uses a different helper without adding query individuals to
the rule domain. These are admission/encoding checks, not model search.

`GeneralRuleQueryTests.lean` is a separate native test target. Its 14 controls
run actual decisions, including the helper-role collision and the absence
of source rule/key constraints on fresh query individuals. The naive
encoded-source query in `helper-capture-control` deliberately queries the
encoding, not the original rules source; its positive answer is the reason
the original-source path needs role reservation.

After the target is built:

```bash
python3 lean/testdata/general-rules/check.py --cpu 4
```

Each process has one CPU/thread, 3 GiB address space and 45 seconds. Refusal,
timeout, resource failure or wrong output fails the control and cannot count
as a negative logical answer. Binary-bound results are written to
`.work/general-rule-native-tests/results.json`.

The source grammar and instance cap of rule grounding, data-key refusal,
and the ranked/ordinary source/query admission restrictions remain. No new
runtime dispatcher or publication path is wired by these tests.
