# Original-source typed query publication controls

`Binding.lean` has 21 interpreted controls for supported query parsing, exact source and query text binding, accepted and rejected Boolean claims, and rule/data-key boundaries. `Wire.lean` has 12 interpreted controls for the exact candidate JSON shape, decoded duplicate keys, primitive types, and format. These use actual executable definitions without `native_decide` admissions.

The native entry point is `KMOWLGeneralQueryPublication.lean`; register it as `km-owl-general-query-publication`. Run from the repository root:

```sh
python3 lean/testdata/general-query-publication/check.py --cpu 4
```

The harness runs 59 controls, each limited to 3 GiB of address space, one CPU, one Lean thread, and 45 seconds. It records the executable SHA-256, commands, stdout, stderr, exit status and elapsed seconds in `.work/general-query-publication-native/results.json`. Timeout or resource failure is a failed control, never a semantic answer.

Controls cover all six query families in both polarities, forged answers, exact document binding (including whitespace), typed anonymous individuals, literal versus built-in class names, the original DL-safe named domain, fresh helper-role capture, object keys, unsupported queries/sources, duplicate and unknown JSON fields, malformed files, invalid UTF-8 and missing files. Publication failures must emit no stdout answer.

See [the contract](../../../docs/GENERAL-QUERY-PUBLICATION.md) for proof scope and trust boundaries. Native controls require the newly built executable; the interpreted checks do not substitute for its build.
