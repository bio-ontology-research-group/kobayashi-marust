# General whole-classification publication checks

The candidate uses the existing `km-finite-cover-classification-v1` schema,
with the complete source class signature, consistency, one row per class,
and either `null` for an unsatisfiable class or its strict superclass list.
The new checker binds every result to the original typed OWL source at the
fixed OWL 2 datatype map. It also checks absent pairs. A rejected required
query propagates as refusal, including when another candidate bit is false.

`Admission.lean` contains 14 interpreted checks, including anonymous
individuals, positive/negative Self, irreflexivity, the retained simple-role
restriction, unsupported keys, literal short IRIs, and omitted signatures.
No exhaustive search runs in these admission controls.

After building the new native target, run:

```bash
python3 lean/testdata/general-publication/check.py --cpu 4
```

The 40 native cases check small actual accepted and forged classifications,
including declarations, unsatisfiability, missing/extra/duplicate names,
absent/present inclusion bits, inconsistency, built-in class binding,
ordinary `<owl:Nothing>` names, malformed input, unsupported sources and
missing files. Each process has a 3 GiB address-space limit, one CPU/thread,
and 45-second timeout. Failures/timeouts fail the test; they never stand for
negative logical answers. Binary-bound results go to project-local
`.work/general-publication-tests/results.json`.

The exact checker is a potentially expensive independent reference, not an
unrestricted SROIQ solver or a refinement proof of the Rust transition
system. The source/query role and datatype admission restrictions remain.
