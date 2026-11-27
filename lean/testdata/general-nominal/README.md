# General nominal reference admission

`Admission.lean` has 16 interpreted checks. It verifies that an ontology
rejected by the unchanged C2a route passes the new admission checks, and
covers typed anonymous query individuals, fresh classes, all six query
forms, source anonymous individuals, disjoint unions, and the explicit
Self-expression boundary. It also admits an ontology forcing a loop at a
nonnominal element, documenting why the old Self loop lemma cannot simply
be generalized.

These tests check parsing and admission without running exhaustive search.
They use `#guard`, not `native_decide`. No runtime feasibility claim follows
from admission. The proof modules establish returned-value exactness and
that admission is equivalent to the route returning an answer.

Direct interpreted check from `lean/` with the current dependencies:

```bash
lake env lean testdata/general-nominal/Admission.lean
```

Development run evidence is `.work/general-nominal-admission.log` (empty
successful output, exit 0). Parent owns exact-source full build and release
gate registration.

`SelfAdmission.lean` adds 18 interpreted parsing/admission checks for the
loop-free Self encoding, including the general nominal example above,
positive and negative Self, all six typed query forms, and the retained
simple-role restriction. These checks do not run exhaustive search.

`check.py` runs the opt-in native route after `km-owl-reference` is rebuilt:

```bash
python3 lean/testdata/general-nominal/check.py --cpu 4
```

Each native process has a 45-second timeout, a 3 GiB address-space limit,
one CPU and one Lean thread. The suite checks actual positive and negative
answers on small sources, built-in class spellings, literal short IRIs,
anonymous/named individual separation, exact query admission, explicit
refusals, a supplied Self certificate, and unchanged default dispatch.
Timeouts, resource failures and malformed output fail the suite; they are
never treated as a negative logical answer. Per-test output and the binary
hash are recorded under `.work/general-native-tests/results.json`.

The suite also checks a ranked role chain requiring more than the legacy
64 exploration rounds: the explicit general route admits consistency and
typed-query checks, while the old C2a route still refuses it. These three
additional tests check admission only; they do not claim that exhaustive
model search on this source is practical. The suite has 38 native cases.
