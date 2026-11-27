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
