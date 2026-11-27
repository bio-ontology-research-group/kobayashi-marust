# Rule query certification regressions

Run `python3 lean/testdata/rule-hint-rows/check.py PATH_TO_KM_OWL_REFERENCE`
from the repository root. The routing certification gate runs this check
against its newly built executable. The test uses fixed model hints and
requires the actual checker to accept or refuse each result.

`named.ofn` asserts `A(a)`, distinct individuals `a` and `b`, an `s` edge,
and the DL-safe rule `A(x) -> B(x)`. Therefore `B(a)` is entailed, but
`A` is not necessarily a subclass of `B`: an anonymous object may be in
`A` outside `B`. This separates original named-individual rule grounding
from the fresh witness added for a non-subsumption query.

`empty-named-domain.ofn` strengthens that regression: its rule has no
original named individuals to range over. Adding a query witness before
grounding would incorrectly make the rule apply to that witness.

The suite exercises all nine ordinary row forms, five valid uses of
`owl:Thing` and `owl:Nothing`, an additional empty-domain counterexample,
a false non-type claim, a forged model, invalid built-in-name refusal,
row-file binding and precedence, object-key-only input, data-key refusal,
edge strengthening, malformed batch rows, and mixed-batch output ordering. Scratch
batch files stay in the project-local `.work` directory or `--work-dir`.
The untrusted Python model finder can generate candidate hints from the
checker's row-specific index and clauses; acceptance by that producer is
never a test verdict.
