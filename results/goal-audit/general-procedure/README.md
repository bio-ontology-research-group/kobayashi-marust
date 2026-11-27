# General nominal proof and procedure receipt

This receipt binds the completed model-guided nominal construction,
normalized general and loop-free solvers, and frozen OWL/Self transport
modules to exact source bytes and successful validation evidence. The
normalized solver requires ALCHOIQ shape; the OWL routes retain their
explicit role-language, simplicity, loop-role, and datatype admission
conditions. It is not an unrestricted SROIQ or default production-routing
certification claim.

The native checks passed under a 3 GiB address-space limit, one CPU, one
Lean worker, a 64 MiB stack, and a 60-second timeout: eight ordinary checks
and six loop-free checks, each executable completing in 0.07 seconds.
The ordinary checks include actual acceptance of an ontology formally
proved to have an infinite model and no finite model. Loop-free checks
include a valid ordinary hint whose forbidden diagonal must be rejected.
Thirty-four additional source admission checks (16 ordinary and 18 Self)
are archived separately; admission does not run the full solver.
The whole-project audit checked 69,043 declarations at the same committed
root and found only `propext`, `Quot.sound`, and `Classical.choice`.

Run from this checkout:

```sh
python3 results/goal-audit/general-procedure/verify.py
```

The verifier reads the committed snapshot recorded in `source_commit`,
or a supplied `--commit` override, using `git show`. During integration,
before that field is bound to the source commit, use `--current` to check
the live worktree and both binaries strictly. Later datatype/API changes
do not invalidate the earlier committed snapshot.

For retained binaries, supply `--ordinary-binary` and `--loop-free-binary`
to check their hashes; `--current` also checks the default binary paths.
Historical mode retains the recorded binary hashes without assuming those
build paths still contain the old artifacts. The verifier hashes the
complete source-import closure and archived evidence; checks standard
axiom audits and required capstones; checks native results and build
completion. It performs no build or search itself.

The root import and routing gate are archived as historical registration
snapshots. Their evolving live files are deliberately not required to
match, since later integration can add independent proof targets. New
optional CLI dispatch and hint shortcuts under active development are
excluded until they receive their own frozen receipt.

The interpreter's earlier failure to load compiler artifacts inside the
same address-space limit is retained as a diagnostic, not a semantic
result. Native runs passed without relaxing the limit.

Detailed proof scope is in `docs/MODEL-GUIDED-FOREST-PROOF.md` and
`docs/GENERAL-NOMINAL-PROCEDURE-PROOF.md`; source transport scope is in
`docs/GENERAL-NOMINAL-OWL-REFERENCE.md` and
`docs/GENERAL-NOMINAL-SELF-REFERENCE.md`.
