# Shared data procedure evidence

Run `python3 verify.py --current` to check the source dependency closure, eleven
standard-axiom audits, four successful native wrapper runs and retained failed
legacy probe. The source commit is unset until the parent commits this snapshot.

`replay.py` compiles only the two new proof/runtime modules and the included
`SharedLengthRuntime.lean` against existing matching production dependency
artifacts, creates an isolated cache and native executable under the project's
`.work/shared-data-replay`, and links the existing reference-checker dependencies.
It uses one CPU (3) and does not invoke Lake. Run the executable on the recorded
fixtures, adding `tbox` only for the legacy TBox fixture. Bound runs to 30 seconds
and 6 GiB with `LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536 MALLOC_ARENA_MAX=2`.
The full dependency build and its object response file must already exist.

`SharedLengthRuntime.lean` checks definitionally that the native wrapper
expressions equal the original frontend functions. Kernel-checked compiler
replacements then implement those expressions using shared exact tables.
The source is diagnostic, not a new publication endpoint. No binary is stored.

The separate production array repair already passed all 28 length controls and
15 refined-string controls. This new receipt additionally fixes the remaining
legacy probe in isolated native wrappers. Final full production rebuild/tests
for these two imports remain pending. See `docs/SHARED-DATA-RUNTIME.md`.
