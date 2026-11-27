# Five production certification gates on the earlier frozen source

All five gates pass on engine/Lean source commit `eaa414b0`: ELC 9, CB 44,
hypertableau 254, routing 333 and rules 40 successful Rust test executions.
There are 680 passing executions in total, zero failed tests, and two ignored
executions. These are executions across gates, not a count of distinct tests.
The final logs contain 2,649 distinct printed theorem audits, all using only
the three permitted foundational axioms. Native checker and source hashes
are retained in `validation.json`.

The first ELC/CB/HT attempts stopped on missing dependency hash metadata in
the read-only cache. Rebuilding that metadata changed no dependency source;
all three retries then passed. Original failed logs, successful retry logs,
both runner status files and repair logs are retained. This is an incremental
build from pinned cached dependencies, not a clean bootstrap.

The frozen worktree's later head differed only outside its engine and Lean
trees; both trees were checked identical to the recorded source before this
receipt was created. Later development commits are **not** covered by this
gate run. Passing these tests does not discharge full advertised-source
completeness, prove arbitrary Rust refinement, or publish a release.

Verify retained evidence and the archived Git source:

```sh
python3 results/goal-audit/full-gates-eaa414b0/verify.py
```

The logs are gzip-compressed text. The run used one CPU, one Rust test worker,
one Cargo job and one Lean worker; checker stacks were 64 MiB. Heavy build and
test outputs lived on the separate data volume. No running job was restarted
because a polling call yielded.
