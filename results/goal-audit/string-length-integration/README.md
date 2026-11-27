# Production string-length integration evidence

`source-manifest.json` binds the exact local Lean import closure, changed frontend
optimization source, and native fixtures/harness. Until `source_commit` is filled
after the source commit, verification uses the current working source. Once
bound to a commit, normal verification uses archived source and `--current`
additionally checks the working files.

Run `python3 verify.py --current`. Add `--require-after` to require the completed
candidate native run. The baseline binary SHA-256 and all actual outputs are in
`native-before.jsonl`; candidate output will be `native-after.jsonl` after the
parent rebuild. This receipt does not mistake parser rejection or startup failure
for a consistency result.

The logs record eight production capstone axiom audits, the expanded Oracle
capstones, the existing and new oracle regression modules, and the changed fast
frontend correctness lemmas. They contain only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. `--compile` replays the changed source chain
with one thread and existing matching dependency caches into a private output
directory. Full project and native rebuilds are coordinated separately.

The counter foundations have a separate historical receipt in
`../string-length-counters/`, bound to `e5fa5ba1`. Production facet support is the
new work represented here. The scope and remaining limits are documented in
`docs/STRING-LENGTH-FACETS.md`.
