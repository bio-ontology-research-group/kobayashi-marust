# Building an OWL 2 DL reasoner with coding agents

Manuscript for arXiv by Robert Hoehndorf. Part I describes how KM was built with coding agents;
Part II describes the reasoner as of release v1.9.2 and evaluates it. It replaces the earlier
v1.7.0 system description that was kept in this folder (see the git history).

- `main.tex`, `sections/*.tex`, `references.bib`: the manuscript. Build with `make`.
- `main.pdf`: the built manuscript.
- `generated/v1.9.2-benchmarks/`: records of the v1.9.2 measurements reported in the
  evaluation (summaries, per-input tables, the aggregation script and its output).
- `benchmark/`, `impact/`, `IMPACT-USE-CASE-*`, and the other files in `generated/`: benchmark
  suites and records used by earlier manuscripts and by the release measurements.

The working copy of the manuscript is an Overleaf project; this folder is a copy of it.
