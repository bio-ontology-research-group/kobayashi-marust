# KM v1.9.2 benchmark records (3 December 2026)

Runs of the KM v1.9.2 command line and Protégé plugin on Ibex under the protocol of
`results/benchmarks/2026-12-01-competitors` in the KM repository (one core, 240 s, 20 GiB),
aggregated together with the records of the other reasoners from 1 December 2026.

- `ore-pool-summary.md`, `generated-summary.md`: solved counts, times and memory per reasoner.
- `ore-pool-per-input.tsv.gz`, `generated-per-input.tsv.gz`: one row per input and reasoner.
- `correct_solved.py`: reference answer by plurality of the eight voting reasoners (six
  hand-checked pool inputs take KM's answer) and the correct / wrong / unconfirmed counts;
  `python3 correct_solved.py <per-input.tsv> ore|random` writes `ore-pool-correct.txt` and
  `generated-correct.txt`, which also hold the totals on common sets.
- `justifications-summary.md`: the explanation suite (406 queries).
- `updates-summary.md`: the incremental-classification suite (80 sources).

The rows `km-1.9.0-fix` and `km-owlapi-1.9.0-fix` are builds of commit bae9b8e7, whose `engine/` and `protege/` trees equal those of the tag v1.9.0; the paper labels them KM v1.9.0. The rows `km-1.9.0` (commit 9f886bf8) and `km-head` are earlier candidates.
