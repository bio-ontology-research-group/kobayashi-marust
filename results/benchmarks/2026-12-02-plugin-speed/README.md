# Protégé plugin speed, 2026-12-02 (branch goal/plugin-speed)

The changes are described in `docs/PLUGIN-SPEED.md`. Two builds of the branch
were measured: `plugin-speed` (commit c8fc2aff: one-pass serialiser, lenient
caches, indexed answers) and `plugin-speed2` (a0f11dd9: the same plus no
inconsistency-witness search before the first answer). The final branch is
`plugin-speed2`.

## Result

**ORE pool on IBEX** (1,708 inputs, one core, 240 s, 20 GiB, `cpu_intel_gold_6248`,
the competitor run's protocol and runner, `FullIriClassifier`). Correct = equal
to the reference answer of `2026-12-01-competitors` (`scripts/correct_solved_plugin.py`,
same rule as that run's `correct_solved.py`). Times over the correctly solved
inputs:

| plugin build | solved | correctly solved | wrong | median (s) | total (s) |
|---|---:|---:|---:|---:|---:|
| branch (`plugin-speed2`) | 1,686 | 1,644 | 0 | 4.28 | 15,554 |
| 1.9.0 final (`1.9.0-fix`, same engine and plugin as bd2798a2), run on the same day | 1,682 | 1,642 | 0 | 4.94 | 18,250 |
| 1.9.0 (first 1.9.0 build, run of 2026-12-02 morning, the release notes' row) | 1,683 | 1,643 | 0 | 4.04 | 16,846 |

- Same answers: on all 1,686 inputs the branch's plugin solves, its
  classification and consistency answers equal `km classify`'s (1.9.0 final).
- Against 1.9.0 final run in the same hours: on the 1,642 inputs both solve
  correctly, 15,230 s against 18,250 s (−17 %), median 4.27 s against
  4.94 s; median per-input ratio 0.86.
- Against the earlier 1.9.0 row: on the 1,643 common inputs 15,432 s against
  16,846 s (−8 %), median 4.28 s against 4.04 s. The two 1.9.0 rows (same
  plugin, nearly the same engine) differ by 0.9 s at the median and 8 % in
  total: IBEX node load moves these numbers, and the median is mostly the JVM
  and the OWL API loading the file. Compare the branch with the run of the
  same day.
- Newly solved through the plugin: ore_ont_8486 (123 s; 1.9.0 timed out in
  the first run, 165 s in the second), ore_ont_15059 and ore_ont_1559
  (160 s and 152 s; 1.9.0 final timed out on both in the same-day run).
- Inconsistent inputs (45 solved by both): 328 s against 481 s, median 4.2 s
  against 6.1 s (ore_ont_7610: 5.6 s against 25.8 s).
- Median plugin/CLI ratio per input: 37 (1.9.0 final, same day: 43).

**Phase times on the office workstation** (`phase-times.tsv`, one core per
run via `taskset`, eight runs in parallel, seconds; `scripts/runner/`):

| input | OWL API load | 1.9.0 first classification | branch | 1.9.0 second reasoner, same JVM | branch | 1.9.0 one edit | branch |
|---|---:|---:|---:|---:|---:|---:|---:|
| ore_ont_3978 | 1.6 | 1.08 | 0.49 | 0.24 | 0.15 | 0.07 | 0.07 |
| ore_ont_869 | 1.7 | 1.17 | 0.66 | 0.41 | 0.22 | 0.13 | 0.14 |
| ore_ont_8792 | 3.3 | 3.73 | 1.97 | 2.14 | 1.01 | 0.86 | 0.63 |
| ore_ont_1886 | 7.8 | 16.6 | 8.5 | 13.2 | 6.9 | 10.1 | 4.8 |
| ore_ont_1123 | 7.2 | 11.4 | 5.9 | 7.1 | 4.5 | – | – |
| ore_ont_8486 | 39 | 92.7 | 47.6 | 76.4 | 30.2 | 19.1 | 21.2 |
| ore_ont_12898 | 63 | 156.5 | 106.9 | 140.7 | 90.6 | 80.2 | 68.6 |
| ore_ont_10689 | 42 | 108.4 | 49.9 | 91.4 | 44.7 | 22.4 | 16.7 |

"First classification" is `isConsistent` + `precomputeInferences(CLASS_HIERARCHY)`
on the first reasoner of the JVM (the benchmark runner's view, after loading);
"second reasoner" is a new reasoner in the same JVM (closest to Protégé, where
the ontology is loaded and the JVM warm); "one edit" adds `SubClassOf(last,
first)` over the sorted classes, flushes and reclassifies through the session
(1123 is inconsistent: no edit). Reading the full hierarchy back the way the benchmark runner does (every pair,
sorted; `cold_read`, `warm_read`) is not in these columns. It is small except on
8486 and 10689, where it got slower: 25.3 to 33.3 s and 27.5 to 36.2 s after the
first classification (after the second: 38.2 to 33.8 s and 41.5 to 38.4 s). The
cause is not established; most of that time is the runner's own sorting of
millions of pairs and the JVM's garbage collection. The small inputs ran twice;
the repeat agrees within 20 % (`phase-times.tsv` holds the first run).

The plugin's classification snapshots of 1.9.0 and the branch are
byte-identical on all eight inputs, for the first and the second reasoner.

## Tests

- Java: 263 tests on Protégé 6 and 263 on Protégé 5 (`mvn verify` and
  `mvn -Pprotege6 verify` with the branch's `km`), 0 failures, 33 skipped in
  each (the strict-checking and checked-query native tests, which skip
  without a strict-checking `km` setup).
- Rust: `cargo test --release --no-fail-fast`: 3,952 passed, 21 failed, all
  21 in the library's Lean-checker tests (`tableau::hypertableau`,
  `tableau::tests`, `cli::cb_derivation_candidate_tests`), which stop with
  "requires the real Lean checker" or a `KM_HT_LEAN_*_CHECKER` variable that
  is not set on the workstation; every integration test passed.

## Reproduction

On IBEX, `R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201`,
with `paper/benchmark/suites/` in `$R/src/suites` and
`git archive HEAD engine protege | gzip > $R/src/km-plugin-speed2.tgz`,
`git rev-parse HEAD > $R/src/km-plugin-speed2.commit`:

```sh
S=$R/src/suites/sbatch
b=$(sbatch --parsable --job-name=bs-build-plugin-speed2 $S/build-1.9.0.sbatch plugin-speed2)
n=$(sbatch --parsable --dependency=afterok:$b --job-name=bs-cls-km-owlapi-plugin-speed2 --array=0-106%60 $S/run_bench.sbatch cls-root km-owlapi-plugin-speed2)
sbatch --dependency=afterany:$n --job-name=bs-agg-cls-plugin-speed2 $S/aggregate.sbatch classification-owlapi classification-owlapi-plugin-speed2
python3 scripts/correct_solved_plugin.py ../2026-12-01-competitors/per-input.csv per-input.tsv \
    km-owlapi-plugin-speed2 km-owlapi-1.9.0-fix km-owlapi-1.9.0
```

Jobs: build 56925087 / 56933959, plugin rows 56925088 (`plugin-speed`),
56925089 (`1.9.0-fix`), 56933960 (`plugin-speed2`), aggregation 56925090 /
56933961. Raw records stay on IBEX in `$R/cls-root/out/km-owlapi-*`;
`per-input.tsv` here holds the KM rows of the aggregation
(`summary-all-reasoners.md`: all reasoners' tables).

Workstation phase times: `scripts/runner/` (`PhaseRunner.java`, compiled with
`FullIriClassifier.java` against the Protégé 6 jar's dependencies; `batch.sh`
runs one input per core with `KM_PLUGIN_TIMING=1`; paths in the scripts are the
scratch directories of this run). Corpus: the 1,920-file ORE copy at
`/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files`.
