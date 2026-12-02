# KM 1.9.0 rows of the 2026-12-01 suites, 2026-12-02

The three fixes of KM 1.9.0 (`docs/RELEASE-1.9.0.md`) changed the engine after the
2026-12-01 suites ran. This directory reruns the KM rows those fixes can affect, with
the 1.9.0 build, next to the earlier rows (KM head = release merge `ccb8e659`, KM 1.7.0)
and the competitors, which were not rerun.

## Result

- **Random ontologies** (480 inputs, `random/`): KM 1.9.0 gives no answer that differs
  from the majority, on the command line (479 solved) and through the plugin (478); the
  release merge had 1 (`scaled-alchi-250-1`, the fixed bug). That input is the only one
  whose answer changed. Median time the same (per-input ratio 1.01); total CLI time
  418 s against 340 s, from the largest inputs (see "Timing check").
- **Plugin on the 1,708 ORE inputs** (`classification-owlapi/`): no answer changed
  (command line: 1,695 solved, the same answers as the release merge on all 1,695;
  plugin: the same answers as the 1.9.0 command line on all 1,683 both solve). Plugin
  median 4.16 s against 4.44 s before; median plugin/CLI ratio 35x (was 38x). The
  plugin solved ore_ont_1123 (was a timeout) and timed out on ore_ont_12898 and
  ore_ont_8486 (solved before in 217 s and 171 s): 1,683 against 1,684.
- **Justifications** (406 queries, `justifications/`): no returned set strictly
  contains another and no set carries a declaration. HermiT finds 3 non-minimal sets
  (head: 7; with `--max-axioms 4096` 3 against 10), all on one query
  (`fuzz-standard-fz4-m32_246`, 002). They are not a search error: KM's classification
  misses the entailment on the smaller set, so KM keeps an axiom that is not needed. A
  new wrong answer, present in every KM release back to 1.6.5:
  `km-issues/nominal-inverse-functional-miss/` (5 axioms, `check.sh /path/to/km`). Fixed
  afterwards in 2416fcf3; the final build's rows are in `../2026-12-02-v1.9.0-fix-rerun/`.
  KM 1.9.0 answers more queries (319 against 312; 367 against 360 with
  `--max-axioms 4096`) and the median time per query halves on the command line
  (1.27 s against 2.50 s), because the search no longer deletes declarations.

| configuration | answered | timeout | refused | median (s) | correct returned | not minimal |
|---|---:|---:|---:|---:|---:|---:|
| KM 1.9.0, CLI | 319 | 10 | 77 | 1.27 | 1,018 | 3 |
| KM head, CLI | 312 | 15 | 79 | 2.50 | 965 | 7 |
| KM 1.9.0, CLI, `--max-axioms 4096` | 367 | 39 | 0 | 1.42 | 1,106 | 3 |
| KM head, CLI, `--max-axioms 4096` | 360 | 44 | 2 | 2.46 | 1,039 | 10 |
| KM 1.9.0, Protégé plugin | 291 | 11 | 104 | 3.35 | 880 | 3 |
| KM head, Protégé plugin | 285 | 15 | 106 | 3.70 | 829 | 7 |

## Timing check

The rerun rows ran at other times and on other nodes than the earlier rows. To
separate the builds from the nodes, job 56903851 ran the release merge and 1.9.0
alternately on one node, twice, on the inputs whose times moved most (one core,
300 s limit). Wall seconds, repetition 1 / repetition 2:

| input | how | release merge | 1.9.0 |
|---|---|---|---|
| scaled-shiq-25000-4 | command line | 88 / 108 | 104 / 83 |
| scaled-alchi-25000-3, -4, scaled-horn-25000-4, ore_ont_9027, ore_ont_12451 | command line | equal within 1 % | |
| ore_ont_1886 | plugin | 34.9 / 34.2 | 26.3 / 24.8 |
| ore_ont_1123 | plugin | timeout (300 s) / timeout | 62 / 62 |
| ore_ont_8480, 11085, 13229 | plugin | equal within 4 % | |
| ore_ont_8486 | plugin | 172 / 167 | 171 / 164 |
| ore_ont_12898 | plugin | 229 / 227 | 235 / 234 |

So the slower totals of the rerun arrays are node and run variation, not the
build: only scaled-shiq-25000-4 varies by 20 % between runs of the same build
(its answer comes from the Konclude port's probes after saturation; 658 more
of its 28,688 saturation seeds are copied instead of shared since fix 1). The
plugin's two new timeouts are inputs that need 164-235 s with either build
(ore_ont_12898 is about 3 % slower with 1.9.0).
The plugin gains on large-ABox inputs (ore_ont_1886 −27 %, ore_ont_1123 solved).

## Method

As in the 2026-12-01 suites (same harness, inputs, protocol: one core, 240 s, 20 GiB,
Ibex `cpu_intel_gold_6248`, `--exclude=cn603-25-l`). Builds: `km` from
`release/v1.9.0` 9f886bf8 (`git archive HEAD engine protege`), `cargo build --release
--features mimalloc`, rustc 1.95.0 on Ibex, sha256 `33f6139e…`; Protégé-6 plugin jar
from the same commit (`mvn -Pprotege6 package`), sha256 `38ac5ef1…`. Configurations
`km-1.9.0` and `km-owlapi-1.9.0` (`paper/benchmark/suites/add_release_190.py`).

Jobs: build 56899512; random 56899513 (CLI), 56899515 (plugin); ORE pool 56899514 (CLI),
56899516 (plugin); justifications 56899517; tables 56899518-56899520; paired timing
check 56903851 (`paired-timing-56903851.tsv`).

Reproduce: `bash $R/src/suites/submit.sh rerun-1.9.0` on the Ibex login node
(`R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201`, after copying
`paper/benchmark/suites/` to `$R/src/suites` and the archive to
`$R/src/km-1.9.0.tgz` with its commit in `$R/src/km-1.9.0.commit`); paired check:
`sbatch $R/src/suites/sbatch/ab-1.9.0.sbatch`.

## Files

`random/`, `classification-owlapi/`, `justifications/`: the suite tables
(`summary.md`), per-input or per-query data and disagreements, generated by the suites'
aggregation scripts with the 1.9.0 rows added (`report/<suite>-1.9.0` on Ibex). The
plugin table compares against the competitor run's records (read-only links).
