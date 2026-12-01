# Release checks of `goal/release-merge` against KM 1.8.0 (2026-12-01)

Candidate: `goal/release-merge` at `9aba0eb5` (engine sources identical to
`dab62ace`). Reference: the 1.8.0 release commit `18051ae1`.

## Java / Protégé plugin suite

Command, as in `protege/README.md` and the release workflow
(`.github/workflows/protege-plugin.yml`), from a `git archive` of `protege/`
at `9aba0eb5` (identical to `18051ae1`), Maven 3.9.9 offline, OpenJDK 21,
lc office workstation:

    mvn -o -B verify -Dkm.bin=<km>            # Protégé 5 jar
    mvn -o -B -Pprotege6 verify -Dkm.bin=<km> # Protégé 6 jar

| km binary | Protégé 5 | Protégé 6 |
|---|---|---|
| 1.8.0 (`ec9e4b0e…`, built on Ibex from `18051ae1`) | 263 run, 0 failures, 0 errors, 35 skipped | not run |
| candidate (`5a60c367…`, local release build of `9aba0eb5`) | 263 run, 0 failures, **2 errors**, 35 skipped | same 2 errors |

Per-class counts: `java/per-class-*.txt`; only `ReductionsTest` differs.
Both errors are refusals, not wrong answers. The plugin asks km for a
reduction under `--unknown-datatypes=free`, and the candidate now reports
`DROPPED 1` with the same rows as 1.8.0, so the plugin refuses:

- `ReductionsTest.keysRulesAndDatatypeDefinitionsAreCheckedByRefutation`
  (line 373, `HasKey(:Person (:hasChild))`, input
  `java/declined-inputs/has-key-check.ofn`)
- `ReductionsTest.refusedRunsAreRememberedUntilFlush` (line 504,
  `∃age.Custom` with a free custom datatype, input
  `java/declined-inputs/class-expression-query.ofn`)

`km classify --lines --lenient --unknown-datatypes=free <input>`: 1.8.0
`CONSISTENT 1 / DROPPED 0`, candidate `CONSISTENT 1 / DROPPED 1`, identical
`SUB`/`UNSAT` rows. Cause: `2703625f` (from `goal/cb-algorithm`) makes the CB
clause reader drop unguarded clauses such as the kept value singleton, the
soundness fix for probe `s29_probes/v2`; the Rust test in `incr_session.rs`
was updated to expect `dropped = 1`, the Java tests were not.

Unsatisfiable classes: the plugin builds its hierarchy from the `UNSAT`
rows (unsatisfiable classes go to the bottom node, `KMReasoner`), not from
`SUB` rows of unsatisfiable subjects, so the dropped rows do not change what
it shows; the hierarchy tests (`ReasonerTest`, `HermitDifferentialTest`,
`RandomDifferentialTest`, `PluginBehaviourTest`) all pass.

## Ibex paired pool gate

The gate of the 1.7.0 merges (`/ibex/scratch/projects/c2014/hohndor/km/v170-final-20261127`),
unchanged: 1,708 admitted pool inputs, both binaries built on Ibex
(`build.sbatch`, rustc 1.95.0, `--features mimalloc`), one core per input
(`taskset`), 240 s, release flags `KM_HT_DDB KM_HT_NATIVE_FULL
KM_CACHE_CONFORMANCE KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE KM_FAST_IRI_GRAMMAR
KM_JSON_GRAPH_EDGES`, `cpu_intel_gold_6248` nodes, 16-task array; answer =
hash of the canonical JSON (`canon.py`), compared by `cmp2.py`. Run root
`/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201`, jobs 56858584
(build), 56858585 (gate), 56863540 and 56864279 (diagnosis).

Result (`pool-gate/cmp2.txt`, per input `pool-gate/answers.tsv`):

- Solved: 1,696 by both (1.7.0 gate: 1,696). Lost 0, gained 0.
- Total time on solved inputs: 2,390 s (1.8.0) against 2,642 s (+11 %).
- 23 inputs with a different answer hash, all explained
  (`pool-gate/diag-report.txt`, `pool-gate/diag2-report.txt`); none is a
  wrong answer (consistency and unsatisfiable classes identical on all 23,
  subsumption closure identical apart from rows of unsatisfiable subjects):
  - 21 inputs: only `SUB` rows whose subject is an unsatisfiable class are
    gone (the change already seen on the 592 ORE inputs): 11110, 11315,
    11899, 12351, 12414, 12567, 12992, 1325, 13483, 14861, 16235, 191, 2497,
    3737, 4074, 4755, 4938, 6120, 7203, 7868, 8068. On 7203 1.8.0 itself
    gives both forms: with one core it keeps the 12 rows, with four cores it
    drops them (`diag-report.txt` shows no difference there).
  - `ore_ont_15753` (95 DL-safe rules with built-ins): same rows, but
    `dropped` 0 → 31, so the answer is no longer claimed complete.
    `--route ht_rules` drops 222 clauses with 1.8.0 and 253 with the
    candidate: the 31 are the unguarded rule clauses that `2703625f` now
    drops.
  - `ore_ont_15803` (ChEBI): the published edge list grows from 400,658 to
    2,432,194 edges (`KM_JSON_GRAPH_EDGES=1`), with identical transitive
    closure in both directions; time 3.0 s → 107.4 s, peak memory 0.36 →
    4.9 GB. The route that now answers was not identified.
- Time flags (cand > 1.5 × ref and +2 s): 15 inputs; memory flags (> 1.5 ×
  and +200 MB): 14 inputs (`cmp2.txt`). The 1.7.0 merges required none.
  Largest: 15803 (above), 205 13.3 → 38.8 s, 7499 11.1 → 36.3 s (now the
  Konclude port), 10689/868/9674 about 7 s → 15 s and 0.65 → 3.2 GB.
