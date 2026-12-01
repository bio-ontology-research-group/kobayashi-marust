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
  (line 373, the data key `HasKey(:Employee () (:empId))`; corrected
  2026-12-01 evening, this line first named the object key, which km answers; input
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

## Follow-up (2026-12-01 evening): regressions bisected and fixed where allowed

Candidate after the fixes: `08cbdcbe` (engine) plus test and document commits.

### Java

The two `ReductionsTest` checks now expect the refusal (decision: declining
is correct), with a comment citing `2703625f`. With the local release build
of `08cbdcbe` (`d91230e9…`): Protégé 5 and Protégé 6 both 263 run,
0 failures, 0 errors, 35 skipped (`java/mvn-fixed-protege*.log.gz`).

### Bisect over the merges (Ibex, `regressions/`)

Eight builds (1.8.0, then after each merge: frontend-automata, el-algorithm,
cb-algorithm, cb-refine, konclude-refine, the own-HT switch-off, `f4447b97`),
the 20 flagged inputs, two repetitions on one core, gate flags
(`regressions/bisect-runs.txt`, jobs 56864811, 56864812). Finer local builds
inside frontend-automata and cb-refine pinned single commits.

| inputs | cause | status |
|---|---|---|
| 10689 11085 11739 13355 14459 15696 16008 3377 4802 6009 8486 868 9498 9674 | cb-refine `91ac2933`: `km classify` built the certified-CB publication audit's string set of every published pair on every run, checker or not | fixed in `08cbdcbe` (built only under `--cbalg-checker`); time and memory back to 1.8.0 |
| 15803 (ChEBI) | el-algorithm C6 (`docs/EL-ALGORITHM-PROOF.md`): the sparse-Horn reader declines BFO's unions next to DRON's mixed definitions, a completeness fix | not undone; answered by `certified_nominals` |
| 205, 7499 | own hypertableau switched off (wrong "consistent" answers); `certified_card_proxy_abox` answers through the Konclude port | not undone |
| 714, 7203 | frontend-automata `e28acd53` (class-hypothesis dropping keeps triggers of mixed condition, completeness); 714 also cb-refine `7fe94169` (Hyper pins every body position, completeness: `A ⊑ ⊥` was missed) | not undone |
| 13759 | none: Ibex noise in the first gate (0.03 s on every build) | - |

Local single-commit timings (one core, office workstation): 714 0.27 s before
`e28acd53`, 3.6 s after; 3.1 s before `7fe94169`, 6.4 s after. 7203 13.0 s
before `e28acd53`, 20.8 s after. `KM_PR_ORDER_TRIGGERS_ONLY=1` (the literal
order before `f09e6252`) changes neither.

Nothing proof-related runs by default otherwise: the EL frontend check, the
CB checker gate, `cbalg_source`, `record_names` and the Lean gate are behind
their flags; `KM_ELC_PAR_AUTO` is off by default on purpose (proved serial
loop).

ChEBI's edge list: with `KM_JSON_GRAPH_EDGES=1` the answer is a graph whose
transitive closure is the taxonomy; 1.8.0 published the sparse-Horn reader's
saturated graph (400,658 edges), `certified_nominals` publishes its own
(2,432,194 edges) with the same closure. The form depends on the answering
route (as it did in 1.8.0), so it need not match 1.8.0 byte for byte; it
would again only if the reader answered, which C6 forbids for this input.

Also found while reading the reader: C11 (`docs/EL-ALGORITHM-PROOF.md`), a
member of a nominal class that is not an enumerand was ignored; the reader
now declines (unit test).

### Ibex pool gate rerun (`08cbdcbe`, job 56868887)

Same recipe as above (`regressions/gate.sbatch`), 1.8.0 rebuilt as
`bin-p0-ref`. `regressions/gate-cmp2.txt`, `regressions/gate-answers.tsv`.

- Solved 1,696 by both, lost 0, gained 0; the same 23 answer differences as
  before, all explained above.
- Total time on solved inputs 2,510 s (1.8.0) against 2,663 s (+6 %, was
  +11 %); 15803, 205, 7499 and 714 add 191 s, the other 1,692 inputs
  together are 38 s faster.
- Flags: time 5 (15803, 205, 7499, 714, and 12993), memory 1 (15803), was
  15 and 14. 12993 (10.9 s -> 17.2 s, same answer) was not flagged in the
  first gate (9.6 s -> 9.7 s) and is not slower on the office workstation
  (1.8.0 10.5 s, `08cbdcbe` 10.0 s, same route); taken as Ibex noise, a
  repeat on Ibex (job 56871850, also 7203) was queued.

### Rust suite and rules gate (`08cbdcbe`, office workstation)

- Rust, CI recipe (`--lib` without the checker-bound tests, then every
  integration target but `cb_live_state`, `elc_certificate`,
  `ht_taxonomy_certificate`): 3,913 passed, 0 failed, 13 ignored (before:
  3,912; the new test is C11's).
- Rules certification gate (`lean/run-rules-certification-gate.sh`, as in
  `docs/RELEASE-MERGE-1.8.x.md`): 40 of 40 passed.
