# KM 1.9.0: benchmarks against the other OWL reasoners, and four fixes

KM 1.9.0 is a benchmark release. We measured KM, on its command line and
through its Protégé plugin, against eleven builds of ten other OWL reasoners
on 1,708 real ontologies, 480 generated ones, incremental edits and
explanation queries. KM solves almost every input and is the fastest
complete reasoner in total time. The benchmarks found two wrong KM answers,
both small missed subsumptions, and this release fixes both. Two more
problems found on the way are fixed: explanations that were not minimal, and
a slow path in the Protégé plugin on ontologies with large ABoxes.

If you use KM 1.8.0 or 1.7.0, update: both have the two missed-subsumption
bugs described below.

## What changes for users

- **Two wrong answers fixed** (classification). On some ontologies whose
  classes are defined through a transitive property, KM could miss an
  entailed subclass relation, depending on the order of the axioms. On
  ontologies where a named individual's own property assertions meet an
  at-most restriction (for example a functional and inverse-functional
  property), KM could miss subclass relations that follow from that
  individual; every release since 1.6.5 had this bug.
- **Explanations are minimal again.** `km explain` and the plugin's
  explanation panel could list a justification that contains another listed
  justification. Justifications now consist of logical axioms only
  (declarations and annotations are kept in the background), and a set that
  strictly contains another is never returned.
- **The Protégé plugin is faster on large ABoxes.** The plugin's input to
  `km` carries the comments the OWL API writes; KM's ABox shortcut now reads
  them. `KM_PLUGIN_TIMING=1` prints where the plugin spends its time.

Engine changes are limited to these four fixes; everything else in the
engine is the release merge of the proof branches made after 1.8.0
(`RELEASE-MERGE-1.8.x.md`, `CHANGELOG.md`).

## Benchmark results

All runs on Ibex `cpu_intel_gold_6248` nodes, one core, 240 s and 20 GiB per
run (the KM release protocol), 2026-12-01. "KM head" is the release merge
`ccb8e659` before the fixes; the KM 1.9.0 rows (sections "Rerun with
1.9.0" and "Second rerun, with the fourth fix") are the fixed builds. Each suite has its own directory under
`results/benchmarks/` with method, tables and per-input data.

### Competitors on the 1,708 ORE pool inputs (`2026-12-01-competitors/`)

Classification, inputs **correctly** solved. An answer counts only if it
equals the reference answer of its input: the majority answer of eight
independent DL reasoners (Konclude 0.7.0, HermiT, Openllet, JFact, FaCT++,
Sequoia, OxidOWL, RustDL), or, where they have no majority, the answer a hand
check with an OWL API justification showed right. 1,655 of the 1,708 inputs
have such a reference. "Unconfirmed" answers are on inputs without one (mostly
inputs only Konclude solved among the voters); they are not counted as
correct. Times are over the correctly solved inputs
(`correct-solved.md`, `scripts/correct_solved.py`):

| reasoner | correctly solved | wrong | unconfirmed | total time (s) |
|---|---:|---:|---:|---:|
| KM 1.9.0, command line | 1,653 | 0 | 42 | 1,598 |
| Konclude 0.7.0 | 1,650 | 4 | 43 | 3,166 |
| KM 1.9.0, Protégé plugin | 1,643 | 0 | 41 | 17,353 |
| HermiT 1.4.5 | 1,557 | 0 | 0 | 21,917 |
| RustDL 0.4.44 | 1,535 | 1 | 1 | 7,167 |
| Openllet 2.6.5 | 1,420 | 10 | 0 | 18,602 |
| ELK 0.6.0 | 1,392 | 261 | 52 | 12,213 |
| Whelk 2.0.0 | 1,370 | 250 | 46 | 17,278 |
| FaCT++ | 1,354 | 22 | 0 | 14,420 |
| JFact 5.0.3 | 1,121 | 135 | 0 | 16,083 |
| Sequoia 0.6.1-alpha | 631 | 1 | 0 | 8,756 |
| OxidOWL 2.1.2 | 590 | 349 | 0 | 3,353 |

On the 1,648 inputs both KM and Konclude 0.7.0 solve correctly, KM needs
1,574 s against Konclude's 3,161 s; against HermiT (1,556 inputs) 978 s
against 21,859 s; against RustDL (1,534) 1,161 s against 7,167 s. The KM rows
were measured with the release-merge build `ccb8e659`; the 1.9.0 fixes change
no answer on these inputs (rerun below). ELK and Whelk are OWL 2 EL
reasoners: their wrong answers are on inputs outside EL.
No KM answer was shown wrong by another reasoner; every disputed KM answer
checked by hand is right. Through the OWL API, the plugin solves more inputs
than any other OWL API reasoner and gives the same answers as the command
line on all 1,684 inputs both solve (`2026-12-01-classification-owlapi/`).

### Random ontologies of growing size and expressivity (`2026-12-01-random/`)

480 generated ontologies (EL up to SROIQ, 25 to 25,000 classes, and the 1.7.0
fuzz cases); 473 have a majority reference answer, and only answers equal
to it count as correctly solved (`correct-solved.md`). KM 1.9.0 correctly
solves 472 on its command line (median 0.07 s) and 472 through the plugin
(median 2.73 s), with no wrong answer; HermiT 469 (0 wrong), Konclude 0.7.0
454 (11 wrong), FaCT++ 459 (2 wrong), RustDL 428 (32 wrong). The release
merge before the fixes had one wrong answer (2 missed subsumptions on
`scaled-alchi-250-1`), the bug fixed in this release. Answers on the 7
inputs without a majority are not counted. Konclude is 1.5-3x
faster on the largest Horn, ALCHI and SHIQ inputs; KM is faster on EL and
SROIQ.

### Incremental reasoning (`2026-12-01-incremental/`)

79 real ontologies, each edited four times (delete one axiom, restore it,
delete a batch, restore it), three repetitions. No wrong KM answer. A KM
command-line session answers an edit in 0.05-0.10 s (median), against 0.12 s
for a fresh `km classify`, 0.7-0.9 s for ELK's incremental mode and 1.4-2.0 s
for HermiT. Through the plugin an edit costs 0.6-1.2 s, mostly the OWL API
side, about as much as ELK.

### Justifications (`2026-12-01-justifications/`)

406 explanation queries, up to 10 justifications each, every returned set
checked by HermiT. KM head answered 312 by default (79 refusals: modules over
the default `--max-axioms 256`) and 360 with `--max-axioms 4096`; median time
2.5 s per query on the command line and 3.7 s through the plugin, against
1.9-3.7 s for the OWL Explanation API over HermiT, FaCT++, Openllet and JFact.
Every KM justification was entailed and taken from the input; 7 (10 with
`--max-axioms 4096`) on 3 queries were not minimal, the bug fixed here.

### Rerun with 1.9.0

The KM rows the first three fixes can affect were run again with a 1.9.0
build that had them (`9f886bf8`) on 2026-12-02, same protocol
(`results/benchmarks/2026-12-02-v1.9.0-rerun/`):

| suite | KM release merge (before) | KM 1.9.0 |
|---|---|---|
| random, command line: solved, answers that differ from the majority | 479, 1 | 479, 0 |
| random, plugin: solved, differ from majority | 478, 1 | 478, 0 |
| ORE pool, command line: solved, answers changed | 1,695 | 1,695, none changed |
| ORE pool, plugin: solved, median time, median plugin/CLI ratio | 1,684, 4.44 s, 38x | 1,683, 4.16 s, 35x |
| justifications, command line: answered, median time, non-minimal sets | 312, 2.50 s, 7 | 319, 1.27 s, 3 |
| justifications, `--max-axioms 4096` | 360, 2.46 s, 10 | 367, 1.42 s, 3 |
| justifications, plugin | 285, 3.70 s, 7 | 291, 3.35 s, 3 |

Through the plugin, ore_ont_1123 is now solved and ore_ont_12898 and
ore_ont_8486 time out (solved before in 217 s and 171 s). No returned
justification strictly contains another or carries a declaration. The 3
remaining non-minimal sets are all on one query and come from a different,
older bug, fixed afterwards (bug 4 below).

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

### Second rerun, with the fourth fix

After bug 4 below was fixed, the KM rows were run again with the final
engine (`results/benchmarks/2026-12-02-v1.9.0-fix-rerun/`, same protocol;
the justification suite was not rerun):

| suite | earlier KM | KM 1.9.0 final |
|---|---|---|
| random, command line: solved, differ from majority, total time | first 1.9.0 build: 479, 0, 418 s | 479, 0, 381 s |
| random, plugin: solved, differ from majority, time on common inputs | first 1.9.0 build: 478, 0, 2,038 s | 479, 0, 2,100 s (+3 %) |
| ORE pool, command line: solved, answers changed, total time | release merge: 1,695, 2,640 s | 1,695, none changed, 2,542 s |
| incremental, CLI session: updates' total time, differ from majority | release merge: 214.6 s, 0 | 212.7 s, 0 |
| incremental, plugin | release merge: 1,904 s, 0 | 1,716 s, 0 |
| incremental, fresh `km classify` | release merge: 387 s, 0 | 348 s, 0 |

No KM answer changed, except on scaled-alchi-250-1 (bug 1). On 8 ORE inputs
the benchmark harness sampled 20-70 % more peak memory than for the first
1.9.0 build; run alternately on one node, both builds use the same memory
(within 5 %) and time (within 1 %) on them, so this is measurement variation.

To look for related bugs, 6,003 generated ontologies near the shape of bug 4
(functional and inverse-functional properties, individuals in class
definitions, property assertions on individuals, inverse properties) were
checked against HermiT. No classification answer differed. 14 inputs differ
in their individuals' types, all HermiT errors (HermiT's own consistency test
confirms KM's answer; KM 1.7.0 and 1.8.0 give the same answers); 78 inputs
got no HermiT answer and are unchecked.

## Bugs found and fixed

1. **Missed subsumption (random suite).** Test:
   `engine/tests/fixtures/el_transitive_range_miss.ofn` (13 axioms). KM 1.7.0,
   1.8.0 and the release merge missed `C20 ⊑ C137` and `C133 ⊑ C137` on every
   run of that file. Cause: the Konclude port's saturation pre-pass let C20
   share its superclass C1's node although C20 is a trigger of
   `C20 ⊓ X → C137`; `X` arrived at the shared node over the transitive
   property and never met C20. Konclude keeps such classes on their own node;
   the port now does too (`engine/src/konclude_ht/bridge.rs`). The Lean proof
   of the Konclude port does not model this node sharing; the case lies in an
   open refinement obligation, recorded in `KONCLUDE-HT-ALGORITHM-PROOF.md`,
   sections 5 and 7.
2. **Non-minimal justifications (justification suite).** Test:
   `engine/tests/fixtures/explain_nonminimal_declaration.ofn`. The deletion
   search removed declarations, and KM's input check rejects a file that
   declares some entities but not all it uses, so the search kept a
   declaration and returned a superset of another justification.
   Declarations and annotation axioms are no longer deleted
   (`engine/src/orchestrate/explain.rs`); on the test the search also needs
   21 classifications instead of 72.
3. **Slow plugin on large ABoxes (plugin profile).** On `ore_ont_1886`, KM's
   native session took 18.2 s through the plugin against 2.0 s for
   `km classify` on the original file, because KM's ABox quotient declined
   the OWL API's `#` banner comments (`engine/src/orchestrate/abox_quotient.rs`).

4. **Missed subsumption with an individual's own property assertions
   (justification-suite rerun).** Test:
   `engine/tests/fixtures/nominal_inverse_functional_self_loop_miss.ofn`
   (5 axioms: `r` functional and inverse functional, `A ⊑ ∃r.{a}`,
   `C ⊑ ∃r⁻.A ⊓ ∃r⁻.D`, `r(a, a)`; HermiT and Konclude master find
   `C ⊑ A` and `C ⊑ D`). Every KM release back to 1.6.5 missed both. Cause:
   the Konclude port tests each class from a copy of the consistency model in
   which `a`'s assertion `r(a, a)` is kept in a cache, not in the model. KM
   rechecks whether the cached assertions are needed when the individual
   gets new labels or is merged, but not when the individual itself creates
   new links. Here `a` gets a new r⁻-link, and the at-most restriction
   `≤1 r⁻` at `a` saw only that link, so the two r-predecessors were never
   merged. New links now trigger the recheck too
   (`engine/src/konclude_ht/completion/u36.rs`). The Lean proof of the
   Konclude port has `a`'s assertions in its graph and does not model the
   cache; the case lies in an open refinement obligation, recorded in
   `KONCLUDE-HT-ALGORITHM-PROOF.md`, sections 5 and 7.

Regression tests: `engine/tests/benchmark_suite_regressions.rs` and unit
tests next to each fix.

### Where the plugin's time goes

Measured with `KM_PLUGIN_TIMING=1` and a phase-timing runner (the same
OWL API calls as the benchmark runner) on five ORE inputs, on the lc office
workstation while other builds ran, so the times are comparable within a row,
not with Ibex. Seconds:

| input | JVM + OWL API load | plugin writes the text for km | km (native session) | hierarchy built and read back | `km classify` on the file |
|---|---:|---:|---:|---:|---:|
| ore_ont_3978 | 0.9 | 0.1 | 0.2 | 0.0 | 0.04 |
| ore_ont_869 | 0.9 | 0.3 | 0.3 | 0.1 | 0.05 |
| ore_ont_8792 | 1.7 | 0.9 | 1.1 | 0.2 | 0.43 |
| ore_ont_1886, before the fix | 3.9 | 3.5 | 18.2 | 0.6 | 1.9 |
| ore_ont_1886, 1.9.0 | 3.9 | 3.9 | 9.3 | 0.6 | 2.1 |
| ore_ont_10689, 1.9.0 | 29.7 | 28.3 | 63.3 | 15.3 | 67 (Ibex: 5.7) |

- On small and medium inputs (the median ORE input is small) the plugin's
  extra cost is the JVM and the OWL API (about 1 s here, 3.7 s on Ibex,
  where ELK through the same runner has a median of 3.7 s), plus writing the
  ontology out as text, which takes about as long as km itself.
- Fixed: the ABox quotient (see bug 3).
- Not fixed, reported: (a) the plugin always runs km in `--lenient` mode,
  which on ore_ont_1886 costs 3.2 s of the 9.3 s (`km classify` on the
  plugin's text: 3.6 s strict, 6.8 s lenient); (b) the incremental session
  that the plugin keeps open for later edits costs about 2 s more than a
  one-shot `km classify` on that input; (c) on the largest inputs the
  plugin's own serialisation through the OWL API renderer is as slow as the
  OWL API loading the file (28 s on ore_ont_10689), and building the Java
  hierarchy and reading 16.8 million pairs back takes 15 s. (a) and (b) need
  a decision on the plugin's defaults; (c) needs a streaming writer.

## How to rerun each suite

Every suite runs on Ibex through Slurm, one command per step from the login
node. For the four new suites, with
`R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201` and
`paper/benchmark/suites/` copied to `$R/src/suites`:

| suite | command |
|---|---|
| competitors (ORE pool, every reasoner) | `bash results/benchmarks/2026-12-01-competitors/scripts/reproduce.sh run <reasoner>` (steps `stage`, `build`, `inventory`, `run`, `aggregate`; `reproduce.sh` lists them) |
| Protégé plugin on the ORE pool | `bash $R/src/suites/submit.sh classification-owlapi` |
| random ontologies | `bash $R/src/suites/submit.sh random` |
| incremental | `bash $R/src/suites/submit.sh updates` |
| justifications | `bash $R/src/suites/submit.sh justifications` |
| tables of a suite | `bash $R/src/suites/submit.sh agg <suite>` |
| KM 1.9.0 rows of the random, plugin and justification suites, with tables | `bash $R/src/suites/submit.sh rerun-1.9.0` (needs `$R/src/km-1.9.0.tgz`, a `git archive HEAD engine protege`, and `km-1.9.0.commit`) |
| final 1.9.0 rows (random, ORE pool command line, incremental), with tables | `bash $R/src/suites/submit.sh rerun-1.9.0-fix` (needs `$R/src/km-1.9.0-fix.tgz` and `km-1.9.0-fix.commit`) |

The one-time preparation steps (`build`, `prep`, `inventory`) are listed at
the top of `submit.sh` and in each suite's README.

## Release checks

On `2416fcf3` (the engine and plugin sources of this release, with all four
fixes; later commits change only benchmark scripts, documents and results),
lc office workstation, 2026-12-02:

| check | result | first 1.9.0 build (`9f886bf8`, three fixes) |
|---|---|---|
| Lean rules certification gate (`lean/run-rules-certification-gate.sh`) | 40 of 40 pass | 40 of 40 |
| Rust tests, CI recipe (library without the 22 checker-bound tests, every integration target but three) | 3,920 passed, 0 failed, 13 ignored (one new test) | 3,919 passed, 13 ignored |
| Java plugin tests (`mvn verify`, Protégé 5 and 6) | 263 run, 0 failures, 0 errors, 35 skipped, on both | the same |
| Lean HT certification gate (covers the Konclude port that fixes 1 and 4 change) | 254 of 254 pass | 254 of 254 |

The cb, elc and routing gates were not rerun: the fixes do not touch the CB
engine, the EL worker or the routing tables.

## Not checked

- The competitor run's tables keep the release merge's KM rows; the final
  1.9.0 command line was rerun on the same 1,708 inputs (no answer changed),
  its plugin only on the random and incremental suites. The justification
  suite was not rerun with the fourth fix.
- The 78 generated inputs of the related-bug search on which HermiT gave no
  answer.
- The plugin profile was measured on five inputs on a shared workstation,
  not on Ibex.
- Whether other optimisations of the Konclude port's saturation (beyond the
  node reference mode) match Konclude: refinement obligation 5 of
  `KONCLUDE-HT-ALGORITHM-PROOF.md` remains unproved.
- Protégé's own GUI; the benchmarks call the plugin's reasoner factory
  directly.
