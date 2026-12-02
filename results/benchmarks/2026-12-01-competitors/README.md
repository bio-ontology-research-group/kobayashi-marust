# KM against the current OWL reasoners (2026-12-01)

KM (release-merge head `ccb8e659`, and 1.8.0 and 1.7.0 for comparison) and eleven
builds of ten other reasoners classified and checked the consistency of all 1,708 inputs of
the ORE pool corpus on Ibex, one core, 240 s and 20 GiB per run. KM solved
1,695 inputs (Konclude 1,697, HermiT 1,557, RustDL 1,537), was faster than Konclude
in total (2,611 s against 4,278 s on the 1,693 inputs both solved), and gave no
answer that another reasoner showed to be wrong: every disputed KM answer that was
checked by hand is right.

## Setup

**Inputs.** The 1,708 admitted inputs of the ORE pool corpus used by the release
pool gate (`pool.txt`, files in `/ibex/project/c2014/hohndor/km/corpus/pool_sample/files`,
sha256 checked before every run, `inputs/manifest.tsv`). The 585 held-out inputs of
the release protocol are a subset of these; their results are in
`summary-heldout-585.md` (same runs).

**Protocol** (the KM release protocol). Each run is one process on one pinned core
of an Ibex `cpu_intel_gold_6248` node (Slurm `--cpus-per-task=1`, node cn603-25-l
excluded as in earlier runs), 240 s wall-clock limit, 20 GiB limit on the peak
resident memory of the whole process tree (the scoped watchdog of the release
protocol, `scripts/protocol/tree_watchdog.py`, plus `/usr/bin/time` max RSS).
Environment as the protocol: `OMP_NUM_THREADS=RAYON_NUM_THREADS=KM_THREADS=1`,
Java `-Xms256m -Xmx16g -XX:ActiveProcessorCount=1` on the node's OpenJDK 11.0.23.
Times are end to end (start-up, parsing, reasoning, writing the answer). All
reasoners ran on the same partition on 2026-12-01 between about 17:30 and 22:30 (Ibex time); the KM
arrays started only after every competitor array had finished.

**Tasks.**
- *Classification*: consistency, unsatisfiable classes and all subsumptions between
  named classes. An answer counts as solved only if the protocol's strict adapter
  accepts it (`scripts/protocol/taxonomy.py`, `canonicalize.py`): complete output,
  every class known from the input signature, no "incomplete" or "dropped" flag.
  The answer is then reduced to the full-IRI closure fingerprint
  (`full_iri_fingerprint.py`), so two answers are equal exactly when consistency,
  unsatisfiable classes and the transitive closure of subsumptions agree.
- *Consistency*: the reasoner's consistency-only call, answer true/false. KM has no
  consistency-only command, so its consistency answer and time are those of its
  classification run.

**Reasoners** (latest releases, checked online on 2026-12-01; exact build in
`inventory.json`, with sha256 of every artifact):

| reasoner | version | how built | how run |
|---|---|---|---|
| KM | release-merge head `ccb8e659`; 1.8.0 (`18051ae1`); 1.7.0 (tag `v1.7.0`, `b576a3a8`) | Ibex, `cargo build --release --features mimalloc`, rustc 1.95.0, not PGO (1.8.0 binary is the one built by the 2026-12-01 pool gate, sha256 `ec9e4b0e…`) | `km classify <input>` with the release flags `KM_HT_DDB KM_HT_NATIVE_FULL KM_CACHE_CONFORMANCE KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE KM_FAST_IRI_GRAMMAR KM_JSON_GRAPH_EDGES` |
| Konclude | v0.7.0-1138 (latest release, 2021, commit `0002e806`); master `681d2ca1` of 2026-11-29 (unreleased, reported as `v0.7.0-1139`) | Ibex, `KoncludeWithoutRedland.pro`, Qt 5.15.5 (the release binary needs a newer glibc) | `Konclude classification -w 1 -v -i <input.owlxml> -o out`, `Konclude consistency -w 1 -i <input.owlxml>`; input is the verified OWL/XML conversion of 2026-10-04 (round-trip receipts checked again), conversion untimed |
| HermiT | 1.4.5.519 (Maven `net.sourceforge.owlapi:org.semanticweb.hermit`, newest release; master 1.4.6.552-SNAPSHOT is unreleased) | fat jar, OWL API 5.5.1 | OWL API runner (below) |
| Openllet | 2.6.5 (Maven, newest) | fat jar, OWL API 5.5.1 | OWL API runner |
| JFact | 5.0.3 (Maven, newest) | fat jar, OWL API 5.5.1 | OWL API runner |
| FaCT++ | newest source (GitHub mirror `tweag/factplusplus` of bitbucket `dtsarkov/factplusplus`, `d7f37735`, Sept 2016, after the last release 1.6.5; the library reports itself as 1.6.4) | JNI library built on Ibex (`make OS=LINUX fpp_jni`), OWL API 4 wrapper from the same tree, OWL API 4.5.29 | OWL API runner, `-Djava.library.path` |
| Sequoia | 0.6.1-alpha (`andrewdbate/Sequoia` `c5248ec7`, newest commit, 2020; no tagged release) | sbt 1.3.8 with JDK 8 on Ibex, `cli/universal:stage`; uses OWL API 4.5.0 | `sequoia -no-version-check -main com.sequoiareasoner.cli.Sequoia classify --output out <input>` / `consistency <input>` |
| OxidOWL | v2.1.2 (2026-11-30, `0a63bf3e`) | Ibex, `cargo build --release`, rustc 1.95.0 (release binary needs a newer glibc) | `oxidowl --max-memory-mb 20480 classification -i <input> -o out` and `oxidowl --max-memory-mb 20480 -k <input>` |
| RustDL | v0.4.44 (2026-11-17, latest) | release binary `rustdl-x86_64-unknown-linux-musl`, SHA256SUMS checked | `rustdl classify --json --pair-timeout-ms 0 <input>` (complete mode; the default 5 ms per pair returns answers flagged incomplete), `rustdl consistent --json <input>` |
| ELK | 0.6.0 (Maven `io.github.liveontologies:elk-owlapi`, newest) | fat jar, OWL API 5.5.1 | OWL API runner |
| Whelk | 2.0.0 (Maven `org.geneontology:whelk-owlapi_2.13`, 2026-10-24, newest) | fat jar, OWL API 5.5.1 | OWL API runner |

OWL API runner: `scripts/java/src/main/java/org/kmbenchmark/FullIriClassifier.java`
(the paper-benchmark runner: load with OWL API, `isConsistent()`, then
`precomputeInferences(CLASS_HIERARCHY)`, unsatisfiable classes and all superclasses
of every class) and `ConsistencyCheck.java` (load, `isConsistent()`). All OWL API 5
reasoners use OWL API 5.5.1 (every reasoner's own OWL API dependency excluded, so
parsing is the same for all of them); `scripts/java/<reasoner>/pom.xml`.

**OxidOWL answer.** Its `classification` output lists, per class, its superclasses,
but no consistency verdict and no unsatisfiable classes (a class that is
unsatisfiable is listed with its told superclasses only). The answer used here is
that output plus the verdict of its `-k` run; an input counts as solved only if both
runs finished, and the time reported is that of the `classification` run. The `-U`
list of unsatisfiable classes was not used: it prints abbreviated names and timed
out on most inputs on 2026-11-25.

**Left out.** MORe (no release since 2016, needs an old HermiT/ELK pairing),
RacerPro (Lisp, KRSS input, no release since 2019), Pellet (superseded by Openllet),
rekon (`colin-puleston/rekon`, no release, supports only a subset of OWL),
rdf-reasoner-konclude (Konclude compiled to WebAssembly, same engine), growl and
reasonable (OWL 2 RL rule engines, not DL or EL classifiers), Snorocket and jcel
(EL, unmaintained since 2016–2018), ACQuA/PAGOdA (query answering).

## Results

Machine: Ibex `cpu_intel_gold_6248` nodes for every number below.

### Correctly solved (the headline numbers)

Only correct answers count as solved in the release's headline numbers: an
answer counts if it equals the input's reference answer (voter majority, or a
hand check below). See [`correct-solved.md`](correct-solved.md), produced by
`scripts/correct_solved.py`. KM 1.9.0: 1,653 correctly solved, 0 wrong, 42
unconfirmed (inputs without a reference); Konclude 0.7.0: 1,650, 4 wrong;
HermiT 1,557, 0 wrong; RustDL 1,535, 1 wrong. The tables below count every
complete answer produced, right or wrong.

### Classification, all 1,708 inputs

Times and memory are over the inputs the reasoner solved. "error / rejected" includes
refusals (unsupported constructs, answers flagged incomplete); `failure-categories.tsv`
splits them.

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 1695 | 12 | 0 | 1 | 0.13 | 2,640 | 31 | 10,813 |
| KM 1.8.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,454 | 31 | 11,813 |
| KM 1.7.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,509 | 31 | 10,799 |
| Konclude 0.7.0-1138 | 1697 | 6 | 5 | 0 | 0.18 | 4,360 | 49 | 11,118 |
| Konclude master (unreleased) | 1697 | 4 | 7 | 0 | 0.18 | 4,604 | 76 | 14,812 |
| HermiT 1.4.5.519 | 1557 | 135 | 0 | 16 | 4.15 | 21,917 | 169 | 2,949 |
| Openllet 2.6.5 | 1430 | 256 | 0 | 22 | 3.81 | 18,703 | 173 | 16,026 |
| JFact 5.0.3 | 1256 | 416 | 0 | 36 | 3.66 | 18,553 | 164 | 7,325 |
| FaCT++ | 1376 | 252 | 1 | 79 | 2.13 | 14,538 | 122 | 7,227 |
| Sequoia 0.6.1-alpha | 632 | 44 | 0 | 1032 | 5.40 | 8,760 | 247 | 16,050 |
| OxidOWL 2.1.2 | 939 | 761 | 5 | 3 | 0.28 | 8,516 | 23 | 6,312 |
| RustDL 0.4.44 | 1537 | 113 | 9 | 49 | 0.24 | 7,253 | 62 | 17,740 |
| ELK 0.6.0 | 1705 | 3 | 0 | 0 | 3.65 | 15,303 | 166 | 6,889 |
| Whelk 2.0.0 | 1666 | 42 | 0 | 0 | 5.01 | 24,658 | 204 | 7,178 |

"Solved" means a complete answer was produced, not that it is right: ELK and Whelk
ignore what lies outside their EL fragment, so 257 and 246 of their answers differ
from the majority (all on inputs outside OWL 2 EL for ELK; see below). OxidOWL's 761
"timeouts" include 646 inputs where its `-k` run timed out.

Head to head (inputs both solved; full table with every pair in `summary.md`):

| reasoner | solved by both | KM head total (s) | other total (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.8.0 | 1,695 | 2,640 | 2,454 | 763 |
| KM 1.7.0 | 1,695 | 2,640 | 2,508 | 680 |
| Konclude 0.7.0-1138 | 1,693 | 2,611 | 4,278 | 1,030 |
| Konclude master | 1,692 | 2,597 | 4,326 | 1,136 |
| HermiT | 1,556 | 978 | 21,859 | 1,553 |
| Openllet | 1,428 | 536 | 18,650 | 1,427 |
| JFact | 1,255 | 318 | 18,551 | 1,254 |
| FaCT++ | 1,374 | 503 | 14,513 | 1,368 |
| Sequoia | 632 | 402 | 8,760 | 632 |
| OxidOWL | 938 | 130 | 8,516 | 727 |
| RustDL | 1,535 | 1,161 | 7,167 | 1,059 |
| ELK | 1,693 | 2,612 | 14,958 | 1,676 |
| Whelk | 1,657 | 2,254 | 24,425 | 1,651 |

The release-merge head is 8 % slower in total than 1.8.0 on the same 1,695 inputs
(2,640 s against 2,454 s) and 5 % slower than 1.7.0; its answers are identical to
both on every input all three solved. It no longer claims a complete answer on
`ore_ont_15753` (31 dropped rule clauses, known from the pool gate), hence 1,695.

Inputs KM (head) did not solve, and who did: `ore_ont_1066`, `3080` (Konclude both
versions, ELK, Whelk), `6712` (Konclude, HermiT, Openllet, FaCT++, ELK, Whelk),
`15695` (Konclude master, ELK, Whelk), `2574` (RustDL, ELK), `11196`, `11553`,
`15344`, `5548` (ELK, Whelk only), `7192`, `8475` (ELK only), `1194` (nobody),
`15753` (declined, above). On the EL-only answers no other reasoner confirms them.

### Consistency, all 1,708 inputs

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) |
|---|---:|---:|---:|---:|---:|---:|
| KM release-merge head (classification run) | 1695 | 12 | 0 | 1 | 0.13 | 2,640 |
| Konclude 0.7.0-1138 | 1703 | 2 | 3 | 0 | 0.09 | 2,146 |
| Konclude master | 1703 | 2 | 3 | 0 | 0.09 | 2,096 |
| HermiT | 1670 | 22 | 0 | 16 | 2.83 | 13,139 |
| Openllet | 1646 | 60 | 0 | 2 | 2.79 | 14,185 |
| JFact | 1514 | 159 | 0 | 35 | 3.06 | 17,886 |
| FaCT++ | 1564 | 66 | 0 | 78 | 2.07 | 12,187 |
| Sequoia | 633 | 43 | 0 | 1032 | 4.75 | 7,989 |
| OxidOWL | 1054 | 646 | 5 | 3 | 0.49 | 19,967 |
| RustDL | 1616 | 14 | 9 | 69 | 0.17 | 5,529 |
| ELK | 1707 | 1 | 0 | 0 | 2.85 | 10,041 |
| Whelk | 1677 | 31 | 0 | 0 | 4.25 | 20,750 |

### Held-out 585 inputs

Same runs restricted to the release protocol's held-out inputs (`summary-heldout-585.md`):
KM head solved 578, KM 1.8.0 and 1.7.0 579, Konclude 578 / 579 (master), HermiT 525,
RustDL 513, Openllet 491, FaCT++ 472, JFact 437, OxidOWL 330, Sequoia 138. On the 577
inputs KM head and Konclude 0.7.0-1138 both solved: 914 s against 1,197 s.

### Who is right where answers differ

For every input, each reasoner that solved it gives one answer (consistency plus
fingerprint). Voters are the independent DL reasoners: Konclude 0.7.0-1138, HermiT,
Openllet, JFact, FaCT++, Sequoia, OxidOWL, RustDL (not KM, not the EL reasoners, not
the unreleased Konclude master). An answer with at least two votes and more than any
other is the majority; each voter is judged against the others' majority.

| reasoner | solved | all solvers agree | with majority | against majority | no majority, shared with another reasoner | no majority, alone |
|---|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 1695 | 1130 | 534 | **0** | 30 | 1 |
| KM 1.8.0 | 1696 | 1131 | 534 | 0 | 30 | 1 |
| KM 1.7.0 | 1696 | 1131 | 534 | 0 | 30 | 1 |
| Konclude 0.7.0-1138 | 1697 | 1131 | 499 | 5 | 58 | 4 |
| Konclude master | 1697 | 1131 | 534 | 1 | 28 | 3 |
| HermiT | 1557 | 1059 | 476 | 0 | 22 | 0 |
| Openllet | 1430 | 964 | 445 | 10 | 11 | 0 |
| JFact | 1256 | 804 | 317 | 135 | 0 | 0 |
| FaCT++ | 1376 | 904 | 445 | 23 | 4 | 0 |
| Sequoia | 632 | 523 | 103 | 1 | 5 | 0 |
| OxidOWL | 939 | 568 | 21 | 348 | 1 | 1 |
| RustDL | 1537 | 1059 | 469 | 4 | 5 | 0 |
| ELK | 1705 | 1133 | 278 | 257 | 2 | 35 |
| Whelk | 1666 | 1108 | 276 | 246 | 5 | 31 |

(Consistency answers: KM 0 against the majority, 2 without majority; full table in
`summary.md`.) Per input and reasoner: `disagreements-classification.tsv`,
`disagreements-consistency.tsv`; how each minority answer differs from the reference
answer (missing or extra subsumptions, unsatisfiable classes, consistency):
`answer-differences.tsv`.

**Every input where KM had no majority** (31) was looked at. On 24 of them only
Konclude solved among the voters and KM's answer equals Konclude's (ELK and Whelk
differ because the inputs are outside EL). The other cases, checked by hand with a
justification from an OWL API reasoner (`analysis/`):

| input | dispute | right | evidence |
|---|---|---|---|
| `ore_ont_3545` | KM, Konclude, FaCT++, RustDL: consistent; Openllet, JFact, OxidOWL: inconsistent | KM | Openllet's minimal "inconsistent" subset is one axiom, `DataPropertyAssertion(:URL :cellule_ciliée "IMG/Organe de Corti.gif"^^xsd:anyURI)` (JFact adds the range `xsd:anyURI`). OWL 2 takes `xsd:anyURI` from XML Schema 1.1, whose lexical space admits this string, so the ontology is consistent. HermiT refuses the literal (MalformedLiteralException). |
| `ore_ont_14551`, `ore_ont_9429` (OBI) | KM, Konclude, RustDL vs FaCT++, JFact: 61 subsumptions only in KM's answer | KM | e.g. `OBI_0000023 ⊑ IAO_0000027` follows from the two told axioms `OBI_0000023 ⊑ IAO_0000100`, `IAO_0000100 ⊑ IAO_0000027` (HermiT justification); FaCT++ and JFact miss them. |
| `ore_ont_9540` | KM, HermiT, Konclude master vs Konclude 0.7.0-1138: 5 subsumptions | KM | HermiT entails `Image_with_uji_fire_extinguisher ⊑ Image_with_uji_office_door` (73-axiom justification, mostly ABox); the 2021 Konclude release misses it, its master finds it. |
| `ore_ont_3794` (GALEN) | KM, Konclude master vs Konclude 0.7.0-1138: 6 subsumptions | KM | HermiT entails `DividedRightHeartAtrium ⊑ HollowPathologicalBodyPart` (15-axiom justification). |
| `ore_ont_1123` | KM and Openllet: inconsistent (only voter); ELK, Whelk: consistent | KM | Openllet's minimal inconsistent subset (21 axioms, `analysis/1123.openllet.ofn.gz`) is inconsistent for HermiT, FaCT++ and KM too |
| `ore_ont_4669` | only KM (and EL reasoners) solved; KM has 443,530 more subsumptions | KM (checked one) | ELK's and Whelk's answers are subsets of KM's; the extra ones come from classes defined as `¬∃BFO_0000051.X`, e.g. `not_has_part/BFO_0000001 ⊑ not_has_part/BFO_0000002` follows from `BFO_0000002 ⊑ BFO_0000001` (HermiT justification, 3 axioms). |

Disputes among the other reasoners that were checked as well: `ore_ont_15682` (wine):
KM, HermiT and Openllet make `HighPriceWine`, `LowPriceWine` and `MediumPriceWine`
equivalent, Konclude (both versions) does not; right is KM, since the three price
datatypes have the same definition (`[0.0, 10000.0]` of `xsd:double`) and each class
is defined as `∃hasPrice` of its datatype. (HermiT on a locality module said "not
entailed"; the module leaves out the `DatatypeDefinition` axioms.) `ore_ont_6333`:
Konclude 0.7.0-1138 misses `Ketone ⊑ AcylCompound`, which all others including
Konclude master find.

No KM answer was found wrong, so no minimal failing test was written.

What the other differences are (`answer-differences.tsv`, reference = the majority
answer, or KM's where there is none): JFact gives 135 answers against the majority
(90 with subsumptions missing, 35 with a wrong consistency verdict, 9 with extra
subsumptions between classes the majority finds satisfiable, i.e. unsound, e.g. on the wine and
photography ontologies); FaCT++ 23 (16 say consistent where the majority says
inconsistent); Openllet 10 (9 missing subsumptions, plus `3545` above); RustDL 4
(missing subsumptions); OxidOWL 348 (254 missing subsumptions, mostly because its
classification output does not mark unsatisfiable classes, 79 inconsistent verdicts
where the majority says consistent); Konclude 0.7.0-1138 5 (missing subsumptions);
Sequoia 1. ELK has no answer against the majority on the 761 inputs in OWL 2 EL;
Whelk has 50 there (see `summary.md`).

### Where other reasoners do better or worse than KM

`subsets.md` splits the inputs by OWL 2 profile, size, and constructs used (from
`km features`: nominals, number restrictions, datatypes, inverse roles,
disjunction, role chains/transitivity, ABox size) and gives for each reasoner the
inputs solved and, on the inputs both solved, the median per-input time ratio
against KM head. In short:

- **Konclude is faster than KM** on inputs with datatypes (faster on 189 of 230,
  median ratio 0.65), number restrictions (375 of 488, 0.74), disjunction (412 of 518,
  0.73), nominals (249 of 315, 0.75), inverse roles (375 of 533, 0.77), small ABoxes
  (1–999 assertions: 340 of 482, 0.80) and small inputs (< 1,000 axioms: 339 of 578,
  0.89). **KM is faster** on inputs without these constructs, on OWL 2 EL inputs, and
  on large inputs (10,000–99,999 axioms: Konclude's median time is 2.3 times KM's).
- **RustDL is faster than KM** on small inputs (< 1,000 axioms: 402 of 544, median
  0.63), small ABoxes (261 of 435, 0.73) and inputs with datatypes (95 of 184,
  0.95); everywhere else KM is faster.
- HermiT, Openllet, JFact, FaCT++, Sequoia, ELK and Whelk are slower than KM on
  every subset (median ratio 12 to 90, much of it JVM start-up and OWL API parsing,
  which the protocol counts for everyone).

Inputs only another reasoner solved are listed above under the classification table.

### Why runs failed

`failure-categories.tsv` (counts) and `failure-per-run.tsv` (each run). Classification
runs that ended without an accepted answer, other than time and memory limits:

- refusals: Sequoia 1,028 (unsupported axioms, mostly ABox and datatypes), FaCT++ 28
  and HermiT 6 (unsupported constructs or datatypes), HermiT 7 (literals it rejects
  as malformed, e.g. `xsd:anyURI` with spaces), RustDL 48 (answer flagged incomplete;
  68 more of its consistency answers flagged incomplete), KM 1 (`ore_ont_15753`, rule
  clauses dropped);
- crashes: FaCT++ 50 segmentation faults in the JNI library and 1 internal assertion,
  Openllet 18 `ConcurrentModificationException` and 4 others, JFact 36 (exit 1 and
  internal exceptions), Sequoia 4 `NotImplementedError`, OxidOWL 3, HermiT 3, RustDL 1;
- OxidOWL 244: classification finished but its `-k` consistency run timed out.

## Files

| file | content |
|---|---|
| `summary.md`, `summary-heldout-585.md` | all tables (generated by `scripts/aggregate.py`) |
| `per-input.csv` | one row per input, reasoner and task: outcome (solved / timeout / memout / refused / error), failure detail, time, peak memory, answer fingerprint, agreement verdict, held-out flag |
| `subsets.md` | subset analysis (`scripts/subsets.py`) |
| `disagreements-*.tsv`, `answer-differences.tsv` | agreement analysis |
| `failure-categories.tsv`, `failure-per-run.tsv` | why runs failed (`scripts/categorize.py`) |
| `analysis/` | justifications and diffs of the hand-checked cases |
| `inputs/` | input manifest (name, path, sha256, OWL/XML conversion, signature), held-out list, OWL 2 profiles, `km features` per input |
| `inventory.json` | every reasoner: version, artifact path and sha256, commands |
| `records/` | the per-task run records (`out/<reasoner>/chunks/*.jsonl`, gzipped) |
| `scripts/` | harness, Slurm scripts, Java runner sources and poms, `reproduce.sh` |

Raw outputs (every reasoner's answer, stderr, normalised answers; 19 GB) stay
on Ibex scratch: `/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/out/`.

## Reproduce

`scripts/reproduce.sh` lists the steps, one command each (build, smoke test, one
Slurm array per reasoner, aggregation). Slurm jobs of this run: builds 56868756,
56869928 (OxidOWL), 56869040 (Sequoia), 56868892 (Java), 56872075 (KM head),
56883011 (KM 1.7.0); runs konclude 56869532, konclude-head 56869533, hermit
56869534, openllet 56869535, jfact 56869536, factpp 56869537, sequoia 56869538,
rustdl 56869539, elk 56869540, whelk 56869541, oxidowl 56875484, km-head 56876357,
km-1.8.0 56876358, km-1.7.0 56883619. Total Ibex use about 306 core-hours.

## Not checked

- PGO: the KM binaries here are plain release builds; the published 1.7.0 binary was
  PGO-built and is somewhat faster.
- Only the disputes involving KM and a few others were checked by hand; the other
  minority answers are judged by the majority only.
- Each run was measured once; nodes were shared with other jobs (one pinned core per
  run), so single times can vary by some percent.
- ELK, Whelk and Sequoia answers on inputs KM did not solve are not confirmed by anyone.
- KM through the OWL API (Protégé plugin) is not in these tables; the bench-suites
  work runs it with this harness in its own Ibex directory.

