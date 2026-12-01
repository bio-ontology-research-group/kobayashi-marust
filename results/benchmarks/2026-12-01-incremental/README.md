# Incremental reasoning: additions and deletions, 2026-12-01

KM (head ccb8e659 and 1.7.0) keeping an ontology open and receiving changes, through its command
line session and through its Protégé plugin (OWL API `flush()`), against the reasoners that offer
incremental or retained reasoning through the OWL API (ELK's incremental mode, Openllet's
module-based incremental classifier, and HermiT, Openllet, JFact, FaCT++, Whelk re-classifying a
retained ontology after `flush()`), and against fresh runs per revision (KM `km classify`,
Konclude, which has no OWL API interface).

## Result

- **No wrong KM answer**: 0 of KM's answered revisions differ from the majority, in all four KM
  variants (session and plugin, head and 1.7.0) and in the fresh runs. ELK (180), Whelk (141),
  JFact (102), Openllet incremental (18), Openllet and FaCT++ (15 each) differ on some revisions:
  ELK and Whelk are incomplete outside OWL 2 EL; the others were judged by majority only.
- **Fast updates**: median time per update in a KM CLI session is 0.05-0.10 s (delete one axiom
  0.065 s, add it back 0.054 s, delete a batch 0.095 s, add it back 0.054 s), against 0.12-0.14 s
  for a fresh `km classify` of the revision (median ratio 1.3x), 0.2 s for a fresh Konclude run
  (2.5x), 0.7-0.9 s for ELK's incremental mode (11x) and 1.4-2.0 s for HermiT re-classifying
  (24x). On the 312 updates both answered, KM's session needs 215 s in total against 387 s fresh;
  on the common updates with ELK, 157 s against 1,761 s.
- **Through the Protégé plugin** an update costs 0.6-1.2 s (median), the load 6.2 s: about as much
  as ELK (0.7-0.9 s) and faster than HermiT, Openllet and Whelk; most of it is the OWL API side
  (reading the revision and the taxonomy back), the same for every OWL API reasoner here.
- **Coverage** (revisions answered of 1,185 = 79 sources x 5 revisions x 3 repetitions): KM CLI
  session 1,170, plugin 1,140, ELK 1,155, HermiT 1,055, Openllet 936, FaCT++ 930, JFact 790,
  Openllet incremental 723. KM's 3 timeouts are the load of `ore_ont_1194` (also a timeout fresh);
  the plugin additionally fails on the 3 repetitions of `ore_ont_10860` (the `owl:differentFrom`
  input it also refuses in the classification suite) and times out loading `ore_ont_10689`.
- **KM head against 1.7.0**: same answers, same update times (215 s against 217 s on 312 common
  updates).

## Tables

`summary.md`: coverage and agreement per configuration, median time per revision kind with
median memory, and total time on the common updates against the KM CLI session and against the
KM plugin. `per-revision.csv`: one row per source, configuration, repetition and revision
(status, wall time, sampled peak memory, answer fingerprint, verdict). `disagreements.csv`: every
answer that differs from the majority.

## Workload

The 80 sources of the v1.4.5 update panel (`results/benchmarks/2026-10-04-v1.4.5-comparative/`,
selection stratified by size) with the revisions prepared then (`prepared-updates-53201177` on Ibex;
one source failed preparation and is counted, not replaced): 000 the source, 001 one logical axiom
deleted, 002 restored (an addition), 003 a batch of axioms deleted, 004 restored. 002 and 004 are
byte-identical to 000.

## Method

- **Session** (three repetitions, one process each): every revision is applied in turn.
  KM CLI: `km incremental-source`, one JSONL request per revision with the complete new source
  (`init`, then `replace`); KM computes the difference itself. OWL API (KM plugin and the others):
  `IncrementalClassifier` (`paper/benchmark/suites/runners/`) keeps one `OWLOntology` and the
  reasoner from `createReasoner` (buffering), applies the revision as axiom removals and additions,
  calls `flush()` and reads the full named taxonomy (`FullIriClassifier.writeSnapshot`). The time
  of a revision is from sending it to the complete answer, including parsing the revision file and
  writing the taxonomy, the same for every configuration. Openllet incremental:
  `openllet.modularity.IncrementalClassifier` (openllet-modularity 2.6.5) through a small factory
  (`java-openllet/`), as it ships none. ELK 0.6.0 updates incrementally by default.
- **Fresh** (one repetition): a new process per distinct revision (000, 001, 003): `km classify`, and
  Konclude 0.7.0-1138 on the OWL/XML conversion of the revision.
- After each run (untimed): the taxonomy is reduced with the release protocol's strict adapter and
  full-IRI fingerprint. Majority per source and revision: HermiT, Openllet, Openllet incremental,
  JFact, FaCT++ and fresh Konclude vote (one vote each; at least two and more than any other
  answer; each judged against the others); KM, ELK and Whelk never vote.
- Protocol: one core (pinned), 240 s per revision, 20 GiB peak memory of the process tree; Ibex
  `batch`, `cpu_intel_gold_6248`, `--exclude=cn603-25-l`. A session stops at its first failed
  revision; later revisions count as "not reached".

## Versions

As `../2026-12-01-classification-owlapi/inventory.json`, plus Openllet incremental:
`runner-openllet-inc.jar` (Openllet 2.6.5 + openllet-modularity 2.6.5, OWL API 5.5.1, SHA-256
5121cc422ddfc93d…).

## Reproduction

```sh
bash $R/src/suites/submit.sh prep            # revision signatures and OWL/XML: jobs 56883925, 56884840
bash $R/src/suites/submit.sh updates         # job 56886530 (80 sources x 14 configurations)
bash $R/src/suites/submit.sh agg updates     # tables
```

Not checked: whether a reasoner reuses work internally (only time is measured; KM's reuse receipts
stay in the raw records on Ibex, `$R/updates/out/`); edits other than single and batch deletions
of logical axioms and their restoration; the Protégé GUI itself.

Compute: about 63 core-hours on Ibex for this suite (Slurm CPU time incl. preparation and checks; all four suites together 170 core-hours, Ibex only, no Shaheen). Raw outputs stay on Ibex scratch under `/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/`.
