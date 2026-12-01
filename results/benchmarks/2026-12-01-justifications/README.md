# Justifications of entailments, 2026-12-01

KM's explanations (`km explain`, and the Protégé plugin's OWL Explanation generator) against
the OWL Explanation API (what Protégé's explanation panel uses) over HermiT, Openllet, JFact,
FaCT++ and ELK: time, number of justifications and correctness (entailment and subset
minimality, checked independently by HermiT).

## Result

406 queries (entailed named subsumptions or unsatisfiable classes) from 167 sources; every tool
gets the same input (the STAR module of the query, 2-256 logical axioms, median 25) and asks for up
to 10 justifications.

| configuration | answered | timeout | refused / error | median time (s) | correct returned | not minimal |
|---|---:|---:|---:|---:|---:|---:|
| KM head, CLI (defaults) | 312 | 15 | 79 | 2.50 | 965 | 7 |
| KM head, CLI, `--max-axioms 4096` | 360 | 44 | 2 | 2.46 | 1,039 | 10 |
| KM 1.7.0, CLI | 317 | 10 | 79 | 2.03 | 1,003 | 7 |
| KM head, Protégé plugin | 285 | 15 | 106 | 3.70 | 829 | 7 |
| KM 1.7.0, Protégé plugin | 289 | 10 | 107 | 3.44 | 862 | 7 |
| OWL Explanation + HermiT | 405 | 1 | 0 | 3.73 | 1,401 | 0 |
| OWL Explanation + FaCT++ | 389 | 17 | 0 | 1.88 | 1,269 | 4 |
| OWL Explanation + Openllet | 350 | 16 | 40 | 3.06 | 1,011 | 0 |
| OWL Explanation + JFact | 339 | 61 | 6 | 3.16 | 998 | 0 |
| OWL Explanation + ELK | 405 | 1 | 0 | 3.11 | 767 | 0 (misses many outside EL) |

- **KM returns non-minimal justifications** on 3 queries (2 fuzz cases, and `ore_ont_10517` with
  `--max-axioms 4096`): a returned set strictly contains another returned set, although KM marks
  every set subset-minimal. Every justification KM returns is entailed and taken from the source
  (0 "not entailed"). Minimal test: `km-issues/explain-nonminimal/` (10 axioms; KM head and 1.7.0
  fail; the plugin returns the same sets). The second set of the pair carries a
  `Declaration(Class(F))` as one of its axioms, so KM's deletion search seems to treat the
  declaration as a removable source axiom.
- **KM refuses larger modules by default**: 77 of the 79 refusals are KM's default explanation
  bound (`--max-axioms 256` counts every source axiom, declarations included; the modules were
  picked by logical-axiom count). With `--max-axioms 4096` KM answers 360 queries but times out on
  44 (median module 91 axioms): every deletion check is a full classification.
- **KM says when it stops early**: on 22 queries KM's check budget ran out and it reported an
  incomplete enumeration (the plugin throws `ExplanationException` there, as documented). No tool
  claimed a complete enumeration and missed a justification another tool found.
- **Counts and time**: where both answer, KM head (default) finds 962 correct justifications on
  311 queries against HermiT's 1,025 (288 queries with the same count); with `--max-axioms 4096`
  1,039 against 1,043 on 360 queries (359 the same). Median time per query: KM CLI 2.5 s, plugin
  3.7 s, OWL Explanation 1.9 s (FaCT++) to 3.7 s (HermiT); total over common queries KM head
  5,606 s against HermiT 1,571 s (KM loses on the few slow queries; it is faster on 176 of 311).
- **FaCT++** also returned 4 non-minimal justifications (2 fuzz-blocking queries).

## Queries

`paper/benchmark/suites/java/org/kmbenchmark/PickQueries.java`, fixed before any measured run: HermiT
classifies the source; candidates are entailed, non-asserted named subsumptions and unsatisfiable
named classes; the 400 hash-first candidates get their STAR module; up to 3 with the largest
modules of 2..256 logical axioms are kept (at most one unsatisfiability). Sources: the 80 real
ORE sources of the v1.4.5 update/justification panel (`results/benchmarks/2026-10-04-v1.4.5-comparative/workload-selection.json`;
12 HermiT classification timeouts at 900 s and 1 parse error give no queries), the 60 random
ontologies up to 2,500 classes, and 100 fuzz cases of the random suite. Query counts by kind:
real 136, scaled 159, fuzz-standard 35, fuzz-blocking 76.

## Method

- KM CLI: `km explain --max-justifications 10 MODULE subclass SUB SUPER` (`unsatisfiable SUB` for
  owl:Nothing), JSON schema 2; KM defaults otherwise.
- Protégé plugin: `KMExplanationGeneratorFactory().createExplanationGenerator(ontology)
  .getExplanations(entailment, 10)` (OWL Explanation 5.0.1, OWL API 5.5.1), `KM_BIN` = the same
  km binary.
- Others: `ExplanationManager.createExplanationGeneratorFactory(reasonerFactory, manager supplier)`
  (OWL Explanation 5.0.1; FaCT++ 2.0.1 on OWL API 4.5.29), `getExplanations(entailment, 10)`.
- Tool: `ExplainAll` (same directory). Time: wall-clock of the whole process (JVM start and load
  included); `summary.md` also gives the generator call alone.
- Check (untimed, 900 s): `VerifyJustifications` with HermiT, and JFact for HermiT's own output:
  every axiom in the module, the set entails the query, no single axiom can be dropped. Equal
  justifications are matched by the module's own rendering of each axiom. A second pass
  (`reverify.py`, job 56890833) re-ran all checks after the matching was fixed for justifications
  written by OWL API 4 (FaCT++).
- Protocol: one core, 240 s, 20 GiB per query run; Ibex `batch`, `cpu_intel_gold_6248`,
  `--exclude=cn603-25-l`. One repetition per query.

## Files

- `summary.md`: tables for all queries and by source kind, pairwise times against KM head.
- `per-query.csv`: one row per query and configuration: status, wall time, generator time, peak
  memory, returned, correct, not minimal, not entailed, union size, missed, KM's own completeness
  and budget flags.
- `flags.csv`: every non-minimal, non-entailed or missed-while-claiming-complete row.
- `km-issues/explain-nonminimal/`: minimal test (`check.sh /path/to/km`).

## Reproduction

```sh
bash $R/src/suites/submit.sh prep            # queries: job 56883776
bash $R/src/suites/submit.sh justifications  # job 56885743 (228 x 9 tasks)
sbatch --job-name=bs-justifications-maxax --array=0-226 $R/src/suites/sbatch/suite.sbatch run_explain.py 1 --configs km-head-maxax   # job 56890841
sbatch --job-name=bs-reverify --array=0-39 $R/src/suites/sbatch/reverify.sbatch 40   # job 56890833
bash $R/src/suites/submit.sh agg justifications   # job 56893249
```

Not checked: laconic justifications; more than 10 per query; Openllet's own explanation
service (only the OWL Explanation black box was run); repetition variance.

Compute: about 43 core-hours on Ibex for this suite (Slurm CPU time incl. preparation and checks; all four suites together 170 core-hours, Ibex only, no Shaheen). Raw outputs stay on Ibex scratch under `/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/`.
