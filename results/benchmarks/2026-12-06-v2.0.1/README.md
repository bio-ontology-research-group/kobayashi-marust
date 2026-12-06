# KM v2.0.1 benchmark (6 December 2026)

KM 2.0.1 was run on every ontology of the OBO Foundry and of BioPortal that
could be downloaded and loaded on 5 December 2026, next to eleven other
reasoners, and on the three suites used for the earlier releases. This file
gives the results, the comparison, and what they mean for users.

## What is new in practice

- **Real ontologies load.** Most ontologies in the two repositories are not
  OWL 2 DL as published, and many carry rules. In tolerant mode
  (`km classify --lenient`) KM 2.0.1 classifies 179 of 213 OBO ontologies and
  1,152 of 1,239 BioPortal ontologies. KM 1.9.3 in the same mode classified
  131 and 802. Refusals fell from 71 to 2 (OBO) and from 412 to 18
  (BioPortal).
- **The answers agree with HermiT wherever both finish.** On the 150 OBO
  ontologies that KM (tolerant) and HermiT both classify, the two answers are
  the same set of subsumptions on all 150. In strict mode KM agrees with
  HermiT on all 102 OBO and 675 of 676 BioPortal ontologies; on the one that
  differs (EFO) KM is right and HermiT misses 119 subsumptions (below).
- **KM finishes where the other complete reasoners do not.** KM classifies 29
  OBO and 93 BioPortal ontologies that HermiT does not finish, and 80 and 144
  that Openllet does not. Two BioPortal ontologies outside OWL 2 EL are
  classified by KM and by no other complete reasoner: RADLEX (46,900 classes;
  HermiT, JFact, Openllet and RustDL time out, Konclude runs out of memory)
  and KTAO (8,966 classes; the others reject it or time out). ELK and Whelk
  also return an answer for both, but they are complete only for OWL 2 EL.
- **No ontology is classified by KM alone when ELK and Whelk are counted.**
  This was the question behind the run: an ontology that no existing reasoner
  could classify and KM can. With all thirteen other configurations there is
  none in OBO and none in BioPortal.
- **Konclude remains ahead on coverage and time on these two sets.** Konclude
  classifies 194 (released) and 196 (development) OBO ontologies and 1,201 and
  1,209 BioPortal ontologies, and on the ontologies both classify it needs
  about a fifth of KM's total time. KM classifies 8 BioPortal ontologies and
  1 OBO ontology that released Konclude does not.

## Protocol

One core, 1,800 s wall time, 64 GiB peak memory of the process tree, Java heap
48 GiB, classification only, on Intel Gold 6248 nodes of Ibex. An ontology
counts as solved when the reasoner exits normally with a complete answer.
Inputs: 213 OBO ontologies and 1,239 of 1,249 BioPortal ontologies (ten could
not be loaded by the OWL API), each merged with its imports and written in
functional syntax by the OWL API. Scripts are in `scripts/`; one row per
ontology and reasoner is in `obo-bioportal/per-input.tsv.gz`.

KM was run in two modes. Strict mode accepts OWL 2 DL only. Tolerant mode
(`--lenient --unknown-datatypes=free`) leaves out annotations and the axioms
that violate OWL 2 DL, each with a warning (see
`docs/V1.7.0-LENIENT-INPUT.md`). The other reasoners load the same files
through the OWL API or their own parser and apply their own tolerance.

## OBO Foundry (213 ontologies)

| reasoner | classified | timeout | out of memory | error or refused | median time (s) |
|---|---:|---:|---:|---:|---:|
| ELK 0.6.0 | 212 | 0 | 0 | 1 | 3.99 |
| Whelk 2.0.0 | 210 | 1 | 0 | 2 | 5.37 |
| Konclude (development) | 196 | 5 | 11 | 1 | 0.24 |
| Konclude 0.7.0 | 194 | 6 | 11 | 2 | 0.22 |
| **KM 2.0.1, tolerant** | **179** | 29 | 3 | 2 | 0.35 |
| RustDL 0.4.44 | 157 | 53 | 1 | 2 | 0.41 |
| HermiT 1.4.5 | 154 | 48 | 0 | 11 | 6.10 |
| KM 1.9.3, tolerant | 131 | 10 | 1 | 71 | 0.24 |
| JFact 5.0.3 | 130 | 56 | 0 | 27 | 5.29 |
| KM 2.0.1, strict | 113 | 13 | 0 | 87 | 0.18 |
| KM 1.9.3, strict | 110 | 7 | 0 | 96 | 0.19 |
| OxidOWL 2.1.2 | 109 | 62 | 2 | 40 | 0.87 |
| FaCT++ 1.6.5 | 102 | 33 | 0 | 78 | 2.79 |
| Openllet 2.6.5 | 99 | 111 | 0 | 3 | 4.00 |
| Sequoia 0.6.1 | 72 | 4 | 0 | 137 | 4.47 |

## BioPortal (1,239 ontologies)

| reasoner | classified | timeout | out of memory | error or refused | median time (s) |
|---|---:|---:|---:|---:|---:|
| ELK 0.6.0 | 1,237 | 1 | 0 | 1 | 2.58 |
| Whelk 2.0.0 | 1,236 | 1 | 0 | 2 | 3.25 |
| Konclude (development) | 1,209 | 9 | 16 | 5 | 0.09 |
| Konclude 0.7.0 | 1,201 | 14 | 15 | 9 | 0.07 |
| **KM 2.0.1, tolerant** | **1,152** | 61 | 8 | 18 | 0.09 |
| RustDL 0.4.44 | 1,119 | 91 | 5 | 24 | 0.09 |
| HermiT 1.4.5 | 1,096 | 80 | 0 | 63 | 2.57 |
| JFact 5.0.3 | 1,044 | 128 | 0 | 67 | 2.50 |
| Openllet 2.6.5 | 1,036 | 184 | 0 | 19 | 2.49 |
| OxidOWL 2.1.2 | 962 | 134 | 3 | 140 | 0.07 |
| FaCT++ 1.6.5 | 846 | 60 | 1 | 332 | 1.64 |
| KM 1.9.3, tolerant | 802 | 22 | 3 | 412 | 0.07 |
| KM 2.0.1, strict | 699 | 20 | 2 | 518 | 0.06 |
| KM 1.9.3, strict | 694 | 14 | 2 | 529 | 0.06 |
| Sequoia 0.6.1 | 376 | 12 | 0 | 851 | 3.46 |

ELK and Whelk decide OWL 2 EL and ignore the other axioms, so their answer is
complete only on the EL ontologies.

### KM 2.0.1 (tolerant) against single reasoners

| set | other reasoner | both classify | KM total (s) | other total (s) | only KM | only the other |
|---|---|---:|---:|---:|---:|---:|
| OBO | Konclude 0.7.0 | 178 | 4,670 | 755 | 1 | 16 |
| OBO | HermiT | 150 | 897 | 11,947 | 29 | 4 |
| OBO | Openllet | 99 | 112 | 4,205 | 80 | 0 |
| BioPortal | Konclude 0.7.0 | 1,144 | 10,189 | 1,945 | 8 | 57 |
| BioPortal | HermiT | 1,059 | 5,645 | 28,088 | 93 | 37 |
| BioPortal | Openllet | 1,008 | 4,339 | 14,839 | 144 | 28 |

## Agreement of the answers

`scripts/cmp.py` compares KM's answer with the answer of HermiT, Openllet,
FaCT++ and JFact as sets of subsumptions between satisfiable named classes
(after transitive closure), together with the unsatisfiable classes and the
consistency verdict. Files: `obo-bioportal/*-cmp-*.txt`.

| set, KM mode | reference | same answer | KM has fewer rows | KM has more rows | consistency differs |
|---|---|---:|---:|---:|---:|
| OBO, strict | HermiT | 102 | 0 | 0 | 0 |
| OBO, tolerant | HermiT | 150 | 0 | 0 | 0 |
| OBO, tolerant | Openllet | 98 | 1 | 0 | 0 |
| BioPortal, strict | HermiT | 675 | 0 | 1 | 0 |
| BioPortal, strict | Openllet | 637 | 0 | 3 | 0 |
| BioPortal, tolerant | HermiT | 1,021 | 34 | 2 | 2 |
| BioPortal, tolerant | Openllet | 951 | 40 | 7 | 10 |

- **Strict mode never has fewer rows than a reference.** It has more than
  HermiT on one ontology, EFO: KM reports 910,685 subsumptions and HermiT
  910,566. The 119 extra rows are subclasses of "head and neck disorder",
  which is defined by a location. ELK, which is sound, reports the same total
  as KM, and ELK and Whelk both contain the extra row that was checked by
  hand, so HermiT is incomplete here. The three ontologies where KM has more
  rows than Openllet were not examined one by one.
- **Tolerant mode has fewer rows on 34 BioPortal ontologies.** These are
  ontologies where KM left out axioms that violate OWL 2 DL and HermiT used
  them. This is the stated cost of the repair: every row KM reports follows
  from axioms of the source, and rows that need a left-out axiom are missing.
  The warnings name the number and kind of axioms left out.
- **Consistency differs from HermiT on two BioPortal ontologies** (BIOLINK,
  GBOL). HermiT finds them inconsistent through axioms that use one name as
  an object property and a data property; KM leaves those axioms out and
  classifies the rest.
- JFact differs from the other three references on many ontologies and is
  left out of the table; its rows are in the files.

## Standard suites (240 s, 20 GiB, one core)

Protocol and inputs as for v1.9.2 (`paper/generated/v1.9.2-benchmarks`); the
records of the other reasoners are those of 1 December 2026. "Correct" means
equal to the reference answer (plurality of the eight voting reasoners; KM
does not vote). Files: `suites/`.

| suite | reasoner | correct | wrong | no reference | total time on correct (s) |
|---|---|---:|---:|---:|---:|
| ORE pool (1,708) | KM 2.0.1 | 1,653 | 0 | 42 | 1,566 |
| | Konclude 0.7.0 | 1,650 | 4 | 43 | 3,166 |
| | Konclude (development) | 1,653 | 1 | 43 | 3,217 |
| | HermiT | 1,557 | 0 | 0 | 21,917 |
| | RustDL | 1,535 | 1 | 1 | 7,167 |
| | Openllet | 1,420 | 10 | 0 | 18,602 |
| | FaCT++ | 1,354 | 22 | 0 | 14,420 |
| | JFact | 1,121 | 135 | 0 | 16,083 |
| Generated (480) | KM 2.0.1 | 472 | 0 | 7 | 286 |
| | KM 2.0.1, Protégé plugin | 472 | 0 | 7 | 1,703 |
| | HermiT | 469 | 0 | 2 | 1,436 |
| | Konclude (development) | 468 | 5 | 7 | 165 |
| | FaCT++ | 459 | 2 | 2 | 1,139 |
| | Konclude 0.7.0 | 454 | 11 | 7 | 166 |
| | RustDL | 428 | 32 | 2 | 581 |
| | JFact | 382 | 44 | 2 | 858 |
| | Openllet | 351 | 3 | 2 | 750 |

KM 2.0.1 gives no wrong answer on either suite, as in v1.9.2, and its counts
and times are unchanged within noise (ORE pool: 1,695 of 1,708 classified,
median 0.12 s). HermiT is the only other reasoner without a wrong answer; it
classifies 96 fewer ORE inputs and needs 23 times KM's time on the inputs
both classify. Every other reasoner returns wrong answers on some inputs.

Incremental classification (80 sources, five revisions each): KM 2.0.1
answers 1,170 of 1,186 session revisions, none differing from the majority,
with a median of 0.05 to 0.09 s per update; the Protégé plugin answers 1,165
(1.9.1: 1,140). See `suites/updates-summary.md`.

## What KM still does not do

- 29 OBO and 61 BioPortal ontologies run out of time in 30 minutes, among
  them fbbt, hp, mp and xpo, which Konclude classifies.
- Rule ontologies whose rule instances cannot be pruned (at-most restrictions
  with a bound of 2 or more beside the rules) are compiled for every named
  individual and are slow; agro, geno, ohpi, swo and slso time out or run out
  of memory for this reason.
- 18 BioPortal and 2 OBO ontologies are still refused: 12 with rules over
  data values, complex class atoms, or rules beside nominals, and 8 where an
  internal resource limit of the consequence-based engine is reached and the
  tableau does not answer (mondo and ppo among them).
- One BioPortal ontology (DDSS, 815,244 classes) is classified by no reasoner.

## Reproduction

```
sbatch --array=0-53 scripts/run2.sbatch obo km-2.0.1-lenient
sbatch --array=0-51 --time=13:00:00 scripts/run2.sbatch bioportal km-2.0.1-lenient --chunk 24
python3 scripts/agg.py obo; python3 scripts/cmp.py obo km-2.0.1-lenient
```

The KM binary was built from commit `f378002eba0a` with
`cargo build --release --features mimalloc`. The release tag adds four
commits after it: sessions and the incremental protocol keep refusing
undeclared names and rules with built-in atoms, a timing-dependent test was
made robust, one refusal message was reworded, and a fallback for rule
ontologies was withdrawn because it let one small test input run without end.
The 154 runs on ontologies with rules that the benchmarked build classified
(118 tolerant, 36 strict) were repeated with the release build: all are
classified again, with the same number of rows and unsatisfiable classes.
