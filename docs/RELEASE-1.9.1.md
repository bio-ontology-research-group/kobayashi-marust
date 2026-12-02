# KM 1.9.1 (2026-12-03)

1.9.1 makes the Protégé plugin faster and fixes two bugs: rule ontologies
given as OWL/XML, RDF/XML or Turtle took a slow route (issue #7), and
`--export-model` could write a structure that is not a model. It also adds a
checked proof for every answer of another reasoner that the benchmarks count
as wrong. All benchmark numbers count only **correctly solved** inputs: an
answer counts when it equals the reference answer, which is the majority of
eight independent reasoners (Konclude 0.7.0, HermiT, Openllet, JFact, FaCT++,
Sequoia, OxidOWL, RustDL; at least two votes and more than any other answer)
or, where they do not agree, a hand check. Answers on inputs with no reference
count as unconfirmed, never as correct.

## Benchmarks

Protocol as for 1.9.0: Ibex, one core (pinned), 240 s and 20 GiB per run,
Intel Gold 6248 nodes. The KM rows were rerun with the 1.9.1 build
(`results/benchmarks/2026-12-02-v1.9.1-rerun/`); the other reasoners' rows
are those of the 1.9.0 competitor run (`2026-12-01-competitors/`).

### ORE pool (1,708 valid ORE 2015 inputs, classification)

1,655 inputs have a reference answer
(`2026-12-02-v1.9.1-rerun/correct-solved-ore-pool.md`, made by
`2026-12-01-competitors/scripts/correct_solved.py`).

| reasoner | correctly solved | wrong | unconfirmed |
|---|---:|---:|---:|
| KM 1.9.1 | 1,653 | 0 | 42 |
| KM 1.9.0 | 1,653 | 0 | 42 |
| Konclude master (unreleased) | 1,653 | 1 | 43 |
| Konclude 0.7.0 | 1,650 | 4 | 43 |
| KM 1.9.1 Protégé plugin | 1,644 | 0 | 42 |
| HermiT 1.4.5 | 1,557 | 0 | 0 |
| RustDL 0.4.44 | 1,535 | 1 | 1 |
| Openllet 2.6.5 | 1,420 | 10 | 0 |
| ELK 0.6.0 | 1,392 | 261 | 52 |
| Whelk 2.0.0 | 1,370 | 250 | 46 |
| FaCT++ 1.6.5 | 1,354 | 22 | 0 |
| JFact 5.0.3 | 1,121 | 135 | 0 |
| Sequoia 0.6.1-alpha | 631 | 1 | 0 |
| OxidOWL 2.1.2 | 590 | 349 | 0 |

On the 1,648 inputs that KM 1.9.1 and Konclude 0.7.0 both solve correctly,
KM needs 1,776 s in total and Konclude 3,161 s; against HermiT, on 1,556
inputs, 1,111 s and 21,859 s. ELK and Whelk are OWL 2 EL reasoners; most of
their wrong answers are on inputs outside OWL 2 EL.

KM 1.9.1 solves the same 1,695 inputs as 1.9.0 with identical answers on all
of them. Its total time on those inputs in this run is 2,947 s, against
2,542 s for 1.9.0 in the run of the day before. Run on one node in turn, the
two builds take the same route on the six inputs with the largest difference
and their times are within 8 % (`paired-timing/paired-56958580.txt`), so the
difference is node and run variation.

The plugin row is the plugin-speed run (`2026-12-02-plugin-speed/`, the
plugin code of this release with the 1.9.0 engine plus the plugin-side km
changes); the plugin was not rerun on the ORE pool with the final 1.9.1
build.

### Random ontologies (480 generated inputs)

`2026-12-01-random/correct-solved.md`: KM 1.9.1 correctly solves 472 (command
line and plugin, none wrong; 7 unconfirmed), HermiT 469, Konclude master 468
(5 wrong), Konclude 0.7.0 454 (11 wrong). The plugin needs 1,723 s in total
over its correctly solved inputs, against 2,050 s for the 1.9.0 plugin.

### Incremental updates (80 sources, five revisions each)

No KM answer differs from the majority. Run side by side on one node per
source (`paired-timing/paired-updates.md`; 3 large sources were still running when the table was made):

| configuration | sources | 1.9.0 (s) | 1.9.1 (s) | 1.9.1 faster on |
|---|---:|---:|---:|---:|
| CLI session | 77 | 400.2 | 406.8 | 38 |
| Protégé plugin | 74 | 2,454.9 | 2,185.7 | 68 |
| fresh `km classify` per revision | 78 | 317.9 | 298.4 | 38 |

## Proofs for the other reasoners' wrong answers

`results/benchmarks/2026-12-01-wrong-answer-proofs/` holds a small proof for
each of the 2,737 answers of other reasoners that the benchmarks count as
wrong (2,314 classification, 423 consistency), resting on 1,157 witnesses:

- a missed subsumption, unsatisfiable class or inconsistency gets a minimal
  justification (median 4 axioms, 975 of 1,036 with at most 10 axioms; 472
  with a generated step-by-step derivation, 6 proved by hand);
- a false claim gets a model of the ontology that refutes it, and the
  smallest module on which the reasoner still errs.

A witness counts as verified when at least two of HermiT, Openllet, Konclude
0.7.0, Konclude master and JFact confirm every check and more confirm than
contradict (a reasoner is left out on inputs where it was wrong itself). All
1,157 are verified. None shows a KM answer wrong. KM's own Lean checkers
confirm 474 of the 1,036 justified entailments and 3,557 of 4,656 minimality
checks; the rest are inputs their routes do not certify. `recheck.sh` reruns
every check.

Wrong answers per reasoner (both suites, both tasks): OxidOWL 830, ELK 792,
Whelk 741, JFact 215, Sequoia 48, FaCT++ 41, RustDL 34, Konclude 0.7.0 16,
Openllet 14, Konclude master 6.

## Protégé plugin

docs/PLUGIN-SPEED.md. The plugin writes the ontology for km in one pass (no
grouping or comments), writes its request without HTML escaping, asks km for
compact answers and skips a witness search before the first answer; km keeps
its conformance caches in lenient mode. Answers are unchanged. In Protégé
(warm JVM, one core, office workstation):

| input | 1.9.0 (s) | 1.9.1 (s) |
|---|---:|---:|
| ore_ont_8792 | 2.1 | 1.0 |
| ore_ont_1886 | 13.2 | 6.9 |
| ore_ont_8486 | 76 | 30 |
| ore_ont_10689 | 91 | 45 |

On the ORE pool the plugin build and 1.9.0, run in the same hours, correctly
solve 1,644 and 1,642 inputs (none wrong), and take 15,230 s against 18,250 s
on the 1,642 both solve correctly. Most of the plugin's median time is still
the JVM and the OWL API loading the file (about 3.7 s at the ORE median).

## Fixes

- **Issue #7.** `--route auto` decided the route from the input file with a
  functional-syntax reader, which saw nothing in OWL/XML, RDF/XML or Turtle,
  so a rule ontology went to the slow `ht_rules` route. Classification now
  continues from the validated functional-syntax copy. IAO: 1,390-1,440 s to
  0.1 s in OWL/XML, RDF/XML and Turtle, the same 1,319 subsumptions.
  `engine/tests/input_syntax_routing.rs` checks route and output equality in
  all four syntaxes. The Protégé plugin always sends functional syntax and was
  not affected.
- **Model export.** On 53 small inputs of the proof work, `--export-model`
  wrote a structure the Lean finite-model checker rejected (52 from the
  `ht-bridge` route, 1 from `cb-horn`); the classification answers were right.
  `cb-horn` is fixed at the cause. Every export is now checked against the
  ontology before it is written; a failing export is replaced by a searched
  finite model or refused (exit 1). On the 53: 52 checked models, 1 refusal
  (no finite model). New `km check-model`. docs/MODEL-EXPORT.md.

## Release checks

On the release commit, office workstation, 2026-12-02/03:

| check | result |
|---|---|
| Lean rules certification gate | pass |
| Lean routing certification gate | pass (22 of 22 incremental publication cases) |
| Lean HT certification gate | pass |
| Rust tests, CI recipe | 3,320 library + 613 integration passed, 0 failed |
| Java plugin tests (`mvn verify`, Protégé 5 and 6) | 263 run, 0 failures, 0 errors, 33 skipped, on both |

The CB and ELC gates were not rerun: no change touches the CB engine or the
EL worker.

## Not checked

- The plugin with the final 1.9.1 build on the ORE pool (see above), and the
  plugin in an interactive Protégé window.
- Model exports with blocked nodes or data values are written unchecked and
  say so (`"checked": false`).
- `km explain` still reads functional syntax only.
- The justification suite was not rerun.
