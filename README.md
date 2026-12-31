# Kobayashi-MaRust

**A vibe-coded, certified OWL 2 DL reasoner in Rust.**

[![CI](https://github.com/bio-ontology-research-group/kobayashi-marust/actions/workflows/ci.yml/badge.svg)](https://github.com/bio-ontology-research-group/kobayashi-marust/actions/workflows/ci.yml)
[![License: BSD-3-Clause](https://img.shields.io/badge/License-BSD--3--Clause-blue.svg)](LICENSE)
[![Rust](https://img.shields.io/badge/engine-Rust-orange.svg)](engine)
[![Lean 4](https://img.shields.io/badge/proofs-Lean%204-brightgreen.svg)](lean)

Kobayashi-MaRust (KM) classifies OWL 2 DL ontologies. AI coding agents wrote
almost all of its code under human direction ("vibe coding"). Nobody reads
every line of such code, so KM does not ask you to trust it: Lean 4 proofs
cover the reasoning rules, and KM can hand each answer to a proof-checked
program that confirms it.

KM is one program, `km`, and a plugin for
[Protégé](https://protege.stanford.edu/).

## Highlights

- **All of OWL 2 DL.** Nominals, number restrictions, inverse and chained
  properties, datatypes and DL-safe rules. KM reads functional syntax,
  OWL/XML, RDF/XML and Turtle, and refuses input that is outside OWL 2 DL.
- **Checked against the W3C OWL 2 test cases.** Of the 350 approved OWL 2 DL
  test runs, KM answers 345 correctly through the OWL API and none wrongly
  (HermiT: 345); on the command line it answers 293 of the 306 approved
  consistency runs (functional syntax and RDF/XML) correctly. The tests run with every release
  ([`conformance/owl2/`](conformance/owl2/README.md)).
- **Fast and correct.** On the 1,708 valid ORE 2015 ontologies (one core,
  240 s and 20 GiB per run), KM correctly solves 1,653 with no wrong answer.
  An answer counts only if it equals the reference answer that the majority
  of eight independent reasoners, or a hand check, gives. Konclude 0.7.0
  correctly solves 1,650 (4 wrong), HermiT 1,557 and RustDL 0.4.44 1,535. On
  the 1,648 that KM and Konclude both solve correctly, KM needs 1,776 s in
  total and Konclude 3,161 s.
- **Correct where it was checked.** No KM answer on the ORE pool was shown
  wrong; every disputed KM answer checked by hand was right. For each of the
  2,737 answers of other reasoners that the benchmarks count as wrong there is
  a small proof (usually 4 axioms) that the other reasoner is wrong, checked
  by independent reasoners
  ([`results/benchmarks/2026-12-01-wrong-answer-proofs/`](results/benchmarks/2026-12-01-wrong-answer-proofs/)).
- **Proofs and checked answers.** Lean 4 proofs cover each of KM's
  reasoning methods, and KM can hand answers to proof-checked programs that
  confirm them. See [what "certified" means](#what-certified-means).
- **Works in Protégé.** The [plugin](#protégé-plugin) correctly solves
  1,644 of the ORE ontologies, with no wrong answer, and gives the same
  answers as the command line wherever both answer. In 1.9.1 it is about
  twice as fast on large ontologies (ore_ont_8486: 76 s to 30 s).
- **More than a class hierarchy.** Types and equalities of individuals,
  property values, property hierarchies, explanations (justifications) and
  incremental re-classification after an edit (0.05-0.10 s per edit, median).

Benchmarks against Konclude, HermiT, ELK, Whelk, Openllet, FaCT++, JFact,
RustDL, OxidOWL and Sequoia, on real, generated, incremental and explanation
workloads, are in the [1.9.1 release notes](docs/RELEASE-1.9.1.md), with the
data and one command per suite under [`results/benchmarks/`](results/benchmarks/).

## Install

Download `km` for your platform (Linux and macOS on x86-64 and ARM, Windows
on x86-64) from the
[releases page](https://github.com/bio-ontology-research-group/kobayashi-marust/releases).
It is a single file with no dependencies.

Or build it from source with a recent stable Rust:

```sh
git clone https://github.com/bio-ontology-research-group/kobayashi-marust.git
cd kobayashi-marust/engine
cargo build --release --locked --features mimalloc
./target/release/km --help
```

## Use

Classify an ontology:

```sh
km classify ontology.owl              # JSON result on standard output
km classify --lines ontology.owl      # one tab-separated row per result
```

Ask for more than the class hierarchy:

| Option | Adds |
|---|---|
| `--realize` | types of individuals, and which individuals are the same |
| `--values` | object and data property values of individuals |
| `--different` | individuals that must be different |
| `--properties`, `--data-properties` | the property hierarchies |
| `--export-model` | a model of the ontology, if it is consistent |
| `--iris full` | full IRIs in the output instead of the input's spelling |

Other commands:

```sh
km explain ontology.owl subclass EX:Child EX:Parent   # why does this hold?
km profile ontology.owl                               # which OWL features are used?
km classify --help                                    # every option
```

If the input is not valid OWL 2 DL, KM says what is wrong and exits with
code 2. If KM cannot give a complete answer, it says so and exits with
code 3. It never returns a partial answer as if it were complete.

### Very large ontologies

KM classifies Uberon (26,739 classes with all imports merged) with the plain
command, no option needed: about 45 minutes on one thread, in a job with
64 GB of memory (peak 52 GB). When KM's usual settings will not do for an
input, it says so in one line on standard error and starts again with a
method made for such inputs (on Linux, macOS and Windows; measured on Linux). How much memory to give, what KM prints, and what was checked:
[very large ontologies](docs/LARGE-ONTOLOGIES.md).

More detail: [input formats](docs/INPUT-FORMATS.md),
[individuals](docs/REALIZATION.md), [properties](docs/PROPERTIES.md),
[explanations](docs/EXPLANATIONS.md),
[incremental reasoning](docs/INCREMENTAL-REASONING.md),
[datatypes](docs/DATATYPES.md), [rules](docs/DL-SAFE-RULES.md).

## Protégé plugin

1. Download the jar for your Protégé from the
   [releases page](https://github.com/bio-ontology-research-group/kobayashi-marust/releases):
   `kobayashi-marust-protege5-<version>.jar` for Protégé 5.6, or
   `kobayashi-marust-protege6-<version>.jar` for Protégé 6.
2. Copy it into the `plugins` folder of your Protégé and restart Protégé.
3. Choose **Reasoner → Kobayashi-MaRust → Start reasoner**.

The jar contains `km` for all five platforms, so nothing else needs to be
installed. A request to list KM under Protégé's **File → Check for
plugins** is open with the Protégé project. Setup details, the supported
queries and troubleshooting are in [`protege/README.md`](protege/README.md).

## What "certified" means

- **Proofs about the methods.** The Lean 4 development in [`lean/`](lean/)
  proves, for each of KM's three reasoning methods, that it gives only true
  answers and finds all of them on the language it handles: the EL
  completion procedure, the consequence-based engine, and the hypertableau
  engine translated from Konclude. A separate reference procedure is proved
  to terminate and decide consistency on every ontology whose property
  hierarchy is regular in the sense of SROIQ. The proofs contain no `sorry`
  and use only Lean's three standard axioms. The scope and the open cases
  of each proof are in [`EL-ALGORITHM-PROOF.md`](docs/EL-ALGORITHM-PROOF.md),
  [`CB-ALGORITHM-PROOF.md`](docs/CB-ALGORITHM-PROOF.md) and
  [`KONCLUDE-HT-ALGORITHM-PROOF.md`](docs/KONCLUDE-HT-ALGORITHM-PROOF.md).
- **Checks of each answer.** KM can write a certificate for an answer, and
  a checker built from the Lean code confirms it before the answer is
  printed; an answer the checker does not accept is refused, never printed.
  See [`docs/CHECKERS-ON.md`](docs/CHECKERS-ON.md),
  [`EL-RUST-REFINEMENT.md`](docs/EL-RUST-REFINEMENT.md),
  [`CB-RUST-REFINEMENT.md`](docs/CB-RUST-REFINEMENT.md) and
  [`KONCLUDE-RUST-REFINEMENT.md`](docs/KONCLUDE-RUST-REFINEMENT.md).
- **What is not proved.** The Rust code itself is outside the proofs,
  except the core loops of the EL engine. So are the OWL parsers and the
  choice of method. The two wrong answers fixed in 1.9.0 came from
  shortcuts in the Rust code that the proofs do not model. Model exports
  (`--export-model`) are checked against the ontology before they are
  written. For these parts
  KM relies on the per-answer checks and on large comparison runs against
  other reasoners.

Every release must pass all Lean gates on the exact tagged source. To run
them yourself:

```sh
cd lean && lake exe cache get && cd ..
./lean/run-elc-certification-gate.sh
./lean/run-ht-certification-gate.sh
./lean/run-cb-certification-gate.sh
./lean/run-routing-certification-gate.sh
./lean/run-rules-certification-gate.sh
```

## How it works

`km classify` reads the ontology, looks at which OWL features it uses, and
picks a reasoning method:

- an EL completion procedure for ontologies in the EL family;
- a consequence-based engine for most other ontologies;
- a hypertableau engine, translated from Konclude, for the rest.

KM's older hypertableau engine of its own no longer answers; it gave wrong
answers on some inputs ([`docs/OWN-HT-OFF.md`](docs/OWN-HT-OFF.md)). It still
backs the DL-safe rules route, which has its own Lean checker.

See [`docs/ROUTING.md`](docs/ROUTING.md).

## Known limits

- Konclude is faster than KM on many ontologies with datatypes, nominals
  (classes defined by listing individuals) or number restrictions.
- 13 of the 1,708 valid ORE pool ontologies are not solved within 240 s.
- Through the OWL API the plugin takes about 35 times as long as
  `km classify` at the ORE median (4.3 s against 0.12 s), mostly Java and
  the OWL API loading the file, which Protégé has done before the reasoner
  starts.
- `km explain` refuses modules over 256 axioms by default
  (`--max-axioms` raises the limit).
- Manchester syntax is not accepted.

The full list is in the [release notes](docs/RELEASE-1.9.1.md).

## Repository layout

- [`engine/`](engine/): the Rust reasoner and its tests
- [`lean/`](lean/): Lean proofs and checkers
- [`protege/`](protege/): the Protégé plugin
- [`docs/`](docs/): formats, design notes, release notes and benchmarks
- [`CHANGELOG.md`](CHANGELOG.md): release history

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

KM's own code is under the [BSD 3-Clause License](LICENSE). Two parts come
from LGPL-3.0 projects: the hypertableau engine in
`engine/src/konclude_ht/` is a translation of
[Konclude](https://github.com/konclude/Konclude), and the readers for
OWL/XML, RDF/XML and Turtle use
[Horned-OWL](https://github.com/phillord/horned-owl). The `km` binary
contains both.
