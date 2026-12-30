# Classifying very large ontologies such as Uberon

Since 2.1.5 `km classify` classifies Uberon with no option:

```sh
km classify uberon.owl > answer.json
```

KM starts with its usual settings. When it sees that they will not do on this
input, it says so in one line on standard error and starts again with
settings made for such inputs. No answer changes by this: on every ontology
of our regression sets that earlier versions classify, the answer is byte for
byte the same as before. This page says what "large" means here, how much
time and memory to plan for, what KM prints, and what was checked.

## What "large" means here

Size in megabytes is not the point. KM classifies SNOMED-sized ontologies
with its usual settings. The ontologies meant here combine four things:

- several tens of thousands of classes,
- property chains and transitive properties (`part of`, `has part`) that are
  also inverses of each other,
- many disjointness axioms and class unions,
- existential restrictions nearly everywhere.

The example is **Uberon**, the anatomy ontology, in the form with all imports
merged (`uberon.owl`, release 2026-11-05):

| | Uberon 2026-11-05 |
|---|---|
| File in functional syntax | 75 MB |
| Classes | 26,739 |
| Object properties | 292, of them 46 transitive, 50 pairs of inverses |
| Logical axioms | 98,186, among them 3 DL-safe rules |
| Property chains | 79 |
| Disjointness axioms | 5,027 |

For such an input KM first computes everything that follows without case
distinctions (the "first phase"), and then tests the classes that are left
one by one.

## What happened before 2.1.5

KM 2.1.4 gave no answer for Uberon. The first phase stopped at its memory
ceiling of 38 GiB, twice, and its result was thrown away. KM then tested the
classes one by one without it: after 92 minutes 641 of 26,730 were done, and
167 of those had run into their time budget. There was no error message; the
run simply did not end.

## Time and memory

Measured on Uberon 2026-11-05, one thread, Intel Xeon Gold 6248, as Slurm
jobs with the memory limit in the first column. "Peak" is the most memory the
whole job held at one moment.

| Memory of the job | Time | Peak | What KM does |
|---|---|---|---|
| 200 GB | 2 h 46 min (9,931 s) | 155 GB | first phase with a ceiling of 112 GiB, then the class tests |
| 128 GB | 2 h 32 min (9,105 s) | 100 GB | first phase with a ceiling of 72 GiB, then the class tests |
| 64 GB | 6 h 48 min (24,504 s) | 50 GB | first phase does not fit; class tests without its result |

The answer is the same in all rows, byte for byte.

So: **give KM a machine or job with 128 GB or more if you can**, and it
needs under three hours. Below about 102 GiB it still classifies Uberon, but
takes more than twice as long.

KM reads the memory it may use from the machine, or from the limit of its
control group (a Slurm job, a container) when that is less. Nothing has to be
configured. The time depends on the machine: the same build needed between
5,600 and 10,300 s on nodes of the same processor type.

## What KM prints

All lines go to standard error and begin with `km:`. The answer on standard
output is not affected.

With enough memory (about 102 GiB or more):

```
km: the default settings reached their memory ceiling (38.0 GiB); starting again with the settings for large ontologies (memory ceiling of the first phase 112.0 GiB; docs/LARGE-ONTOLOGIES.md)
```

With less memory the first phase cannot be made larger. KM says how much
memory would be needed and goes on:

```
km: this ontology is too large for the first phase of the classification on this machine: it stopped at its memory ceiling of 35.8 GiB. With about 102 GiB of memory or more KM classifies such an ontology much faster; this machine or job has 64 GiB. Continuing without the result of that phase, which may take many times longer or not finish (docs/LARGE-ONTOLOGIES.md)
```

If then a class test runs into its time budget, KM starts again with the
other large settings:

```
km: the default settings gave up on a class test; starting again with the settings for large ontologies (memory ceiling of the first phase 35.8 GiB; docs/LARGE-ONTOLOGIES.md)
```

If even the large settings run out of memory in the first phase, KM names the
memory that would be needed (`km: not enough memory: ... the first phase
needs more than ... GiB, that is a machine or job with more than ... GiB`)
and goes on without that phase.

A line can appear more than once, because KM runs several worker processes.

## When exactly KM switches

KM starts again with the large settings, once, in two situations:

1. The first phase stopped at its memory ceiling, **and** the large settings
   would raise that ceiling to at least one and a half times its value. With
   the usual ceiling of 38 GiB this needs a machine or job of about 102 GiB.
2. A class test of the first round ended without a result under the usual
   settings (as a rule: its 30 s budget ran out).

Neither happens on an ontology that the usual settings classify without
trouble: on the 201 ontologies of our two regression sets no first phase
reached the ceiling and no class test ran into its budget. In the OBO and
BioPortal benchmarks (213 and 1,239 ontologies) a `km:` line appeared on 7
and 12 ontologies. All but one of them are ontologies that KM 2.1.4 does not
classify within the 30 minutes of the benchmark; the one that it does
classify only got the "too large" line, with the same answer as before.

## The settings, and how to set them by hand

"The large settings" are three settings. Each can be set by hand, and a value
set by hand always wins:

| Setting | Usual | Large | What it does |
|---|---|---|---|
| `KM_HT_SATURATION_RSS_GB` | 56 % of the memory, at most 38 GiB | 56 % of the memory, no upper bound | memory the first phase may use before KM gives it up |
| `KM_HT_FREE_DISJUNCT` | off | `1` | a class test leaves a union undecided when two of its members are constrained by nothing else on that element |
| `KM_SAT_W6` | off | `3` | the first phase stores the property-chain part of its tables once per distinct set instead of once per node |

To choose yourself instead of letting KM decide:

- `km classify --large ontology.owl` (or `KM_LARGE=1`) uses the large
  settings from the start. This saves the first attempt: a few minutes on
  Uberon.
- `KM_LARGE=0 km classify ontology.owl` never switches. KM then behaves as
  2.1.4 did.

## What to expect in the answer for Uberon

The answer for Uberon 2026-11-05 is consistent and has 327,750 direct
subsumptions. **495 classes are unsatisfiable** (344 UBERON, 99 CL and 52 GO
classes). This is not an error of KM. The 495 follow from a small number of
disjointness axioms as soon as `part of` and `has part` are read as inverses
of each other, which reasoners for the EL profile (ELK, Whelk) do not do. The
causes, with a small set of axioms for each, are reported to the Uberon
developers: <https://github.com/obophenotype/uberon/issues/3850>.

In JSON the classes are in the list `unsatisfiable`; with `--lines` each has
a row `UNSAT<TAB>class`.

## What was checked

No other reasoner classifies this file, so the answer could not simply be
compared:

- HermiT 1.4.5 does not finish.
- Konclude 0.7.0 runs out of memory, also on a machine where it could use
  more than 2,100 GiB.
- ELK and Whelk finish, but they ignore inverse properties and find 0
  unsatisfiable classes.

What was done instead:

- **Unsatisfiable classes.** For each of the 495 classes there is a small set
  of axioms, taken unchanged from the file, on which HermiT confirms that the
  class is unsatisfiable.
- **Subsumptions.** Every subsumption that ELK or Whelk find is in KM's
  answer. KM has 1,326 more. They follow from 23 of them, and 22 of these 23
  are confirmed by HermiT, by Openllet or by a proof by hand on a small set of
  axioms.
- **One subsumption is not confirmed:** `UBERON_0008596` below
  `UBERON_0018544`. The search for a small set of axioms that proves it ended
  without a result. KM's answer contains it; nothing contradicts it.
- **Repeated runs.** Five runs of the plain command, in jobs with 64, 128
  and 200 GB and with three builds of this version, gave the same answer,
  byte for byte.
- **Other ontologies.** On the 158 and 43 ontologies of the regression sets
  and on a test bed of 4,492 small ontologies with known answers, every
  answer is the same as with KM 2.1.4. The same holds when the large
  settings are forced from the start, and when KM is made to start again
  after every first phase.

## Other large ontologies

Ontologies of the same family (they import large parts of Uberon) that
KM 2.1.4 does not classify within three hours. Plain `km classify`, one
thread, a job with 64 GB:

| Ontology | Classes | Time | Peak | Answer |
|---|---|---|---|---|
| CL (Cell Ontology) | 21,322 | 4 min | 40 GB | inconsistent |
| ECAO | 7,309 | 14 min | 16 GB | 80,938 subsumptions, 25 unsatisfiable |
| PATO | 8,713 | 29 min | 19 GB | 69,855 subsumptions, 0 unsatisfiable |
| FLOPO | 39,224 | 33 min | 27 GB | 381,439 subsumptions, 0 unsatisfiable |
| AISM | 8,614 | 43 min | 45 GB | 103,881 subsumptions, 72 unsatisfiable |

Checks of these answers: every subsumption that ELK or Whelk find is in KM's
answer. The unsatisfiable classes of ECAO and all but one of AISM are
confirmed by HermiT on small sets of axioms from the file, or by an EL
reasoner. Of the subsumptions that ELK and Whelk do not have, a sample was
checked the same way: PATO 140 of 143 and FLOPO 71 of 73 confirmed. The five
others are three different subsumptions on which HermiT answers "not
entailed" for the small set of axioms; two of them were derived by hand from
that set (the third extends the first by one step), and KM 2.1.3 and 2.1.4
give the same answer on these sets.

Not classified in a 64 GB job: FOVT (runs out of memory), RBO and OVAE (no
end within three hours), OBA, PREFER and ECOCORE (KM stops with exit code 3:
these combine rules and nominals in a way KM does not support).

## Limits

- One thread. The class tests are not yet run in parallel.
- With less than about 102 GiB the time for Uberon more than doubles, and
  some other ontologies of this kind are not classified (see above).
- Model export (`--export-model`) ignores `KM_HT_FREE_DISJUNCT`: a model must
  decide every union.
