# Classifying very large ontologies

Some ontologies are too large for the settings KM starts with. Up to release
2.1.4 KM then ran until the time limit of the caller or stopped with exit code
3, and gave no answer. Since 2.1.5 plain `km classify` notices this by itself
and starts again with a method made for such inputs. No option is needed, and
no answer changes. This page says what happens, what it costs, and what was
checked.

## What "large" means here

Size in megabytes is not the point. KM classifies SNOMED-sized ontologies with
its first settings. The ontologies meant here combine four things:

- several tens of thousands of classes,
- property chains and transitive properties (`part of`, `has part`) that are
  also inverses of each other,
- many disjointness axioms and class unions,
- existential restrictions nearly everywhere.

The example is **Uberon**, the anatomy ontology, in the form with all imports
merged (`uberon.owl`, release 2026-11-05): 26,739 classes and 98,186 logical
axioms, among them 3 DL-safe rules.

## What `km classify` does on such an input

```sh
km classify uberon.owl > answer.json
```

1. KM starts as for every ontology. It first computes everything that follows
   without case distinctions (the "saturation"). This phase may use 56 % of
   the memory KM has, at most 38 GiB.
2. On Uberon the saturation reaches that ceiling after about 190 s. (The other
   sign is a class test that ends without a result under the first settings.)
   KM prints

       km: the default settings reached their memory ceiling (35.8 GiB); starting again with the method for very large ontologies (docs/LARGE-ONTOLOGIES.md)

   and starts again from the file.
3. The second start uses the **method for very large ontologies**
   (docs/HORN-CONTEXTS.md has the argument). In short: it computes what follows
   for each class in a compact form, and for everything it reports as NOT
   following (a class is satisfiable, a class is not below another) it writes
   down a structure in which this is visibly so. A separate checker, which
   reads only the ontology file and that structure, confirms that the
   structure satisfies every axiom. An answer that fails the check is never
   printed.
4. If the method cannot take the ontology (it has no support for nominals,
   `ObjectHasValue`, data properties with ranges, or `DifferentIndividuals`), or if it
   ends without a complete checked answer, KM prints one line saying so and
   goes on with its ordinary route and the **large settings** (below), as
   release candidates before this one did. The method has no time limit of its
   own; it stops when it is done or when it would use more than 80 % of the
   memory.

"The memory" is the memory KM may use: the memory of the machine, or the limit
of its control group (a Slurm job, a container) when that is less.

This happens only for a plain classification. With `--realize`,
`--properties`, `--export-model`, `--route`, or when the caller sets the
saturation settings by hand, KM does what it did before. `KM_HORN_CONTEXTS=0`
switches the method off; `KM_HORN_CONTEXTS=1` tries it first on every input.

## Time and memory

Measured on Ibex (Intel Xeon Gold 6248), one thread (`KM_THREADS=1`), plain
`km classify --lenient --unknown-datatypes=free`, time from start to the
complete answer, memory as the peak of the whole Slurm job:

@@TABLE@@

Release 2.1.4 gave no answer for Uberon in 92 minutes with 200 GB. The large
settings alone (the route KM falls back to) need 9,565 s and 155 GB for it.

### How much memory to give

Uberon needs 52 GB. A 64 GB machine or job is enough; more memory does not
make it faster. Of the time, about 190 s are the first attempt, about 450 s the
first pass of the method over all classes, about 1,450 s the structures and
their checks for 26,000 classes, and about 450 s the last 380 classes, which
need case distinctions.

### If the memory is too small

The method stops when it would pass 80 % of the memory and KM goes on with the
ordinary route, which on an input of this kind will most likely not finish
either. KM then ends with exit code 3 and no answer, as before; it never
prints a partial answer as a complete one.

## The large settings (`km classify --large`)

`--large` (or `KM_LARGE=1`) is the older way and is still there. It keeps the
ordinary route and gives it more room. It is what KM falls back to in step 4.
It is one name for three settings; each can still be set by hand, and a value
set by hand wins:

| Setting | Default | With `--large` | What it does |
|---|---|---|---|
| `KM_HT_SATURATION_RSS_GB` | 56 % of the memory, at most 38 GiB | 56 % of the memory, no ceiling | memory the saturation may use before KM gives it up |
| `KM_HT_FREE_DISJUNCT` | off | `1` | a class test leaves a union undecided when two of its members are constrained by nothing else on that element |
| `KM_SAT_W6` | off | `3` | the saturation stores the property-chain part of its tables once per distinct set instead of once per node |

With `--large` given by the caller the method for very large ontologies is not
tried.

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

- **The same answer on two routes.** The method and the ordinary route with
  the large settings give byte for byte the same answer for Uberon and for
  AISM.
- **Everything reported as not following** is backed by a structure that the
  separate checker accepted, in every run.
- **Subsumptions, in every run.** KM classifies the EL part of the ontology
  (the axioms ELK would read) a second time with its ordinary route, in a
  process of its own, which takes 14 s for Uberon. Every subsumption of that
  answer has to be in the method's answer, or the method's answer is thrown
  away. For Uberon 326,384 of the 329,803 subsumptions (all, not only the
  direct ones) are confirmed this way.
- **Unsatisfiable classes.** They need inverse properties, so the EL part
  confirms none of them. For each of the 495 classes there is a small set of
  axioms, taken unchanged from the file, on which HermiT confirms that the
  class is unsatisfiable (done once for this release of Uberon, not in every
  run).
- **Subsumptions beyond the EL part.** Every subsumption that ELK or Whelk
  find is in KM's answer. KM has 1,326 more direct ones. They follow from 23
  of them, and 22 of these 23 are confirmed by HermiT, by Openllet or by a
  proof by hand on a small set of axioms.
- **One subsumption is not confirmed:** `UBERON_0008596` below
  `UBERON_0018544`. The search for a small set of axioms that proves it ended
  without a result. KM's answer contains it; nothing contradicts it.
- **Nothing else changes.** @@REGRESSION@@

## Limits

- One thread. Neither the method nor the class tests of the ordinary route
  run in parallel yet.
- The first attempt (about 190 s for Uberon) is lost time. KM does not try to
  guess earlier: ontologies that the first settings classify well use as much
  memory in total (up to 50 GiB in our benchmark sets) as those they cannot do.
- The measured time depends on the machine: the same build needed between
  2,440 and 2,741 s for Uberon on nodes of the same processor type.
- The method does not take ontologies with nominals, `ObjectHasValue`, data
  property ranges or `DifferentIndividuals`; those go the older way.
- Model export (`--export-model`) ignores `KM_HT_FREE_DISJUNCT`: a model must
  decide every union.
