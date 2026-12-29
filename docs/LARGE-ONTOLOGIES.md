# Classifying very large ontologies (`km classify --large`)

Some ontologies are too large for KM's default settings: KM runs until the
time limit of the caller or stops with exit code 3, and gives no answer. For
these there is one option, `--large`. It does not change any answer. It lets
KM use more memory and switches on two techniques that pay off only on such
inputs. This page says when to use it, what it costs, and what was checked.

## What "large" means here

Size in megabytes is not the point. KM classifies SNOMED-sized ontologies
without `--large`. The ontologies meant here combine four things:

- several tens of thousands of classes,
- property chains and transitive properties (`part of`, `has part`) that are
  also inverses of each other,
- many disjointness axioms and class unions,
- existential restrictions nearly everywhere.

The example is **Uberon**, the anatomy ontology, in the form with all imports
merged (`uberon.owl`, release 2026-11-05):

| | Uberon 2026-11-05 |
|---|---|
| File in functional syntax | XXXSIZE |
| Classes | 26,739 |
| Logical axioms | 98,186, among them 3 DL-safe rules |
| Property chains | XXXCHAINS |
| Disjointness axioms | XXXDISJ |

For such an input KM first computes everything that follows without case
distinctions (the "saturation"), and then tests the classes that are left one
by one. On Uberon the saturation alone holds 1.8 million nodes, and 21,947
classes are left to test.

## What the default settings do on such an input

XXXDEFAULT

## The command

```sh
km classify --large ontology.owl > answer.json
```

or, the same thing, `KM_LARGE=1 km classify ontology.owl`. All other options
of `km classify` can be added (`--lines`, `--lenient`, `--iris full`, ...).

`--large` is one name for three settings. Each can still be set by hand, and
a value set by hand wins:

| Setting | Default | With `--large` | What it does |
|---|---|---|---|
| `KM_HT_SATURATION_RSS_GB` | 56 % of the memory, at most 38 GiB | 56 % of the memory, no ceiling | memory the saturation may use before KM gives it up |
| `KM_HT_FREE_DISJUNCT` | off | `1` | a class test leaves a union undecided when two of its members are constrained by nothing else on that element |
| `KM_SAT_W6` | off | `3` | the saturation stores the property-chain part of its tables once per distinct set instead of once per node |

"The memory" is the memory KM may use: the memory of the machine, or the
limit of its control group (a Slurm job, a container) when that is less.

Nothing changes without the option. With the option, every answer on our
regression sets is byte for byte the answer without it (see "What was
checked").

## Time and memory

XXXMEASURED

### How much memory to give

XXXMEMORY

### If the memory is too small

XXXTOOSMALL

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
- **Repeated runs.** XXXRUNS
- **The option itself.** XXXREGRESSION

## Other large ontologies

Three more ontologies of the same family (they import large parts of Uberon)
were measured with `--large`, one thread:

XXXOTHERS

## Limits

- One thread. The class tests are not yet run in parallel.
- The measured time depends strongly on the machine: the same build needed
  between 5,600 and 10,300 s for Uberon on nodes of the same processor type.
- Model export (`--export-model`) ignores `KM_HT_FREE_DISJUNCT`: a model must
  decide every union.
