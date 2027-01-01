# Classifying very large ontologies such as Uberon

Since 2.1.5 `km classify` classifies Uberon with no option:

```sh
km classify uberon.owl > answer.json
```

KM starts with its usual settings. When it sees that they will not do on this
input, it says so in one line on standard error and starts again with a
method made for such inputs. No answer changes by this: on every ontology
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

| Memory of the job | Time | Peak |
|---|---|---|
| 64 GB | 44 min | 52 GB |
| 128 GB | 42 min | 52 GB |
| 200 GB | 41 min | 52 GB |

The answer is the same in all rows, byte for byte. More memory does not make
it faster; the differences are differences between machines.

So: **a machine or job with 64 GB is enough, and Uberon takes about 45
minutes.** Of that time about 3 minutes are the first attempt with the usual
settings, 8 minutes a first pass over all classes, 22 minutes the structures
that show what does NOT follow, with their checks, and 8 minutes the last 380
classes, which need case distinctions.

KM reads the memory it may use from the machine, or from the limit of its
control group (a Slurm job, a container) when that is less. Nothing has to be
configured.

A tool that adds up the resident memory of all KM processes shows more than
the 52 GB (64 GiB and more): for part of the run a second process shares most
of its memory with the first, and such a sum counts the shared part twice.

## What KM does, and what it prints

All lines go to standard error and begin with `km:`. The answer on standard
output is not affected.

1. KM starts as for every ontology. It first computes everything that follows
   without case distinctions (the "first phase"). This phase may use 56 % of
   the memory, at most 38 GiB.
2. On Uberon the first phase reaches that ceiling after about 3 minutes. KM
   prints

   ```
   km: the default settings reached their memory ceiling (35.8 GiB); starting again with the method for very large ontologies (docs/LARGE-ONTOLOGIES.md)
   ```

   and starts again from the file. The other occasion is a class test of the
   first round that ends without a result under the usual settings (as a
   rule: its 30 s budget ran out).
3. The second start uses the **method for very large ontologies**
   ([HORN-CONTEXTS.md](HORN-CONTEXTS.md) has the argument). It computes what
   follows for each class in a compact form. For everything it reports as NOT
   following (a class is satisfiable, a class is not below another) it writes
   down a structure in which this is visibly so, and a separate checker, which
   reads only the ontology file and that structure, confirms that the
   structure satisfies every axiom. An answer that fails this check is never
   printed. The method has no time limit of its own; it stops when it is done
   or when it would use more than 80 % of the memory.
4. The method does not take every ontology: not one with nominals,
   `ObjectHasValue`, data property axioms or `DifferentIndividuals`. KM sees
   most of this in the file before it starts again and then does not use the
   method at all. If the method starts and ends without a complete checked
   answer, KM prints

   ```
   km: that method gave no answer (...); going on with the ordinary route
   ```

   In both cases KM goes on as before this method existed: with the **large
   settings** (next section) when the memory allows them, and otherwise class
   by class without the first phase, with these lines:

   ```
   km: the default settings reached their memory ceiling (38.0 GiB); starting again with the settings for large ontologies (memory ceiling of the first phase 112.0 GiB; docs/LARGE-ONTOLOGIES.md)
   km: this ontology is too large for the first phase of the classification on this machine: it stopped at its memory ceiling of 35.8 GiB. With about 102 GiB of memory or more KM classifies such an ontology much faster; this machine or job has 64 GiB. Continuing without the result of that phase, which may take many times longer or not finish (docs/LARGE-ONTOLOGIES.md)
   km: the default settings gave up on a class test; starting again with the settings for large ontologies (memory ceiling of the first phase 35.8 GiB; docs/LARGE-ONTOLOGIES.md)
   ```

A line can appear more than once, because KM runs several worker processes.

None of this happens on an ontology that the usual settings classify without
trouble: on the 201 ontologies of our two regression sets no first phase
reached the ceiling and no class test ran into its budget.

All of this is for a plain classification. With `--realize`, `--properties`,
`--export-model` or `--route` KM does not start again with the method.

## The settings, and how to set them by hand

"The large settings" are three settings of the ordinary route. Each can be
set by hand, and a value set by hand always wins:

| Setting | Usual | Large | What it does |
|---|---|---|---|
| `KM_HT_SATURATION_RSS_GB` | 56 % of the memory, at most 38 GiB | 56 % of the memory, no upper bound | memory the first phase may use before KM gives it up |
| `KM_HT_FREE_DISJUNCT` | off | `1` | a class test leaves a union undecided when two of its members are constrained by nothing else on that element |
| `KM_SAT_W6` | off | `3` | the first phase stores the property-chain part of its tables once per distinct set instead of once per node |

With the large settings alone, without the method, Uberon takes 2 h 32 min
and 100 GB in a job with 128 GB, and 6 h 48 min in a job with 64 GB.

To choose yourself instead of letting KM decide:

- `KM_HORN_CONTEXTS=1 km classify ontology.owl` tries the method first,
  without the first attempt (about 3 minutes less on Uberon).
  `KM_HORN_CONTEXTS=0` never uses the method.
- `km classify --large ontology.owl` (or `KM_LARGE=1`) uses the large
  settings from the start and not the method.
- `KM_LARGE=0 km classify ontology.owl` never switches to the large settings.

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

- **Two routes, one answer.** The method and the ordinary route with the
  large settings give the same answer for Uberon, byte for byte.
- **What does not follow, in every run.** Every statement of the kind "this
  class is satisfiable" or "this class is not below that one" rests on a
  structure that the separate checker accepted.
- **Most subsumptions a second time, in every run.** KM classifies the part
  of the ontology that an EL reasoner would read a second time with its
  ordinary route, in a process of its own (14 s for Uberon). Every
  subsumption of that answer has to be in the method's answer, or the
  method's answer is thrown away. For Uberon 326,384 of the 329,803
  subsumptions (all, not only the direct ones) are confirmed this way. The
  unsatisfiable classes are not: they need inverse properties.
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
- **Repeated runs.** Twelve runs of the plain command on Uberon, on five builds of 2.1.5 and in jobs with 64, 128 and 200 GB, gave the same answer byte for byte (41 to 47 minutes).
- **Other ontologies.** On the 158 and 43 ontologies of the regression sets
  and on a test bed of 4,492 small ontologies with known answers, every
  answer is the same as with KM 2.1.4. The same holds when the large
  settings are forced from the start, and when KM is made to start again
  with the method after every first phase.

## Other large ontologies

Ontologies of the same family (they import large parts of Uberon) that
KM 2.1.4 does not classify within three hours. Plain `km classify`, one
thread, a job with 64 GB:

| Ontology | Classes | Time | Peak | Answer |
|---|---|---|---|---|
| CL (Cell Ontology) | 21,322 | 4 min | 40 GB | inconsistent |
| ECAO | 7,309 | 15 min | 17 GB | 80,938 subsumptions, 25 unsatisfiable |
| PATO | 8,713 | 16 min | 16 GB | 69,855 subsumptions, 0 unsatisfiable |
| AISM | 8,614 | 29 min | 42 GB | 103,881 subsumptions, 72 unsatisfiable |
| FLOPO | 39,224 | 32 min | 27 GB | 381,439 subsumptions, 0 unsatisfiable |

AISM and PATO are answered by the method for very large ontologies (KM
starts again as for Uberon), the others by the ordinary route. With the large
settings alone AISM took 43 minutes and PATO 29, with the same answers.
Checks of these answers: every subsumption that ELK or Whelk find is in KM's
answer. The unsatisfiable classes of ECAO and all but one of AISM are
confirmed by HermiT on small sets of axioms from the file, or by an EL
reasoner. Of the subsumptions that ELK and Whelk do not have, a sample was
checked the same way: PATO 140 of 143 and FLOPO 71 of 73 confirmed. The five
others are three different subsumptions on which HermiT answers "not
entailed" for the small set of axioms; two of them were derived by hand from
that set (the third extends the first by one step), and KM 2.1.3 and 2.1.4
give the same answer on these sets.

Not classified in a 64 GB job: FOVT (runs out of memory after two hours),
RBO and OVAE (no end within three hours), OBA, PREFER and ECOCORE (KM stops
with exit code 3: these combine rules and nominals in a way KM does not
support). On OBA and FOVT KM starts again with the method, the method ends
without a complete answer after one to two hours, and KM goes on the older
way; these two had no answer before either.

## Linux, macOS and Windows

`km classify` does the same on all three: it starts with its usual settings
and starts again with the method when they will not do. Two steps are done
differently, because the systems offer different means.

| | Linux | macOS | Windows |
|---|---|---|---|
| Starting again | the process replaces itself | the process replaces itself | a waiting process starts a second one |
| A trial model | in a copy of the process | in a copy of the process | in place, the proved state kept in a file |
| Memory it may use | physical memory or control group | physical memory | physical memory or job limit |

*Starting again.* Linux and macOS replace the running program by a new one
in the same process. Windows cannot do that. There the `km classify` you
start only starts a second `km` and waits for it; when that one says that
it hands over, the waiting process starts a third and stops the second
with its workers. Input, output and exit code pass through, so a caller sees one
program. This costs one more process start for every plain `km classify`
on Windows. If the third cannot be started (the program file was moved or
replaced during the run), the second goes on with the usual settings, as
2.1.5 did.

The second process never waits without end for the first. If nobody takes
its hand-over within 20 seconds, it takes the hand-over back and goes on
with the usual settings (`km: nobody took the classification over; going on
with the usual settings`). That happens when the waiting process was killed,
or when a caller set KM's internal hand-over variable by hand; the cost is
those 20 seconds, the answer is the usual one. One case ends without an
answer: the waiting process took the hand-over and then neither started the
third process nor said that it could not, for ten more minutes (it was
stopped or suspended at that moment). Then the second ends with exit code 1
and no answer (`km: the waiting process did not go on with the
classification`), because by then a third process may be answering and two
answers must not be printed.

*A trial model.* The method tries models on what it has proved so far, and a
trial changes that state beyond repair. On Linux and macOS a trial runs in a
copy of the process that the system makes for free (`fork`), and the copy
is thrown away. Windows has no such copy. There KM writes the proved state
to a file in its temporary directory before a series of trials, runs each
trial in place, and reads the state back afterwards, also after a trial that
a limit stopped. What is read back is the state that was written, value for
value.

*The state file.* While a trial runs, that file is the only copy of what KM
has proved, so KM does not take its content on trust. When it writes the
file, it keeps in memory the length and a keyed check sum of every megabyte,
with a random key made for that one file; neither is written anywhere. When
it reads the file back, every megabyte is compared with its sum before
anything in it is used. If a single bit differs, or the file is shorter,
longer or another file, the method ends without an answer and KM goes on
the older way; the chance that a changed megabyte passes is 1 in 2^64. The
file is made new each time under a name with a random part, for this user
only. On Windows no other program can open it while KM uses it, and Windows
deletes it when the KM process ends, also when that process is killed. (On
Linux and macOS, where the file exists only with `KM_HC_TRIAL=file`, it has
no name at all after it is made.)

The file is in a directory `km-run-...` that every run makes for itself in
the temporary directory of the system: `%TMP%` (then `%TEMP%`) on Windows,
`$TMPDIR` (then `/tmp`) on Linux and macOS. To put it elsewhere, set that
variable for the `km` command to a directory on a local disk with enough
room. A run removes its directory when it ends. A run that is killed cannot;
the next `km classify` removes what killed runs left there. On Windows it
can tell a dead run from a living one because a living run keeps a file in
its directory open so that nobody can remove it.

What this costs was measured on Linux, where `KM_HC_TRIAL=file` selects the
Windows way (Uberon 2026-11-05, 64 GB job, one thread, both runs on the same
machine at the same time):

| | time | memory of the processes, peak | file |
|---|---|---|---|
| trials in copies (Linux, macOS) | 44 min (2,611 s) | 51 GB | none |
| trials in place (Windows) | 48 min (2,852 s) | 39 GB | 16.6 GB in the temporary directory |

The answer is the same, byte for byte. The Windows way is a tenth slower
and holds less memory: a copy of the process shares its memory with the
original only until one of them writes to it, and a trial writes to much of
it, while a trial in place has the state once. The 39 GB are the peak of the
first attempt with the usual settings; the method itself stayed below 35 GB.
The file comes on top as disk space, and the system may also keep it in its
file cache (the job counted 62 GB with that cache, which the system gives
back when memory is needed). The state is written six times and
read back twelve times (42 s and 37 s each for the largest; the check sums
are about 40 s of the run). So plan for a
temporary directory with 20 GB free on Windows, on a disk and not in memory.
If the file cannot be written or read in full, the method gives no answer
and KM goes on the older way, as after any other failure of the method.

Not measured: Uberon on Windows or macOS hardware. The Windows figures above
are from the Windows way run on Linux; a Windows machine has another memory
allocator and another file system, so its times will differ. On macOS only
the reading of the memory differs from Linux.

## Limits

- **Measured on Linux only.** Since 2.1.7 the method runs on Linux, macOS
  and Windows (section above), but every time and memory figure on this page
  is from Linux: Uberon was timed on Linux, once the Linux way and once with
  the Windows ways switched on. On macOS and Windows the tests of the method
  run on small and medium ontologies in our build workflow; Uberon itself was
  not run on real hardware there.
- **Windows: room in the temporary directory.** The state file is as large
  as what KM has proved (16.6 GB for Uberon) and lies in `%TMP%`. Point
  `%TMP%` at a local disk with that much room; on a disk that is full, or on
  a network share that loses the file, the method gives no answer and KM
  goes on the older way.
- **Windows: memory limit of an outer job.** KM passes a memory limit of
  the job it runs in (a container, a build runner) on to the jobs it makes
  for its child processes. This code is compiled and type-checked for
  Windows but was not run inside such a job.
- **Windows: 20 seconds and one case without an answer.** A hand-over that
  nobody takes costs 20 seconds before KM goes on with the usual settings.
  If the waiting process is stopped just after it took the hand-over and
  does nothing for ten minutes, KM ends with exit code 1 and no answer
  (never with a partial one); run the command again.
- One thread. Neither the method nor the class tests of the ordinary route
  run in parallel yet.
- The first attempt (about 3 minutes for Uberon) is lost time. KM does not
  try to guess earlier: ontologies that the usual settings classify well use
  as much memory in total (up to 50 GiB in our benchmark sets) as those they
  cannot do.
- The method does not take ontologies with nominals, `ObjectHasValue`, data
  property axioms or `DifferentIndividuals`. Those go the older way, and
  below about 102 GiB that way is slow or does not finish (see above).
- Model export (`--export-model`) ignores `KM_HT_FREE_DISJUNCT`: a model must
  decide every union.
