# Anytime classification (`--time-limit`, `--memory-limit`)

KM 2.0 can classify under a fixed wall-clock limit and a memory limit. When
the normal procedure finishes inside the limits, the answer is the normal
answer, marked complete. When a limit is reached first, KM stops every worker
and publishes every entailment it has established so far, marked as possibly
incomplete. Every published row is entailed by the ontology; rows that are
entailed may be missing.

The mode is opt-in. Without either option (or its environment form) `km
classify` runs exactly as before: no new field, no new row, the same bytes.

## Options

| Option | Environment | Meaning |
| --- | --- | --- |
| `--time-limit SECONDS` | `KM_TIME_LIMIT` | wall clock from the start of `km classify`, a number > 0 (fractions allowed) |
| `--memory-limit GB` | `KM_MEMORY_LIMIT` | resident memory of the whole process tree (km and all its workers), in units of 10^9 bytes, a number > 0; Linux only (refused with exit 2 elsewhere) |

Both can be given together; the first limit reached stops the run. The
option wins over the environment variable. A malformed value exits 2.

The limits apply to the class taxonomy (`km classify`, JSON or `--lines`,
also `--json-edges`, `--iris`, `--route`, `--format`, `--lenient`). Refused
with exit 2, because a checked or certified answer is never partial:
`--certified`, `--cbalg-checker`, `--el-front-checker`, `KM_LEAN_CHECKERS`,
`KM_CB_CBALG_CHECKER`, `KM_FINITE_COVER_CHECK=1`, `KM_CLASSIFICATION_CHECK=1`,
`KM_FRONTEND_CHECK=1`. Also refused with exit 2: the extended rows
(`--realize`, `--properties`, `--data-properties`, `--values`, `--different`,
`--top`) and `--export-model`; they have no partial form yet.

## Output contract

### JSON

The usual object gains two fields at the end:

```json
{"consistent": true, "subsumptions": [...], "unsatisfiable": [...], "dropped": 0, "complete": true}
{"consistent": null, "subsumptions": [...], "unsatisfiable": [...], "dropped": 0, "complete": false, "incomplete_reason": "time limit"}
```

- `complete: true`: the answer is the complete one. When the normal procedure
  finished inside the limits with `dropped: 0` and no `approximate` field,
  the object is byte for byte the normal answer with `"complete": true`
  inserted before the closing brace.
- `complete: false`: the answer may miss entailments. `incomplete_reason`
  says why:
  - `time limit`, `memory limit`: a limit was reached first;
  - `the complete procedure's answer drops N axioms`, `the complete
    procedure's answer is approximate: ...`: the normal procedure finished,
    but its answer leaves part of the input out (`dropped > 0`, or a forced
    route with `KM_ALLOW_APPROXIMATE=1`). The object is then the normal
    answer with `"complete": false, "incomplete_reason": "..."` inserted
    before the closing brace;
  - `complete procedure failed ...`, `... crashed ...`, `... was killed ...`:
    the normal procedure ended without an answer (see "Exit code and stderr").
- `consistent` in a partial answer is `false` only when an inconsistency was
  established, `true` only when a model of the whole ontology was found (see
  "Consistency" below), and `null` otherwise ("not yet known"). A consistent
  subset of the axioms says nothing about the whole ontology, so the lower
  bounds never give `true`.
- When a partial run proves the ontology inconsistent, the answer is known in
  full: `consistent: false`, no subsumptions, every class unsatisfiable,
  `complete: true`.
- `dropped` in a partial answer counts the source axioms the frontend does
  not represent (as in the normal answer); it does not count missing rows.

### Lines (`--lines`)

```
CONSISTENT 1            CONSISTENT ?
DROPPED 0               DROPPED 0
COMPLETE                INCOMPLETE<TAB>time limit
SUB ...                 SUB ...
UNSAT ...               UNSAT ...
```

The third row is `COMPLETE` or `INCOMPLETE<TAB>reason`, with the reasons of
the JSON form (an `APPROXIMATE` row of the normal answer follows it). `CONSISTENT ?` means consistency is not yet established;
`CONSISTENT 0` and `CONSISTENT 1` are always established.

### What a partial row means

A partial `SUB C D` row means "the ontology entails C ⊑ D", nothing more. In
particular a class with `SUB` rows may later turn out to be unsatisfiable (the
normal answer lists an unsatisfiable class under `unsatisfiable` only, with no
rows of its own). An `UNSAT C` row means the ontology entails C ⊑ ⊥. A
missing row means nothing.

### Exit code and stderr

A partial answer exits 0, like a complete one, and writes one line on stderr
that starts `km classify: time limit reached after ... s; the answer may be
incomplete`, with the row counts and the sources that contributed. A complete
answer marked incomplete (drops, approximate) adds the line `km classify: the
answer is marked incomplete: ...`.

How the exit of the normal procedure (the child) is treated; its stderr is
always passed through as it is written:

| Child ends with | Meaning | Published |
| --- | --- | --- |
| exit 0 | an answer | that answer, marked as above |
| exit 2 | invalid input or options (parse error, OWL 2 DL violation) | nothing; exit 2 and the child's stdout |
| exit 3 | input outside the supported fragment, or a forced route that would drop part of it | nothing; exit 3 and the child's stdout |
| exit 124 | a worker reached its own time limit | the partial answer, reason `complete procedure failed: a worker reached its own time limit (exit 124)` |
| exit 101 | a panic (debug builds) | the partial answer, reason `complete procedure crashed (panic, exit 101)` |
| signal 6 | an abort (a panic in a release build, which aborts) | the partial answer, reason `complete procedure crashed (signal 6, abort)` |
| signal 9 | killed from outside (on Linux often the out-of-memory killer) | the partial answer, reason `complete procedure was killed (signal 9)` |
| another signal | a crash | the partial answer, reason `complete procedure crashed (signal N)` |
| another exit code (1: a worker or input/output error) | a failure | the partial answer, reason `complete procedure failed (exit N)` |

For every failure row the exit status stays 0 and the stderr line starts `km
classify: the complete procedure crashed (...) after ... s; published the
partial answer instead`, so that a caller can tell a crash from a limit. The
partial answer is as sound after a crash as after a limit: it is built from
the supervisor's own lower bounds and from snapshots written before the
crash, which are complete files or ignored.

### Timing

The supervisor stops the workers before the limit, leaving 10% of it (at
least 0.05 s, at most 0.5 s), or 1.5 times the measured cost of writing the
prepared answer if that is more, to kill the process tree, merge the engine
results and write the answer. The lower bounds are mapped to output names and
sorted in the background as soon as they exist, so at the deadline only the
engine rows remain to be merged; that merge is skipped when it would not fit
(the answer is then the prepared lower bound). On very large answers the
process can take longer to exit than to write its answer (the kernel
releases its memory after stdout is complete).

## How it works

`km classify` with a limit is a supervisor around the normal run:

1. It starts the unchanged `km classify` (without the limit options) as a
   child process, with its stdout in a file. On unix the child runs in a
   process group of its own, which its workers inherit; SIGINT, SIGTERM and
   SIGHUP of the supervisor kill that group before the supervisor exits. On
   Linux the child also dies with the supervisor (`PR_SET_PDEATHSIG`), and the
   supervisor is a child subreaper, so every worker stays in its process tree
   even if it leaves the group. On Windows the child is put in a job object
   that is killed with the supervisor (`KILL_ON_JOB_CLOSE`).
2. Beside it, in its own threads, it computes the sound lower bounds below.
3. If the child exits 0 inside the limits, its answer is published, marked
   complete.
4. When a limit is reached, the supervisor kills the child's process group
   (unix) or job (Windows), kills the child itself, and on Linux SIGKILLs
   every remaining process in its tree (repeatedly until none is left, then
   reaps them). It then adds the engine rows
   that the prepared lower bound lacks (each with the prepared superclasses
   of its new superclass), maps them to the output names exactly as the
   normal answer is mapped, merges and writes the answer.

The memory limit is checked every 50 ms by summing the resident set of the
supervisor and all its descendants (`/proc`).

## Sources of partial results

Every source is sound by monotonicity of entailment: whatever follows from a
subset of the clauses of the ontology follows from the ontology, and this
holds for subsumptions, for unsatisfiable classes and for inconsistency. The
clause set is that of KM's frontend under the route of the run (`--route` or
`KM_ROUTE`, else automatic), after the same source rewrites the
classification applies first (lenient input, builtin IRI aliases); it is a
conservative extension of the ontology (fresh names are filtered from the
output). A clause stream that is stronger than the ontology (the one-sorted
data-successor stream) is never used. `KM_ANYTIME_STAGES` (default `ABCT`)
selects the stages, for measurement.

- **Stage A, told subsumptions.** The clauses `A(x) → B(x)`, `A(x) → ⊥` and
  `→ B(x)` (read as ⊤ ⊑ B), reflexive-transitively closed. Available as soon
  as the frontend has parsed the ontology (milliseconds on small inputs).
  (`orchestrate::anytime::told_closure`)
- **Stage B, the EL part.** The clauses inside the EL normal forms (the same
  recogniser the EL engine uses) are saturated by the EL completion engine;
  the other clauses are left out (repeated until the remainder is entirely
  EL). A subsumption, an unsatisfiable class or an inconsistency found there
  holds for the whole ontology. (`anytime::el_subset`,
  `elcomplete::el_residual_indices`)
- **Stage C, the running CB engine.** The consequence-based engine of the
  child writes the subsumptions its root contexts have derived so far (units
  `⊤ → B(x)` in the root context of `A`; every derived clause is a
  consequence, at any moment), between rounds of its message fixpoint and
  after each seeded query. (`anytime::CbSnapshotter`,
  `anytime::engine_progress`, `Reasoner::enable_anytime_snapshots`)
- **Stage T, the running Konclude-port tableau.** The tableau classifier
  (`konclude_ht::bridge`, also in the HT-first phase of the automatic race)
  writes what it has committed: the rows of its result under construction
  (source closure, certified saturation labels, authoritative model
  read-offs, the pairs of a subject once every probe of that subject has
  answered, unsatisfiability verdicts; the final answer is exactly these rows
  closed and filtered) and the trusted subsumer sets of its KPSet items. An
  entry joins a trusted set only as an entailed fact: a certified saturation
  label or a source-closure pair, a root label of a completion model that
  depends on no nondeterministic branch (extracted below the deterministic
  branch tag, and not through a nondeterministic merge), a confirmed pair
  test, or the transitive propagation of these; the classifier itself answers
  pairs from these sets without a probe. Possible or untested subsumers,
  pseudo-model data and anything else read from a model are never written.
  (`anytime::TableauHarvest`, the hooks in
  `bridged_classify_opts_with_trigger_absorption_inner`)

Snapshots are written at most every 200 ms and at most about a tenth of the
writer's time, to a temporary file renamed over the previous one (atomic):
the supervisor reads the previous or the new complete file, and a file that
does not parse whole is ignored. Snapshots of an engine that has refuted the
ontology are not written; inconsistency is published only from stage B or
the complete answer.

### The supervisor's own clause stream

Stages A and B read the supervisor's clause stream, and every snapshot is
judged against it, so it must never be stronger than the ontology (as the
normal procedure reads it, under the same options). It is built by
`anytime::frontend` with the same function the classification uses
(`frontend::ofn_to_clauses_for_classifier`), after the same input
preparation. Every way it could be stronger, and why it is not:

| Possible source | Why it cannot make the stream stronger |
| --- | --- |
| One-sorted data-successor stream (data values read as objects) | Excluded: `meta.one_sorted_data_successors` makes the bounds unavailable and poisons all snapshots. |
| A forced route (`--route`, `KM_ROUTE`) | The route only sets the frontend options of its bundle: absorption (an equivalent rewrite with fresh definer names, which the output filters), the HT side-data switches, nominal clausification. Every drop or approximation a route makes weakens the input (`km routes --help`): dropped ABox assertions, rules and keys are left out, and a nominal outside nominal clausification becomes a proxy class whose clauses hold for the nominal itself (`frontend::preprocess::nominal_clauses`; the singleton clauses are omitted), so every model of the ontology is a model of the stream. Drops and approximations also bar any consistency claim (`consistency_claimable`). |
| Lenient rewrites (`--lenient`) | The normal procedure classifies the rewritten text, so the rewritten ontology is the one the answer is about; the supervisor applies the same `lenient::rewrite_source` to the same bytes. |
| Builtin alias canonicalisation | `builtin_aliases::canonicalize` only respells the six OWL constants and mixed spellings of one entity; the meaning is unchanged, and the classification applies it too. |
| `KM_*` variables inherited from the caller | The child and its workers inherit the same environment, and the supervisor removes the worker-only variables as the child does (`routing::strip_worker_only_environment`) and applies the same release defaults. Beyond that, fail-closed: a `KM_*` variable outside a short list (route, input reading, output form, resources, timing, this mode) disables the lower bounds and every snapshot (`anytime::TOLERATED_ENV`); the answer is then empty unless the normal procedure finishes. A release default set to its own value is tolerated. |
| Nominal proxies | Weaker, as above; nominals also bar consistency claims. |
| Uncarried data assertions | Left out of the stream, so it is weaker; counted in `meta.uncarried_data_assertions`, which bars consistency claims. |
| `--unknown-datatypes=free` | The option chooses how the normal procedure reads unknown datatypes (as free datatypes); the supervisor reads them the same way, so the stream matches the ontology the answer is about. Any datatype or data role bars consistency claims. |
| Snapshots of rewritten inputs (ABox quotients, `KM_DISJOINT_UNION` splits) | Not part of the stream: such an input has clauses the stream lacks, so its snapshots are rejected (below). |

### Which snapshots are used (fail-closed)

A snapshot is used only when its input is shown to be part of the ontology's
clause set; nothing has to opt out:

1. Every writer registers the input it classifies before it writes: one hash
   per clause, and, for a writer that reads them (the tableau), one hash of
   the side data (role box, cardinality and definer records, source axioms,
   typed ABox, rules, data roles). Each snapshot names its registered input.
   The CB engines register in `cli::run_engine` and `try_inproc_engine`; the
   tableau only where a conversion site opts in by setting
   `TInput::anytime_input` (the HT race worker in `race::prepare_ht_with_input`
   and the in-process bridge in `race::run_ht_bridge_in_process`). Every other
   tableau conversion writes nothing.
2. The supervisor fingerprints its own clause set the same way and uses a
   snapshot only when every clause hash of its input is among its own and the
   side data are equal. A snapshot without a registered input, with an
   unknown input, or with an input that has one clause the ontology's stream
   lacks (an ABox quotient, a one-sorted stream, a rewritten or augmented
   clause set, the stream of another route) is ignored and counted on the
   stderr line. Unit tests: `a_snapshot_is_used_only_with_a_matching_input`.
3. The poison marker of the routes known to saturate a stronger clause set
   (the ABox quotients, the one-sorted stream) is kept as a second guard: it
   disables all snapshots of the run.

A CB engine that classifies a part of the clause set (a module, a
component) is used like any other: a subset is sound.

### Consistency

`consistent: true` in a partial answer needs all of:

- a tableau snapshot whose registered input equals the ontology's clause set
  and side data (not a subset),
- a conversion that carries all of it (`TInput::anytime_faithful`: no ABox,
  no projection of the clause view, no proxy certificate, no dropped role
  box; in the classifier also no native nominals, no dropped or fenced
  clause),
- a class shown satisfiable by an explicit model of the classifier: a
  subject read-off (`bridged_classify_subject_with_root`) that ended in a
  clash-free, unpoisoned completion, recognised by its result shape (every
  clash and every early signal is reported as the full index range with
  `authoritative`, so any other shape comes from the last return, after
  `run_completion_on` succeeded; the rare deterministic model subsumed by
  every name is left out); a `bridged_unsat` probe of the subject alone that
  reached a clash-free fixpoint; or a sufficient saturation node (which
  proves satisfiability), not counted when the diagnostic
  `KM_HT_TRUST_INSUFFICIENT` lets insufficient nodes through. A subject
  whose satisfiability KPSet only derived, or that was answered without a
  job, is not a witness,
- and an ontology whose clause stream is exact for satisfiability: nothing
  dropped, approximated or uncarried by the frontend, no individual, ABox
  axiom, nominal, data value, datatype or rule.

The CB engine knows consistency only at its fixpoint, when the normal answer
is published anyway, so it never claims it.

### Not harvested

- The child's own EL engine: its answer is all or nothing, and stage B
  saturates the same EL clauses in the supervisor (on EL inputs usually
  faster than the child, which also parses and routes).
- Finished sub-results of multi-part routes that the orchestrator combines
  (module and component splits, residue routes): the combination steps are
  route-specific and some post-filter or certify the parts, so each would
  need its own review. Their CB engines are harvested when their input is a
  subset of the ontology's clause set (above).
- The saturation phase of the tableau as it runs (its verdicts are certified
  only at its end; a run whose time goes into saturation gives nothing before
  it ends), KM's own hypertableau and the label-caching tableau.

## Limits of the feature

- A partial answer may miss any entailment, including all of them (for
  example when the limit is reached before the frontend has parsed the
  ontology: the answer is then empty, with `consistent: null`).
- Memory is measured, not reserved: the run is stopped once the tree is seen
  above the limit, so the peak can exceed the limit by what is allocated
  within one 50 ms interval.
- The lower bounds run in the supervisor next to the normal procedure, so
  they cost extra CPU and memory (one more frontend parse, one EL saturation
  of the EL part, and the clause fingerprints of every registered input).
- If the supervisor's frontend rejects the input, no stage contributes.
- The memory limit is Linux only (it reads `/proc`); elsewhere
  `--memory-limit` and `KM_MEMORY_LIMIT` are refused with exit 2.
- On macOS a worker that leaves the child's process group, and every process
  of the run after a SIGKILL of the supervisor itself (which cannot be
  caught), may survive. On Windows a process the child starts in the moment
  between its start and its assignment to the job may survive; km starts
  workers only after reading the ontology, so this is not expected to
  happen. Neither case has been run: the macOS and Windows code is only
  compile-checked.
- A partial answer is not closed under all consequences of its own rows
  across sources (an engine row is extended by one step of the prepared
  rows only); every row is still entailed.

## Diagnostics

- `KM_ANYTIME_DEBUG=1`: phase times of the supervisor on stderr.
- `KM_ANYTIME_STAGES`: the stages that contribute (default `ABCT`; for
  example `A`, `AB` or `CT`), to measure what each stage recovers. Without
  `A` the told closure is left out as well, so `CT` publishes engine
  snapshots alone.
- `KM_ANYTIME_TEST_STOP_AFTER=N` (internal, for the fuzz tests only): every
  snapshot writer writes at every opportunity; the writes are counted in the
  snapshot directory, the N-th write leaves a marker and its writer stops
  there, a writer past N stops without writing, and the supervisor stops at
  the marker instead of at the time limit (a time limit must still be given)
  and waits for its lower bounds before it publishes. The published answer
  then holds exactly the first N snapshot writes.
- `tools/anytime_fuzz/`: random small ontologies (`gen.py`: disjunction,
  negation, inverse roles, number restrictions, role hierarchies; TBox only,
  with an ABox, or with nominals) and the driver (`fuzz.py`) that runs forced
  CB routes, the tableau route and the automatic route stopped after the
  N-th snapshot write, with the stage sets `ABCT` and `CT`, and checks every
  partial row and every `consistent: true` against the unlimited answer.
