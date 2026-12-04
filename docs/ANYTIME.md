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
| `--memory-limit GB` | `KM_MEMORY_LIMIT` | resident memory of the whole process tree (km and all its workers), in units of 10^9 bytes, a number > 0 |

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
  finished inside the limits, the object is byte for byte the normal answer
  with `"complete": true` inserted before the closing brace. Its own fields
  keep their meaning: `dropped > 0` or `approximate` still say that the
  normal answer itself leaves part of the input out; `complete` only says
  that no limit cut the procedure short.
- `complete: false`: a limit was reached first. `incomplete_reason` is
  `time limit`, `memory limit`, or `complete procedure failed (exit N)` (the
  normal procedure exited with an error other than 2 inside the limits; its
  message is on stderr).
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
the JSON form. `CONSISTENT ?` means consistency is not yet established;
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
incomplete`, with the row counts and the sources that contributed. An input
error of the normal procedure (exit 2) is passed through unchanged.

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
   child process, with its stdout in a file. The child dies with the
   supervisor (`PR_SET_PDEATHSIG`); the supervisor is a child subreaper, so
   every worker of the child stays in its process tree.
2. Beside it, in its own threads, it computes the sound lower bounds below.
3. If the child exits 0 inside the limits, its answer is published, marked
   complete.
4. When a limit is reached, the supervisor SIGKILLs every process in its tree
   (repeatedly until none is left, then reaps them), adds the engine rows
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
- a class shown satisfiable by the classifier (a completed satisfiability
  job without a clash, or a satisfiability verdict of its saturation; the
  rule the classifier itself uses for `consistent` without nominals),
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
- Linux only for the process-tree kill and the memory limit; on other systems
  the child alone is killed and the memory limit is not measured.
- A partial answer is not closed under all consequences of its own rows
  across sources (an engine row is extended by one step of the prepared
  rows only); every row is still entailed.

## Diagnostics

- `KM_ANYTIME_DEBUG=1`: phase times of the supervisor on stderr.
- `KM_ANYTIME_STAGES`: the stages that contribute (default `ABC`; for example
  `A` or `AB`), to measure what each stage recovers.
