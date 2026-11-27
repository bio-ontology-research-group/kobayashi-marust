# Exact whole-classification checking with general nominal models

`OWLFrontend/GeneralPublication.lean` checks a complete classification
candidate against the original typed OWL source. It reuses the finite-cover
publication schema, but does not require a finite nominal cover or a finite
model. The consistency procedure preserves the existing general nominal/Self and
ranked routes, then tries the proved automatic strong-order role compilation.
The previous finite-cover checker and default runtime routes are unchanged.

The checker returns `Option Bool`: `some true` accepts the complete
candidate, `some false` rejects a mismatch, and `none` means a required
source/query decision is outside the proved admission boundary. A timeout,
memory failure or process failure is not any of these logical results.
External supervisors must refuse publication on those failures.

## What acceptance proves

The candidate fixes the complete source class signature, with no duplicate
class rows, and its consistency bit is exact. Each class row is either
unsatisfiable or lists exactly its strict named superclasses. Both listed
and absent inclusions are checked for every source class. Foreign and
self-superclass labels are rejected. Unsatisfiable classes entail every
inclusion by the proved empty-class semantics; their individual pairs do
not require separate decisions.

Unsatisfiability is decided by asserting the actual `.cls a` at a fresh
individual and refuting that extension. It never encodes bottom as a free
class IRI. The source parser maps standard `owl:Thing`/`owl:Nothing` to their
semantic constructors and strips their declarations from the ordinary
class signature; literal short IRIs such as `<owl:Nothing>` remain ordinary
class names. Candidate strings are full exact IRIs, not prefix tokens.

Counterexample extensions are added before source rewriting. Fresh names
cannot collide with existing named source individuals, and anonymous
individuals retain their separate type. Every required query that declines
propagates refusal, including when another candidate bit is already wrong.
Hints may accelerate individual checks, but each query has its own hint slot
and the theorems hold for every hint. The first native interface supplies
no hints.

## Proved API and executable boundary

`checkPublication O p hints` uses only the fixed proved general procedures.
`checkPublication_exact` characterizes each returned Boolean by
`PublicationExactAt (owl2MapP pat) O p`. `checkPublication_sound` exposes the
source signature, consistency and every exact row.
`checked_inclusion_iff` covers present and absent pairs in satisfiable rows;
`checked_unsatisfiable_inclusion` covers all pairs in empty rows.

`publicationAdmittedB O p` runs only source/query admission checks, without
exhaustive search. `checkPublication_isSome_iff` proves this is exactly the
return-value boundary, independently of hints. `checkPublication_complete`
proves acceptance of every exact candidate within this executable boundary.
No assumed solver property, finite-model premise, arbitrary fuel or oracle
is used in these final statements.

The separate `km-owl-general-publication SOURCE.ofn CANDIDATE.json` program
accepts the existing `km-finite-cover-classification-v1` candidate format.
Both acceptance output paths require the equation for the actual parsed
source and decoded candidate. Ordinary source decisions are preserved; a
parse/admission refusal tries the rule/key checker on the same original text
and candidate. An ordinary candidate mismatch remains a rejection. The rule
path preserves original named-domain grounding and rule-only class names;
data-property keys still decline. It emits
`{"format":"owl-general-publication-v1","accepted":true}` on success.
Mismatches exit 1, usage/read errors exit 2, and parse/decode/admission
refusals exit 3, all without acceptance output.

## Evidence and remaining limits

The proof and native interface directly compile with the standard three
axioms only. Fourteen interpreted admission controls cover source names,
anonymous individuals, positive/negative Self, irreflexivity, unsupported
keys and the retained simple-role restriction. The initial native harness contained
40 actual acceptance/forgery/refusal cases under one CPU/thread, 3 GiB address
space and 45 seconds per process. All 40 passed in 5.81 seconds combined
child wall time on the rebuilt isolated source snapshot. The production
wrapper also passed 31 integration controls against the same checker.
Source/binary-bound evidence and a verifier are archived under
`results/goal-audit/general-publication/`; the integrated full-source
build and Rust source-commit binding remain separate checks.

The source parser, wire decoder, Lean native compiler and process supervisor
remain implementation trust boundaries. The theorem concerns the original
typed source and the fixed OWL 2 datatype interpretation, not a proof of a
Rust parser/preprocessor or production saturation transition system. Role
regularity screening, closed role-language exploration, simple-role and
supported datatype checks remain in force. Exhaustive search may be
impractical on admitted inputs. This is a broader independent publication
checker, not a claim of unrestricted SROIQ completeness or final release
certification.

## Checked retained source sessions

With `KM_CLASSIFICATION_CHECK=1`, the current `km incremental-source` JSONL
session now checks the complete final taxonomy against the exact requested
original source before every full result or row delta. This also applies to
exact cache reuse and the `classify`/`stats` operations that return answers.
The producer uses a separate full-IRI source spelling so its locality names
agree with checked result names; the original request bytes are retained for
checking, including later cached reads.

A final check failure publishes an error without a result and clears the
session's saved answers and delta base. A later request must initialize a new
checked session. Low-level normalized-clause sessions and the legacy source
adapter explicitly refuse this mode because their publication boundaries are
not connected to the original-source checker. With the mode disabled, normal
retained computation and source-name rendering remain unchanged.

This is an optional independent check of each complete published taxonomy.
It does not prove the Rust reuse algorithms, JSON serialization or row-delta
application implementation. It can add substantial recomputation cost. The
existing incremental performance results concern the normal mode. Rule/query
publication proofs now have native interfaces. The primary classification
interface is being integrated with the rule/key fallback; its new production
controls remain pending until recorded below or in a later receipt.

The first native run caught a vocabulary mismatch between full-IRI checked
rows and prefixed retained locality names; canonicalizing only the producer
copy fixes that mismatch while preserving original-byte checking. The corrected
22-case native suite passes, including add/delete/delta reconstruction, cache
reads, missing/failed/timed-out checkers, forged candidates, builtin-looking
literal IRIs, inconsistent signatures and clean recovery. All31 ordinary production controls and60 route/output controls also pass after
the change, as does the isolated existing session-protocol regression test.
Evidence is retained in `results/goal-audit/incremental-publication/`.
