# Original-source Boolean query decisions

`km decide-query SOURCE.ofn QUERY.ofn` computes an answer with the independent
Lean reference procedure. It does not require or guess a candidate answer.
`km check-query SOURCE.ofn QUERY.ofn --answer true|false` keeps its existing
candidate-checking contract. Neither command enables unchecked reasoner APIs.

The decision command accepts the existing six internal query families: named
class inclusion, class assertion (including supported compound expressions),
individual equality and inequality, positive and negative object-property
assertions. The source, query, role, rule/key and datatype admission restrictions
are exactly those of `GeneralRules.typedQueryAdmittedB` after the existing parser
and query preparation. This is not a decision procedure for every source accepted
by the Rust frontend. Admission and resource failure remain possible; neither is
a negative entailment answer.

On success, stdout contains exactly the existing five-field acceptance object:
`format`, `accepted`, `source`, `query`, `answer`. `format` is
`owl-typed-query-publication-v1`; `accepted` is true; the two strings match the
original UTF-8 documents without normalization; `answer` is the actual Boolean.
Both true and false are meaningful only after this complete acceptance.

The Rust supervisor invokes the checker as `--decide SOURCE QUERY`. It rejects
missing, extra, duplicate or mistyped fields, changed source/query bytes, a wrong
format, a non-acceptance, trailing data and all nonzero checker exits. It emits no
answer for refusal, unreadable input, missing checker or timeout. The existing
`KM_QUERY_CHECKER` and finite positive fractional `KM_QUERY_CHECK_BUDGET_S`
settings apply. The CLI exits 3 on a refused check, 124 on its checker deadline,
2 on usage/read errors and 1 on other errors.

## Kernel boundary

`GeneralQueryDecision.decide` parses/prepares the original source and query and
calls `GeneralRules.typedQuery R q none` once. Its success branch constructs a
claim with the original strings and computed Boolean. `decide_accepts` embeds
this result into the unchanged candidate-publication contract, and the native
`publishDecision` uses the erased proof instead of recomputing the decision.

`decide_sound` relates the exact parsed original source/query to OWL/rule
entailment for every pattern interpretation and corresponding datatype builtins.
`decide_result_iff` proves both Boolean directions under exactly the executable
admission condition. `decide_exists_iff_admitted` proves that a prepared request
has a claim exactly when its admission guard succeeds. No caller-supplied hint,
search fuel, model-size bound or finite-model assumption occurs. Parse and
admission errors have separate refusal theorems. This theorem concerns the Lean
function, not guaranteed completion within an operating-system time/memory cap.

The same original-source grounding is retained: query-only names do not enlarge
the original DL-safe named domain. The native controls include an empty source
named domain, an unrelated query name, and an originally declared rule subject.
The source/query parsers retain actual builtins, ordinary full IRIs that resemble
builtin spellings, Unicode, and named/anonymous identity distinctions.

## Java boundary and remaining work

`CheckedQuery.decide(source, query[, processHook])` is a standalone helper. It
uses the same strict response decoder and cancellation/timeout/process cleanup as
candidate verification, and returns the decoded Boolean only after exact binding.
The `km.query.timeout.seconds` property overrides the shared environment budget;
finite positive fractional seconds are supported. Failures throw exceptions.
`CheckedQuery.verify` continues to require the supplied candidate bit to match.

This slice does not wire decision mode into `KMReasoner`, restore guarded property
or individual collections, or certify Java's renderer, hierarchy reconstruction
or the complete OWLReasoner API. It supplies the proved primitive needed for a
later separately checked integration of fresh-individual role reductions.

## Reproducible controls

```
python3 engine/tests/typed_query_decision.py --km /path/to/km \
  --checker /path/to/km-owl-general-query-publication --workdir /data/work/decision
```

The harness checks both actual answer polarities, original named grounding,
source/query identity, malformed inputs, all missing fields, duplicate/unknown
fields, missing checker, nonzero exits and deadlines. It hashes both binaries
before and after. The existing `typed_query_publication.py` remains the regression
suite for supplied candidates. Java protocol and opt-in native tests are
`CheckedQueryDecisionTest` and `CheckedQueryDecisionNativeTest`; the latter uses
`-Dkm.checked.query.native=true` with an actual decision-capable binary/checker.
Historical source and artifact hashes are recorded in the accompanying receipt.
