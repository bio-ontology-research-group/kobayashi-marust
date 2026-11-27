# Exact requested typed-query batches

This independent checker certifies every Boolean for an explicitly requested ordered list of complete query documents. It does not claim that the request lists every possible query, classification pair, individual type or property assertion of the source.

## Protocol

Invoke `km-owl-general-query-batch-publication SOURCE.ofn REQUEST.json CANDIDATE.json`. The original source is a valid UTF-8 functional-syntax document. The request has exactly `format`, `source`, and `queries` fields, with format `km-typed-query-batch-request-v1`; `source` contains the complete source text and `queries` is a list of complete query-document strings. The candidate has exactly `format`, `source`, `queries`, and `answers` fields, with format `km-typed-query-batch-answer-v1`; `answers` is a Boolean list.

Both source strings must equal the original file text. Candidate query strings must equal the requested list exactly, in the same order and with the same repetitions. Every answer is checked by the proved singleton checker, and the answer count must equal the requested query count. A duplicated query already in the request is legal and receives its own checked answer; inserting, deleting or substituting duplicates in the candidate fails binding. JSON keys are checked for duplicates after escape decoding. Unknown/missing keys and wrong field types decline.

Accepted output uses `owl-typed-query-batch-publication-v1`, `accepted:true`, the bound source, the requested queries, and the complete checked answers. Zero exit status means acceptance. Binding/count/Boolean mismatch exits 1, read/usage/UTF-8 failure exits 2, and malformed or unsupported input exits 3. Failure emits no stdout answer. Resource exhaustion or interrupted execution must be treated as no publication by a supervisor.

An empty request is allowed only if the source parses; its empty answer list certifies zero claims. It makes no source consistency or solver-admission claim, so an empty request may accept a parsable source that would be unsupported by a nonempty semantic check. An unparseable source still declines. No early failed/unsupported check can produce accepted output for an unvisited tail.

## Proof and limits

`GeneralQueryBatchPublication.checkPublication_true_iff` gives exact source/list binding, source parse success and a positional `List.Forall₂` relation containing the actual singleton acceptance equation for every requested query and answer. `checkPublication_sound` transports that relation to original-source parsed-query entailment; false answers mean non-entailment. `checkPublication_length` proves exact answer count and `checkPublication_at` gives the semantic guarantee at any requested index. `checkPublication_complete` uses actual singleton admission and semantic conditions rather than an assumed solver or search bound.

The native entry point's output function requires the successful batch checker equation. Its `publish_sound` theorem exposes the same binding and positional semantic contract. The six proof capstones and the native capstone use only standard Lean axioms.

All [single-query scope limits](GENERAL-QUERY-PUBLICATION.md) remain: six admitted typed query families, ordinary named operands for subclass queries, original DL-safe named-domain semantics, explicit data-key/rule/role/datatype admission, and parser/native compiler/runtime/supervisor trust boundaries. This layer adds explicit request coverage, not unrestricted OWL completeness or Rust transition refinement. It is a separate new entry point; no existing runtime dispatch changes are implied.
