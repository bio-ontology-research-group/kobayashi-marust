# Remaining certification delivery obligations

This note separates the strict publication boundary from full reasoning
completeness. Refusal prevents an unchecked answer; it does not complete the
user's requested certification of all supported outputs. The current logical
completeness scope question remains open, and this note changes no role admission.

## Public serializers

A direct-library audit after the whole-call deadline repair reproduced three
unchecked publications with `KM_CLASSIFICATION_CHECK=1` and a nonexistent checker:
normalized-clause JSONL classification, legacy source JSONL classification, and
forced-route model export. Their CLI entry points already refused these modes.
The repair guards both JSONL serializers and both public model writers, before
reading input, resolving a retained model, or creating/truncating output. Both
strict classification modes are covered. Unsupervised normalized CLI workers
and legacy sessions refuse both flags too. Current source sessions continue to
support general strict checking, but refuse the finite-cover flag: that mode
checks outer classification only. The private supervised-worker context lifts
both worker refusals solely for candidates whose parent checks final original
source results. This does not add finite-cover query support. Ordinary mode and internal candidate
reasoning remain available. These guards are not proofs of model export or the
legacy session.

The raw public reasoning types, including `IncrementalClassifier`, expose
candidate facts and infallible query methods. They do not become original-source
certified APIs merely because a process sets an environment flag. A certified
library release must name its checked output entry points explicitly; extending
that guarantee to raw state inspection needs a distinct result contract, not a
claim that every exported Rust symbol is checked.

## Result families

Strict complete class classification and retained source-session publication are
checked against original source. Explicit typed Boolean requests cover six
families, including both answer polarities and original rule/key grounding.
The batch proof checks exactly the requested list, not all implicitly possible
queries. Java now checks every named-class top bit against the unchanged source
and combines those bits with the checked class matrix for named hierarchies.
Positive/negative data assertions and arbitrary subclass expressions use the
proved class-assertion reductions. Java class-signature enumeration, serialization
and hierarchy extraction remain explicit trusted integration code; there is no
Lean refinement theorem for those Java operations.

Remaining contracts include complete realization/identity/value collections and
their absent rows; executable refinement of direct/minimal hierarchy extraction; property hierarchy,
domain/range/disjointness; explanation validity/minimality/enumeration; model
export; and unsupported source/query features. Each needs a result-specific
original-source theorem and enforced final publication check, or an executable
refinement proving the same guarantee. Existing safe refusals are partial work.

## Installed artifacts and exact-tag gates

The generic `.github/workflows/release.yml` path currently checks version and
release notes, but only its special v1.5.3 branch verifies a prevalidated asset
manifest. The generic tag path does not enforce the repository's exact-source
certification gate requirement. Manual gates can meet that requirement; the
workflow alone does not demonstrate it.

New classification and query checkers are located through explicit environment
paths, a checker directory, or development build directories. The existing
release asset script does not package these new checkers. Missing checkers fail
closed, but a usable certified release still needs:

1. A version-bound installed bundle containing the selected Rust/Java entry
   points, independent Lean executables and required native dependencies.
2. A manifest binding the tagged source, binaries, admitted result surface,
   trust assumptions, and all required gate receipts.
3. An installation smoke test outside the repository, without development
   lookup paths, including accepted answers and missing/stale checker refusal.
4. All production gates on the final exact source after the last boundary edit.
   Historical passes and focused regression receipts do not replace this.

No release workflow or packaging behavior was changed by this audit. The native
compiler/runtime, exact input parser and Java's OWLAPI serialization remain
explicit trust boundaries; checked candidate transformations do not by
themselves establish a serialization refinement theorem.
