# Java Boolean data and subclass reductions

Strict Java `isEntailed` now supports positive/negative data-property assertions and arbitrary subclass expressions through the proved class-assertion reductions. The exact committed source stays unchanged. The native response binds the **canonical query**, while the semantic equivalence in `OWLFrontend.QueryReductions` connects its answer to the original Java axiom; original data/subclass query byte identity is not claimed.

The subclass witness is fresh for the source and both query expressions. Direct ordinary named subclass queries and the earlier six typed families retain their previous route. The two disjunction operands are serialized separately, preserving duplicates rather than emitting an invalid unary union. Private data counterexamples use class assertions, so anonymous subjects remain valid Functional Syntax.

```sh
python3 results/goal-audit/java-query-reductions/verify.py
python3 results/goal-audit/java-query-reductions/verify.py --artifacts
python3 results/goal-audit/java-query-reductions/verify.py --current
```

Both supported Maven profiles pass targeted `verify`: 51 strict/native/renderer tests, plus three finite-only and three both-flags refusal tests per profile, including package checks. This retains all previous strict/native suites and 19 renderer controls. New native controls cover both data answer polarities, open-world absence, numeric aliases, anonymous subjects and buffered changes, compound/builtin subclasses, duplicate disjuncts, query-only nominals and literal builtin-looking data-property IRIs. Actual builtin data properties and a wrong DL-safe candidate raise exceptions.

The initial native run failed on an anonymous positive data query because its private counterexample used a syntactically forbidden anonymous negative data assertion. The initial failure is retained; final tests exercise the corrected class-assertion counterexample. No failure is turned into a false entailment answer.

Source snapshots, exact Maven commands and logs, immutable copied Java artifacts, and matching native hashes before/after every run are recorded. Property collections remain guarded. These are targeted package checks; the broader optimized current-source Maven suite and full accepted-input logical completeness remain separate obligations.

The default source check is bound to commit `7d76fad0f6f12586ca8d08c96b6afd7b6bd72b3e`; `--current` checks the live worktree instead.
