# Checked Java named class hierarchies

This checkpoint restores strict named class hierarchies using the original-source fresh-individual top theorem, complete positive and negative top bits, and the already checked named class matrix. It also closes candidate-process ownership on callback failure and Java thread interruption, and refuses unsupported finite-cover Java policy before semantic shortcuts. See [the scope report](../../../docs/JAVA-STRICT-QUERIES.md).

```sh
python3 results/goal-audit/java-strict-hierarchy/verify.py
python3 results/goal-audit/java-strict-hierarchy/verify.py --artifacts
# Optionally require live source files too:
python3 results/goal-audit/java-strict-hierarchy/verify.py --current
```

The final targeted Maven `verify` runs cover both Protégé profiles. Each profile runs 26 strict tests (14 boundary/helper, nine native groups, three process-ownership tests), three finite-cover-only refusal tests and three both-flags refusal tests. All selected tests run; none is skipped. The package verification checks also pass. Both-profile commands, exact copied source hashes and stable native hashes before/after every run are retained. These are targeted package checks, not a claim that the unfiltered Java suite passes.

The original preliminary unfiltered mode-off Maven attempt exposed short-deadline failures with the frozen debug executable and a property-hierarchy refusal for rules with nominals and inverse counting. The latter is independently reproduced on identical captured bytes under that debug executable and a preexisting optimized baseline. Those observations are retained separately from successful strict checks; no refusal or test has been bypassed. Optimized current-source full Maven verification remains a release obligation.

The Java class-signature computation, serializer/OWLAPI parsing and hierarchy/direct-edge extraction remain trusted integration code. Lean proves the original-model top-bit equivalence and exact checking contracts, not a refinement of the Java universe or union-find code. Anonymous hierarchy, other semantic collections and explanations remain guarded; supported candidate production may still decline. This checkpoint does not establish full accepted-input logical completeness.

The default source check is historically bound to commit `c63a778ae27fa3839dea3704133dd0981991e9ab`; later Java work does not silently replace these inputs. `--current` compares the live worktree instead.
