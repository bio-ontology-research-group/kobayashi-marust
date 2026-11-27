# URI/binary length and publication integration

All 509 native controls pass: 309 Lean query/rule/search/publication controls,
80 datatype controls and 120 Rust classification/incremental/output controls.
The full integrated Lean build completes 12,826 jobs, and the project axiom
audit checks 73,361 declarations using only `propext`, `Classical.choice` and
`Quot.sound`. No failed native case is omitted from these runs.

The Lean build is bound to `fd676bb5`; the Rust engine is bound to `ddc1bad1`,
including the whole-call checker deadline repair. Source archives, executable
hashes, per-case outcomes and runner scripts accompany this receipt. The Lean
runtime archive also preserves an unimported diagnostic source; it is not
counted as a proof. This is an integration checkpoint, not the five full release
gates, a full API certification claim or unrestricted completeness.

Recheck with `python3 results/goal-audit/value-length-full-integration/verify.py`.
Exact native executables remain in the three `value-length-*` integration
folders under `/mnt/data2/leechuck/km-work/`; they are not committed.
