# General classification publication evidence

The independent general nominal/Self checker passed 40 native checks,
and the production opt-in wrapper passed 31 integration checks against that
same checker binary. Nine capstones were audited with only `propext`,
`Classical.choice`, and `Quot.sound`. Fourteen interpreted admission controls
also passed in the direct compilation sequence.

The native binary was built from commit `e5fa5ba1` plus the two new frozen
Lean modules and a new Lake target. This deliberately preserves the old
stable datatype ABI while other agents evolve the integrated worktree.
The receipt archives these overlays and binds 371 unchanged baseline files,
the build and test logs, native binary hash, and test sources. It does not
claim that the evolving full worktree was built or certified.

```bash
python3 results/goal-audit/general-publication/verify.py
```

Use `--binary PATH` to verify a retained exact checker executable. Optional
`--current` checks live source equality and will correctly fail while the
integrated worktree differs from this isolated snapshot. The default needs
only the retained baseline Git commit and archived overlays/evidence.

Native cases include complete source signatures, declarations, empty and
inconsistent inputs, satisfiable/unsatisfiable rows, actual and forged
inclusions, missing/foreign/duplicate rows, literal and standard built-in
IRIs, malformed input, and unsupported-source refusals. The 40 cases passed
in 5.81 seconds combined child wall time, each under one CPU/thread, 3 GiB
address space and a 45-second timeout. Large admitted searches may still be
impractical. Neither resource exhaustion nor a refusal is a false answer.

Production results additionally record the Rust executable hash and all 31
supervisor-level checks. The engine source is bound to commit `71e1d7c3`, and all 78 existing
finite-cover checks passed after sharing the protocol implementation.
These targeted results do not replace the complete release gates.

The role-language/simple-role/datatype admission boundary remains explicit.
This is a source-bound classification checker milestone, not a proof of the
production saturation transitions or unrestricted SROIQ completeness.
