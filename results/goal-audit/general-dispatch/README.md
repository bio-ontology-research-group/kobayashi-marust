# General reference native dispatch evidence

The opt-in general nominal/Self reference route passed 35 native smoke
checks. This receipt binds the exact executable, local Lean import closure,
pinned dependency manifest, CLI test harness, build log, and four new
standard-axiom capstones. It does not replace release gates or certify the
production Rust transition system. Closed role-language exploration and
other admission checks remain explicit limitations.

Run from the repository root:

```bash
python3 results/goal-audit/general-dispatch/verify.py
```

The default verifies source commit `e5fa5ba1` and archived evidence without
requiring a retained executable. Use `--current` for live sources and the
recorded binary, `--commit REV` for another snapshot, or `--binary PATH`
to check a retained exact executable. A missing explicitly requested binary
or changed source/evidence bytes fails verification. Package revision identity
is recorded in the pinned manifest; the receipt is not a dependency-source
archive or a proof of the native compiler implementation.

The native harness uses one CPU/thread, 3 GiB address space and a 45-second
limit per case. All 35 tests passed in 2.15 seconds combined child wall time.
Legacy preservation logs also retain 17 rule-hint rows, seven type checks
and 15 refined-string checks against the same executable.
Larger source examples are admission controls only, not runtime feasibility
claims. A resource failure is a failed test, never a false logical answer.
