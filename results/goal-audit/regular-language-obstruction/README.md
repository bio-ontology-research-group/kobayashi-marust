# Six-role nonregular-language obstruction

The two new Lean modules prove that the current regularity predicate accepts
a hierarchy whose A-word language is not regular. The proof uses an exact
balanced-word slice, followed by an infinite family of distinguishable
finite-automaton states. This does not establish reasoning undecidability or
change production admission.

The reviewable explanation and primary-source comparison are in
[`docs/REGULAR-LANGUAGE-OBSTRUCTION.md`](../../../docs/REGULAR-LANGUAGE-OBSTRUCTION.md).
The matching input is
[`regular-language-obstruction.ofn`](../../../lean/testdata/regular-language-obstruction.ofn).

## Check the retained evidence

From the repository root:

```sh
python3 results/goal-audit/regular-language-obstruction/verify.py
```

`manifest.json` records the worktree baseline, pinned Lean/Mathlib versions,
source and artifact hashes, and the expected theorem names. The two `.log`
files are the successful direct compiler outputs for the final sources. Every
reported axiom is one of `propext`, `Classical.choice`, and `Quot.sound`.

Optional recompilation, after the dependency cache is available:

```sh
python3 results/goal-audit/regular-language-obstruction/verify.py --compile
```

This compiles only `RegularLanguageObstacle` and `RegularLanguageObstacleDFA`,
using core 6, `-j1 -s65536`, the pinned toolchain, and private project-local
outputs under `.work/regular-language-verification/`. Override `--cpu`,
`--cache`, or `--private-deps` when using a differently located cache. It
performs no Lake build, package download, or native compilation and refuses
to overwrite a linked dependency output. The retained logs come from the
same direct Lean flags with outputs in the dedicated isolated-worktree cache.

The proof files are new; imported repository source is from the recorded
baseline. The script verifies selected directly relevant source hashes and
the pinned dependency manifest, not a clean rebuild of every transitive
Lean dependency. Repository-wide release gates remain a separate obligation.

## Existing-binary observation

`classify.stdout`, `classify.stderr`, and `classify.json` preserve the actual
output, status, elapsed time, full command, input hash, and binary hash of the
existing debug classifier. No binary is stored here. Its inherited environment
was not modified beyond one-CPU affinity and a 3 GiB address-space limit per
process; the wall-clock timeout was 30 seconds.

Equivalent bounded command:

```sh
timeout 30s taskset -c 6 prlimit --as=3221225472 \
  /mnt/data2/leechuck/km-work/goal-rust-target/debug/km classify --lines \
  lean/testdata/regular-language-obstruction.ofn
```

Observed status: 0. Stdout:

```text
CONSISTENT 1
DROPPED 0
```

The existing binary accepted this role-only fixture; empty role interpretations
make it consistent. This run does not demand recognition of the nonregular
language, demonstrate a wrong answer, or bind that binary to the isolated
worktree's source. Its exact binary hash is included for provenance.
