# Finite pattern foundation receipt

Run `python3 results/goal-audit/finite-pattern-foundation/verify.py --current` from the checkout root. This verifies 15 local dependency-source hashes, 11 standard-axiom audits, and the recorded bounded native run. `source_commit` is unset until the parent commits the reviewed source; historical verification can then read those exact files with `git show`.

`proof.log` is the successful replay output for all four new modules and the native driver. `native.json` records the initial 13-control run (3 GiB address-space limit, 30-second timeout, one CPU); `replay-native.json` records the independent successful replay. The native binary is intentionally absent. Different binary hashes are expected because native build paths differ.

`replay.py` uses the existing workstation production cache and pinned package cache, compiling only the new modules and missing dependency C objects in `.work/finite-pattern-replay`. It requires CPU 3, the installed Lean toolchain, and cache paths listed in `manifest.json`. The compiler heap limit is 6 GiB because loading the imported proof libraries exceeded 2 GiB; the executed native test remains capped at 3 GiB. Native-cache input hashes document the environment, separately from kernel source binding. No full project build or production decision is claimed.

The executable syntax is a strict, explicitly rejected subset of XSD patterns. Cardinality is an exact noncomputable reference specification, not a newly enabled oracle. See `docs/FINITE-PATTERN-FOUNDATION.md` for the theorem boundary, primary specification links, and remaining obligations.
