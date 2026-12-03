# KM 1.9.1: rerun of the KM rows (2026-12-02/03)

The KM rows of the ORE pool, random and incremental suites, rerun with the
1.9.1 build (release/v1.9.1 at 58bd536b, `cargo build --release --features
mimalloc`, rustc 1.95.0 on Ibex, not PGO). Same harness and protocol as the
2026-12-01 suites: one core, 240 s, 20 GiB, Intel Gold 6248 nodes.
Reproduce: `bash $R/src/suites/submit.sh rerun 1.9.1` on the Ibex login node.

## Result

- **ORE pool** (`classification-ore-pool/`, `correct-solved-ore-pool.md`):
  1,695 solved, 1,653 correctly, 0 wrong, 42 unconfirmed; the same answers as
  1.9.0 (final build) on all 1,695. Total 2,947 s against 2,542 s for 1.9.0 the
  day before; run in turn on one node, the six inputs with the largest
  difference take the same route in both builds and the same time within 8 %
  (`paired-timing/paired-56958580.txt`).
- **Random** (`random/`, counts in `../2026-12-01-random/correct-solved.md`):
  CLI and plugin 472 of 480 correctly solved, none wrong.
- **Incremental** (`incremental/`): no KM answer differs from the majority.
  In this run KM 1.9.1 took 12-23 % longer than the 1.9.0 rows of the day
  before (CLI session 261 s against 213 s, plugin 1,922 s against 1,716 s,
  fresh 430 s against 348 s); run side by side on one node per source
  (`paired-timing/paired-updates.md`, `paired_updates.py`, jobs 56960571 and
  56960573), 1.9.1 is as fast as 1.9.0 in the CLI session (503 s against 505 s), faster
  through the plugin (−13 %) and for fresh runs (−6 %).

The summary tables (`*/summary.md`) are the suite aggregators' output and
include the older KM rows for comparison.
