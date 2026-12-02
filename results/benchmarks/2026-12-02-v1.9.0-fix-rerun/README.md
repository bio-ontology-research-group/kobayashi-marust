# KM 1.9.0 with the nominal fix: second rerun of the KM rows, 2026-12-02

The first 1.9.0 build (`9f886bf8`, rows in `../2026-12-02-v1.9.0-rerun/`) still missed
`C ⊑ A` and `C ⊑ D` on a 5-axiom input (`km-issues/nominal-inverse-functional-miss/` there;
cause and fix in `docs/KONCLUDE-HT-ALGORITHM-PROOF.md`, section 7, "Cached ABox edge at a
new successor"). This directory reruns the KM rows with the fixed build and searches for
related wrong answers.

## Result

- **Random ontologies** (480 inputs, `random/`): command line 479 solved, plugin 479 (the
  first 1.9.0 build: 479 and 478); no KM answer differs from the majority; no answer changed
  against the first 1.9.0 build. Command line total 381 s against 418 s (first build, same
  479 inputs); plugin 2,100 s against 2,038 s on the 478 inputs both solve (+3 %).
- **ORE pool, command line** (1,708 inputs, `classification-ore-pool/`): 1,695 solved, the
  same answers as the first 1.9.0 build and the release merge on all 1,695; total 2,542 s
  against 2,670 s (first build) and 2,640 s (release merge). No memouts. The harness's
  sampled peak memory is 20-70 % higher on 8 inputs (e.g. ore_ont_2504 392 against 201 MiB);
  run alternately on one node, the two builds use the same memory (within 5 %) and time
  (within 1 %) on those inputs (`paired-memory-56912551.txt`, `mem.py`), so this is sampling
  and node variation.
- **Incremental suite** (80 sources, `incremental/`): no KM answer differs from the
  majority. Updates answered by both, total seconds against the release merge: CLI session
  212.7 against 214.6, plugin 1,716 against 1,904, fresh `km classify` 348 against 387.
  Coverage unchanged (CLI session 1,170 revisions answered, plugin 1,140).
- **Sibling search** (`sibling-search/`, 6,003 generated inputs): the fixed `km` (release
  defaults, automatic route and forced Konclude-port route) against HermiT, generators
  `nifp` (new, near the bug's shape, 3,000 inputs), `missed` (the generator of the original
  case, 1,500 new seeds), `inv` (nominals next to inverse roles, 1,003) and `func2` (500).
  No classification answer differs from HermiT. 14 `inv` inputs differ on realization
  (`--realize --values`, TYPE and VALUE rows) and are HermiT errors, not KM errors: for each
  of the 21 TYPE rows HermiT's own consistency test finds the ontology plus the negated type
  consistent (so the type is not entailed, as KM says), and the one VALUE row KM adds,
  `s(a0, a0)`, follows by case analysis on `{a2, a0} ⊑ {a1, a2}` (`hermit-oracle-errors/`).
  KM 1.7.0, 1.8.0 and the first 1.9.0 build give the same rows on all 14. 78 `inv` inputs
  have no HermiT answer (error or timeout) and are unchecked.

## Method

Same harness and protocol as the 2026-12-01 suites (one core, 240 s, 20 GiB, Ibex
`cpu_intel_gold_6248`). Build `km-1.9.0-fix` from `release/v1.9.0` bae9b8e7 (engine as in
2416fcf3), `cargo build --release --features mimalloc`, rustc 1.95.0 on Ibex, sha256
`cc1eda6d…`; Protégé-6 plugin jar from the same commit, sha256 `b2e0ce99…`.
Jobs: build 56909406; random 56909407 (CLI), 56909408 (plugin); ORE pool CLI 56909409;
incremental 56909410; tables 56909411-56909413; sibling search 56909414 (`campaign.py`,
generators from the 1.7.0 campaign plus `gen_nifp.py`); paired memory check 56912551.
Reproduce: `bash $R/src/suites/submit.sh rerun-1.9.0-fix` on the Ibex login node.
