# Incremental release audit, 2026-11-27

The incremental benchmark and improvement milestone was delivered in the
[published v1.5.2 release](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/tag/v1.5.2)
on 2026-10-24. This audit checks the existing release rather than changing its code.

The annotated tag resolves to `860d2a41861554c4ec2966d961781b87c6c732ee`.
Its engine, Lean, and Java source trees equal the measured implementation at
`1f4fb91e61ae072aa64ad6d8ca58732a77e90a59`. The tag contains the HTTPS manifest
location and manifest SHA-256; the downloaded manifest and published benchmark
evidence match those bindings. `verify.py` checks these relationships and
independently recomputes ratios from the five stored paired timing samples.

On each of CLI and OWLAPI, 632 of 640 scheduled update cells completed and all
632 were faster than the same candidate's fresh classification. Median paired
update ratios were 0.215 for CLI and 0.289 for OWLAPI reasoner work; the slowest
ratios were 0.918 and 0.948 respectively. All 79 completed whole sessions on
each path were faster than candidate fresh sessions. One of 80 ontologies,
`ore_ont_1194`, timed out in all arms and remains in the denominator.

Compared with the preceding v1.5.0 retained implementation, 361 of 624 CLI
update cells and 606 of 608 OWLAPI cells were faster. Their median paired ratios
were 0.968 and 0.331 respectively. This is an observed improvement, not a claim
that every update improves over the old retained implementation.

The published evidence records 7,110 available answer comparisons with no
differences observed, and 3,160 completed candidate updates per path with no
`full_classify` fallback. These observations do not prove general correctness;
later release errata and broader certification gaps remain separate concerns.
This audit neither reruns the benchmarks nor recertifies the source in Lean.

## Reproduce

From the repository root, run:

```sh
python3 results/goal-audit/incremental-v152/verify.py
```

The script downloads about 5.4 MB of evidence through `gh` into the project-local
`.work/goal-audit/incremental-v152` directory, then prints the recomputed result.
Use `--evidence-dir PATH` to reuse already downloaded evidence. Python 3, Git,
and GitHub CLI are required; the local repository must contain the release tag
and its implementation commit. The checked output is retained as `audit.json`.

## Evidence identities

- [Published timing evidence](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.2/build-completion.json):
  SHA-256 `63fb6097b453f8a6500b3dc3eae4dba83b39af3f0a8a3b1b7d5672f548483aa1`.
- [Published benchmark report](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.2/BENCHMARKS.md):
  SHA-256 `192f818d64c6922229bd27a01a55533439494f763a1866262fde86751ed684ec`.
- Tag-bound manifest: SHA-256
  `6313705d42a93b7300301d2b46003ec76f3cc6f0fd9287651df03be0985f5a0c`.
- Source explanation: `docs/RELEASE-1.5.2.md` at the release tag describes flat
  taxonomy classification, exact compiler-donor reuse, and retained OWLAPI
  initialization and wire-format changes.
