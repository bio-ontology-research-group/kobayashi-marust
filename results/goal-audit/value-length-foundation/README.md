# URI and binary length foundations

The manifest binds the complete local source import closure for the two new
modules. `source_commit` can be filled after the source snapshot is committed;
until then `verify.py` checks current source. Once bound, `--current` additionally
checks working files against the archive. The proof and test logs contain five
counting capstone audits and three regression audits.

Reproduce with the toolchain recorded in the manifest, matching dependency
caches, and private normal output files:

```
taskset -c 6 lean +leanprover/lean4:v4.30.0-rc2 -j1 -s65536 \
  -o PRIVATE/ContextCalculus/OWL/Datatypes/ValueLengthCells.olean \
  ContextCalculus/OWL/Datatypes/ValueLengthCells.lean
taskset -c 6 lean +leanprover/lean4:v4.30.0-rc2 -j1 -s65536 \
  -o PRIVATE/ContextCalculus/OWL/Datatypes/ValueLengthCellsTests.olean \
  ContextCalculus/OWL/Datatypes/ValueLengthCellsTests.lean
```

Working directory is `lean`; `LEAN_PATH` starts with PRIVATE, followed by the
matching project and package caches. Set `LEAN_NUM_THREADS=1` and
`MALLOC_ARENA_MAX=2`. No native binary or reference byte-sequence enumeration is
needed. Production URI and binary length support is not claimed by this receipt.

Primary-source scope and integration obligations are recorded in
`docs/REMAINING-DATATYPE-FACETS.md`.
