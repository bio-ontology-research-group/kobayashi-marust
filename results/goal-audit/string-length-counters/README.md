# String counter proof receipt

Source snapshot: `e5fa5ba1`. Run `python3 verify.py` from this directory or pass
its path from the repository root. `--current` additionally requires the current
working sources to match the snapshot. The source manifest binds the complete
15-module local import closure, including the seven preexisting dependencies.

The eight logs were produced by direct Lean compilation in dependency order,
using the toolchain recorded in `source-manifest.json`, one thread, a 65,536 KiB
stack, and CPU 6. The commands had the form:

```
taskset -c 6 lean +leanprover/lean4:v4.30.0-rc2 -j1 -s65536 \
  -o PRIVATE/ContextCalculus/OWL/Datatypes/MODULE.olean \
  ContextCalculus/OWL/Datatypes/MODULE.lean
```

Working directory: `lean`. Environment: `LEAN_NUM_THREADS=1`,
`MALLOC_ARENA_MAX=2`, and `LEAN_PATH` containing the private output directory
before the matching project and package dependency caches. The ordered module
list appears in the manifest. Do not overwrite symlinked dependency outputs.
The project root build also passed after importing the regression module.

This receipt records proof compilation and kernel-evaluated small controls. It
contains no native binary, no native production length-facet claim, and no
enumeration of the full Unicode alphabet or string reference sets.
