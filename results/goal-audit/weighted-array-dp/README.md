# Weighted counter runtime repair evidence

Run `python3 verify.py --current` to verify the source closure, four standard-axiom
reports and successful new-call-site regression output. Run `python3 replay.py`
with matching dependency caches to recompile the two new modules, rerun the
controls and generate C in a project-local output directory on one core.

`generated-code.txt` preserves excerpts and complete C-file hashes from the old
production counter and new regression call sites. The new recursive call
materializes an array before constructing the state closure, whose inner
character lambda reads the array. No binary or large generated artifact is
included. `source_commit` remains unset until the parent commits these sources.

This is a foundation/runtime-equivalence receipt. It does not mark the failed
26/28 production run as passed. Production imports and native rebuild are complete: array-native-lengths.jsonl
records 28/28 passes and array-native-refined.jsonl records 15/15 passes.
The complete parent source/binary stability record is retained separately; this
receipt makes no claim about unrelated suites in that job. The remaining legacy
TBox probe timeout is addressed by the separate shared-data-runtime receipt. See `docs/WEIGHTED-COUNTER-RUNTIME.md`.
