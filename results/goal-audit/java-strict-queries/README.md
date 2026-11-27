# Java original-source strict queries

This receipt records a narrow working Java checking surface, not completion of every OWLReasoner API. See [the scope report](../../../docs/JAVA-STRICT-QUERIES.md).

```sh
python3 results/goal-audit/java-strict-queries/verify.py
python3 results/goal-audit/java-strict-queries/verify.py --artifacts
```

The default check binds the Java source inputs and historical scope report to commit `feb0518e8b839a9755c13f176613cc2a945d8dfc`, plus the retained test logs and final native-run record. `--current` additionally requires that historical source to remain unchanged in the worktree; later hierarchy work has its own receipt. The optional check needs the original data2 class directories, cached jars and frozen native binary copies. It checks their hashes; it does not rebuild them. The original class-output directory may have been replaced by later builds, so historical source/log verification remains distinct from optional artifact availability.

Validation comprises 11 strict protocol/cancellation/helper tests, six native test groups with 32 query controls, and 48 mode-off regression tests. Two tests in the first mode-off run failed before code execution because they expect a relative Maven `target` directory. The initial failure log is preserved; the two selected tests then passed in the prepared data2 working directory. No Java source was changed to achieve that correction.

The main sources compile against both cached OWLAPI/Protégé profiles using `javac --release 11`. Tests run against OWLAPI 4/Protégé 5. This is not a Maven package build or a final release gate result. The cached classpaths and copied helper scripts document the historical local invocation; absolute cache paths are intentional, and the native snapshot helper refuses to overwrite an existing snapshot.

The frozen native rerun copied the Rust executable and both Lean-backed checker executables, verified each copy against a stable source hash, and recorded matching hashes before and after the run. Its child processes use one CPU and a 3 GiB address-space limit. Earlier native logs are retained as historical controls but do not substitute for this final bound run.
