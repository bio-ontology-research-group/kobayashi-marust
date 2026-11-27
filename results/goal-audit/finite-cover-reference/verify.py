#!/usr/bin/env python3
"""Check retained hashes and outcomes; this does not rerun the proof checker."""
import hashlib
import json
import re
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[2]
receipt = json.loads((here / "validation.json").read_text())
for base, field in [(root, "source_sha256"), (here, "evidence_sha256")]:
    for name, expected in receipt[field].items():
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == expected, name
log = (here / "lean-build.log").read_text()
assert "Build completed successfully (9493 jobs)." in log
assert "sorryAx" not in log
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)
audits = {name: [x.strip() for x in axioms.split(",") if x.strip()] for name, axioms in rows}
assert audits == receipt["root_build"]["all_audits"]
assert len(audits) == receipt["root_build"]["distinct_axiom_audits"] == 2516
assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in audits.values())
checks = json.loads((here / "native/results.json").read_text())
assert len(checks) == 77
assert all(row["exit_code"] == row["expected_exit"] for row in checks)
assert sum(row["exit_code"] == 0 for row in checks) == 59
assert all(not row["stdout"] for row in checks if row["exit_code"] != 0)
assert sum(line.startswith("PASS ") for line in (here / "probes.log").read_text().splitlines()) == 61
print("Hashes verified; full Lean build, 2516 permitted axiom audits, 77 native checks and 61 probes recorded")
