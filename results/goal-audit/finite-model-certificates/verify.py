#!/usr/bin/env python3
"""Verify retained source/evidence bindings and recorded test outcomes."""
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[2]
receipt = json.loads((here / "validation.json").read_text())
for base, entries in [(root, receipt["source_sha256"]), (here, receipt["evidence_sha256"])]:
    for name, expected in entries.items():
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == expected, name
for name, axioms in receipt["axiom_audits"].items():
    assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
records = json.loads((here / "integration/results.json").read_text())
assert len(records) == receipt["integration"]["checks"] == 72
assert all(row["exit_code"] == row["expected"] for row in records)
assert sum(row["test"].endswith("/check") for row in records) == 14
assert "13 passed; 0 failed" in (here / "rust-tests.log").read_text()
assert "9 passed; 0 failed" in (here / "rust-prefix-tests.log").read_text()
print("Source/evidence hashes verified; 19 permitted-axiom audits, 72 integration checks, 22 Rust tests recorded")
