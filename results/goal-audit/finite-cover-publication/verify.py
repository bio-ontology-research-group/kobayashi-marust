#!/usr/bin/env python3
"""Verify retained source/evidence hashes and recorded check outcomes."""
from pathlib import Path
import hashlib
import json
import re

here = Path(__file__).resolve().parent
root = here.parents[2]
m = json.loads((here / "validation.json").read_text())
for base, field in [(root, "source_sha256"), (here, "evidence_sha256")]:
    for name, digest in m[field].items():
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == digest, name
audits = {n: [x.strip() for x in a.split(",") if x.strip()] for n, a in
          re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", (here / "lean-proof.log").read_text(), re.S)}
assert audits == m["axiom_audits"] and len(audits) == 5
assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in audits.values())
rows = json.loads((here / "integration/results.json").read_text())
assert len(rows) == 78
for row in rows:
    if "expected_exit" in row:
        assert row["exit_code"] == row["expected_exit"]
    else:
        # Format detection may reject before the checked route is entered.
        # The original harness requires any nonzero status and no publication.
        assert row["test"] == "production-refuses-converted-input"
        assert row["exit_code"] != 0
assert all(not r["stdout"] for r in rows if r["exit_code"] != 0)
old = json.loads((here / "model-preservation/results.json").read_text())
assert len(old) == 72 and all(r["exit_code"] == r["expected"] for r in old)
assert sum(r["test"].endswith("/check") for r in old) == 14
assert "Finished `dev` profile" in (here / "rust-build.log").read_text()
print("Hashes verified: 5 permitted-axiom audits, 78 integration and 72 preservation checks")
