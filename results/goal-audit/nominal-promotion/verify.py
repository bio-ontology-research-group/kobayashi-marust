#!/usr/bin/env python3
"""Verify retained source/log bindings and the eleven axiom audits."""
from pathlib import Path
import hashlib
import json
import re

here = Path(__file__).resolve().parent
root = here.parents[2]
receipt = json.loads((here / "validation.json").read_text())
for base, field in [(root, "source_sha256"), (here, "evidence_sha256")]:
    for name, expected in receipt[field].items():
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == expected, name
audits = {}
for name in receipt["evidence_sha256"]:
    for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", (here / name).read_text(), re.S):
        audits[theorem] = [x.strip() for x in axioms.split(",") if x.strip()]
assert all(audits[name] == axioms for name, axioms in receipt["axiom_audits"].items())
assert len(receipt["axiom_audits"]) == 11
assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in audits.values())
print("Four source hashes and eleven permitted-axiom reports verified")
