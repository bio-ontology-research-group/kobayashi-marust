#!/usr/bin/env python3
"""Verify retained general-nominal source, build and axiom evidence."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[2]
m = json.loads((here / "validation.json").read_text())
for name, digest in m["archived_source_sha256"].items():
    source = subprocess.check_output(["git", "show", m["source_commit"] + ":" + name], cwd=root)
    assert hashlib.sha256(source).hexdigest() == digest, name
for base, field in [(root, "source_sha256"), (here, "evidence_sha256")]:
    for name, digest in m[field].items():
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == digest, name
log = gzip.decompress((here / "root-build.log.gz").read_bytes()).decode()
assert "Build completed successfully (8896 jobs)." in log and "sorryAx" not in log
audits = {n: [x.strip() for x in a.split(",") if x.strip()] for n, a in
          re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)}
assert len(audits) == m["root_build"]["distinct_printed_axiom_audits"]
assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in audits.values())
assert all(audits[n] == a for n, a in m["new_axiom_audits"].items())
assert "ContextCalculus.SRIQN.general_nominal_complete" in m["new_axiom_audits"]
assert "checked=68517 allowed=[propext, Quot.sound, Classical.choice]" in (here / "project-axiom-audit.log").read_text()
print(f"Verified 11 modules, full root build and {len(m['new_axiom_audits'])} new permitted-axiom reports")
