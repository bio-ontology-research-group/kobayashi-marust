#!/usr/bin/env python3
"""Verify archived exact-source gate evidence; does not rerun the gates."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[2]
m = json.loads((here / "validation.json").read_text())
for name, digest in m["source_sha256"].items():
    data = subprocess.check_output(["git", "show", m["source_commit"] + ":" + name], cwd=root)
    assert hashlib.sha256(data).hexdigest() == digest, name
for name, digest in m["evidence_sha256"].items():
    assert hashlib.sha256((here / name).read_bytes()).hexdigest() == digest, name
assert len(m["final_gates"]) == 5
assert all(row["status"] == "passed" and row["exit_code"] == 0 for row in m["final_gates"])
total = ignored = 0
audits = {}
for gate, expected in m["rust_tests"].items():
    name = gate
    log = gzip.decompress((here / (name + ".log.gz")).read_bytes()).decode()
    assert "sorryAx" not in log and "test result: FAILED" not in log, gate
    assert ("test result: ok." if gate == "ht" else "certification gate passed") in log[-1500:], gate
    rows = re.findall(r"test result: ok\. (\d+) passed; (\d+) failed; (\d+) ignored", log)
    actual = dict(zip(["passed", "failed", "ignored"], [sum(int(r[i]) for r in rows) for i in range(3)]))
    actual["batches"] = len(rows)
    assert actual == expected and actual["failed"] == 0, gate
    total += actual["passed"]
    ignored += actual["ignored"]
    for name, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S):
        audits[name] = [x.strip() for x in a.split(",") if x.strip()]
assert total == m["total_test_executions"] == 681
assert ignored == m["ignored_executions"] == 2
assert audits == m["axiom_audits"] and len(audits) == 2820
assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in audits.values())
whole = []
for gate in m["rust_tests"]:
    log = gzip.decompress((here / (gate + ".log.gz")).read_bytes()).decode()
    whole.extend([list(x) for x in re.findall(r"PROJECT_AXIOM_AUDIT checked=(\d+) allowed=\[([^]]*)\]", log)])
assert whole == m["whole_project_audits"] and whole
assert all(set(a.strip() for a in axs.split(",")) <= {"propext", "Classical.choice", "Quot.sound"} for _, axs in whole)
for name, tree in m["source_trees"].items():
    assert subprocess.check_output(["git", "rev-parse", m["source_commit"] + ":" + name], cwd=root).decode().strip() == tree
print("Archived source/log hashes verified: all 5 gates pass; 681 passing executions, 2 ignored; 2820 permitted audits")
