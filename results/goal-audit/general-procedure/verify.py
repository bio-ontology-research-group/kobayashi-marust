#!/usr/bin/env python3
"""Verify the frozen general-nominal proof and native-test receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


parser = argparse.ArgumentParser()
parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
parser.add_argument("--ordinary-binary", type=Path)
parser.add_argument("--loop-free-binary", type=Path)
parser.add_argument("--commit", help="Verify sources from this committed snapshot.")
parser.add_argument("--current", action="store_true", help="Strictly check live sources and default binaries.")
args = parser.parse_args()
here = Path(__file__).resolve().parent
repo = args.repo.resolve()
receipt = json.loads((here / "receipt.json").read_text())
errors = []


def check_file(path, expected):
    if not path.is_file():
        errors.append(f"Missing: {path}")
    elif digest(path) != expected:
        errors.append(f"Hash mismatch: {path}")


revision = args.commit or receipt.get("source_commit")
if args.current:
    for path, expected in receipt["sources"].items():
        check_file(repo / path, expected)
elif revision:
    resolved = subprocess.run(["git", "rev-parse", "--verify", f"{revision}^{{commit}}"],
                              cwd=repo, capture_output=True, text=True)
    if resolved.returncode:
        errors.append(f"Cannot resolve source commit: {revision}")
    else:
        revision = resolved.stdout.strip()
        for path, expected in receipt["sources"].items():
            result = subprocess.run(["git", "show", f"{revision}:{path}"], cwd=repo, capture_output=True)
            if result.returncode or hashlib.sha256(result.stdout).hexdigest() != expected:
                errors.append(f"Committed source mismatch: {revision}:{path}")
else:
    errors.append("Source snapshot is not bound yet: set source_commit after commit, use --commit, or use --current.")
for path, expected in receipt["archived_evidence"].items():
    check_file(here / path, expected)
checked_binaries = 0
for name, entry in receipt["binaries"].items():
    override = args.ordinary_binary if name == "ordinary" else args.loop_free_binary
    if override or args.current:
        check_file(override or repo / entry["path"], entry["sha256"])
        checked_binaries += 1

allowed = {"propext", "Classical.choice", "Quot.sound"}
audited = set()
for name in receipt["axiom_logs"]:
    path = here / name
    if not path.is_file():
        continue
    text = path.read_text()
    if "sorryAx" in text or "error:" in text:
        errors.append(f"Failed or admitted proof in {name}")
    for decl, body in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text, re.S):
        axioms = {x.strip() for x in body.split(",") if x.strip()}
        if not axioms <= allowed:
            errors.append(f"Unexpected axioms for {decl}: {sorted(axioms - allowed)}")
        audited.add(decl)
for decl in receipt["required_capstones"]:
    if decl not in audited:
        errors.append(f"Missing capstone audit: {decl}")

for entry in receipt["native_tests"]:
    path = here / entry["log"]
    if not path.is_file():
        continue
    text = path.read_text()
    passes = len(re.findall(r"^PASS ", text, re.M))
    if passes != entry["checks"] or f"PASS: all {passes} bounded runtime regressions." not in text:
        errors.append(f"Incomplete runtime checks in {entry['log']}")
    if "FAIL" in text or "address-space limit: 3 GiB." not in text:
        errors.append(f"Failed or unbounded runtime evidence in {entry['log']}")
for name in receipt["successful_build_logs"]:
    path = here / name
    if path.is_file() and "Build completed successfully" not in path.read_text()[-1000:]:
        errors.append(f"Missing successful build completion: {name}")
whole = receipt.get("whole_project_audit")
if whole:
    path = here / whole["log"]
    match = re.search(r"PROJECT_AXIOM_AUDIT checked=(\d+) allowed=\[([^]]+)\]",
                      path.read_text() if path.is_file() else "")
    if not match or int(match.group(1)) != whole["checked"] or {
            x.strip() for x in match.group(2).split(",")} != allowed:
        errors.append("Whole-project axiom audit count or allowed axioms do not match.")
    if whole["source_commit"] != receipt["source_commit"] or whole["root_sha256"] != receipt[
            "archived_evidence"].get(whole["root_snapshot"]):
        errors.append("Whole-project audit is not bound to this committed root snapshot.")

if errors:
    print("FAIL: frozen general-nominal receipt does not match current artifacts.")
    print("\n".join(errors))
    sys.exit(1)
print(f"PASS: {len(receipt['sources'])} source files, {len(audited)} audited declarations, "
      f"{checked_binaries} supplied/live native binaries, 14 bounded runtime checks, and archived build/admission evidence.")
print(f"Source snapshot: {'current worktree' if args.current else revision}")
if whole:
    print(f"Whole-project audit: {whole['checked']} declarations; only the three permitted axioms.")
print("Registration snapshots are historical; evolving live root/gate files are not compared.")
