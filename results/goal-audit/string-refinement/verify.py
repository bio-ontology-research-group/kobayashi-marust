#!/usr/bin/env python3
"""Verify recorded evidence; optionally replay proofs using an existing dependency cache."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--compile", action="store_true", help="replay the changed datatype proof chain (requires matching current sources)")
parser.add_argument("--current", action="store_true", help="also require the working source to match the historical receipt")
parser.add_argument("--cache", type=Path,
                    default=Path("/mnt/data2/leechuck/km-work/goal-lean-completeness-cache"),
                    help="dependency cache containing build/lib/lean and packages")
parser.add_argument("--build", type=Path, default=root / ".work/string-refinement-replay",
                    help="private output directory (must not contain symlink module outputs)")
parser.add_argument("--toolchain", default="leanprover/lean4:v4.30.0-rc2")
parser.add_argument("--cpu", type=int, default=6)
args = parser.parse_args()

source_commit = "49e2fc45"
count = 0
for line in (here / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    path = root / name
    if name.startswith(("lean/", "docs/")):
        source = subprocess.check_output(["git", "show", f"{source_commit}:{name}"], cwd=root)
        actual = hashlib.sha256(source).hexdigest()
        if args.current or args.compile:
            assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"working source differs from historical receipt: {name}"
    else:
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
    assert actual == digest, f"source/evidence hash mismatch: {name}"
    count += 1

required = {
    "StringRefinement." + name for name in [
        "language_ncname", "signature_profile", "mask_injective", "witness_profile",
        "witness_xml", "witness_injective", "signature_kindSem", "selected_encard",
        "selected_list_encard", "fiber_encard"]
} | {"cellSpec", "evalCell_correct", "oracleSpec_owl"}


def audit(logs):
    text = "\n".join(path.read_text() for path in logs)
    assert "sorryAx" not in text and "error:" not in text
    audited = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text):
        axioms = {atom.strip() for atom in raw.split(",") if atom.strip()}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
        audited.add(name.removeprefix("ContextCalculus.OWL.Datatypes."))
    assert required <= audited, f"missing audits: {required - audited}"


audit(here.glob("*.log"))
native = []
for label in ["before", "after"]:
    path = here / f"native-{label}.jsonl"
    if not path.exists():
        continue
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    cases = [row for row in rows if "pass" in row]
    assert len(cases) == 15 and all(row["pass"] for row in cases), label
    assert rows[-1]["binary_unchanged"], label
    native.append(label)

if args.compile:
    build = args.build.resolve()
    cache = args.cache.resolve()
    output = build / "lib/lean"
    logs = build / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_STACK_SIZE_KB="65536", MALLOC_ARENA_MAX="2")
    env["LEAN_PATH"] = ":".join([str(output), str(cache / "build/lib/lean")] +
                                 [str(p / ".lake/build/lib/lean") for p in (cache / "packages").iterdir()])
    modules = ["StringRefinement", "Cells", "CellsSpec", "CellsEval", "Oracle",
               "StringRefinementCells", "StringRefinementTests", "OracleTests", "OracleStringTests"]
    for name in modules:
        relative = Path("ContextCalculus/OWL/Datatypes") / name
        target = output / relative.with_suffix(".olean")
        assert not target.is_symlink(), f"refusing to overwrite dependency: {target}"
        target.parent.mkdir(parents=True, exist_ok=True)
        with (logs / f"{name}.log").open("w") as log:
            subprocess.run(["taskset", "-c", str(args.cpu), "lean", "+" + args.toolchain,
                            "-j1", "-s65536", "-o", str(target), str(relative.with_suffix(".lean"))],
                           cwd=root / "lean", env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        print(f"compiled {name}", flush=True)
    audit(logs.glob("*.log"))

print(f"verified {count} hashes, {len(required)} required axiom audits, native evidence: {', '.join(native)}")
