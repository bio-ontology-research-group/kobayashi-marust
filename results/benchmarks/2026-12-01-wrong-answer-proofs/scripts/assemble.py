#!/usr/bin/env python3
"""Copy the small, durable files of every witness into the results directory.

  assemble.py ROUND1_DIR ROUND2_DIR OUT_WITNESSES_DIR

A round-2 directory (second justification oracle and seven checkers) replaces the round-1
files it contains; the round-1 files are kept under round1/ when replaced.
"""
import json, shutil, sys
from pathlib import Path

r1, r2, out = map(Path, sys.argv[1:4])
KEEP = ["witness.tsv", "source.sha256", "J.ofn", "J.tsv", "query.ofn", "checks.tsv", "justify-attempts.tsv",
        "stats-justify.tsv", "el-violations.tsv", "lean.tsv", "derivation.txt", "handproof.txt", "status", "factpp.stderr", "model.json", "km-explain.json"]
RKEEP = ["S.ofn", "S.tsv", "query.ofn", "stats-reduce.tsv", "status", "checks.tsv", "model.json"]


def copy(src, dst):
    dst.mkdir(parents=True, exist_ok=True)
    for f in KEEP:
        if (src / f).exists() and (src / f).stat().st_size < 3_000_000:
            shutil.copy2(src / f, dst / f)
    if (src / "var" / "index.tsv").exists():
        (dst / "var").mkdir(exist_ok=True); shutil.copy2(src / "var" / "index.tsv", dst / "var" / "index.tsv")
    m = src / "ext-model.jsonl"
    if m.exists():
        with open(m) as fh:
            head = fh.readline()
        (dst / "ext-model-header.json").write_text(head)
    for r in sorted(src.glob("reduce-*")):
        d = dst / r.name; d.mkdir(exist_ok=True)
        for f in RKEEP:
            if (r / f).exists() and (r / f).stat().st_size < 3_000_000:
                shutil.copy2(r / f, d / f)
        if (r / "ext-model.jsonl").exists():
            with open(r / "ext-model.jsonl") as fh:
                (d / "ext-model-header.json").write_text(fh.readline())


for w in sorted(p for p in r1.iterdir() if p.is_dir()):
    dst = out / w.name
    if dst.exists():
        shutil.rmtree(dst)
    copy(w, dst)
    if (r2 / w.name).exists():
        keep = dst / "round1"
        newj = (r2 / w.name / "J.ofn").exists()
        for f in KEEP:
            stale = newj and f in ("lean.tsv", "derivation.txt", "el-violations.tsv", "stats-justify.tsv", "justify-attempts.tsv")
            if (dst / f).exists() and ((r2 / w.name / f).exists() or stale):
                keep.mkdir(exist_ok=True); shutil.move(str(dst / f), keep / f)
        copy(r2 / w.name, dst)
print(len(list(out.iterdir())), "witness directories")
