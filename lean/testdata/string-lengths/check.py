#!/usr/bin/env python3
"""Bounded native controls; --before expects the new length-facet fixtures to decline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument("binary", type=Path)
parser.add_argument("--before", action="store_true")
parser.add_argument("--timeout", type=float, default=30)
parser.add_argument("--cpu", type=int, default=6)
args = parser.parse_args()
binary = args.binary.resolve()
root = Path(__file__).resolve().parent


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (6 * 1024**3, 6 * 1024**3))


digest = hashlib.file_digest(binary.open("rb"), "sha256").hexdigest()
print(json.dumps({"binary": str(binary), "sha256": digest, "before": args.before,
                  "timeout_seconds": args.timeout, "address_limit_bytes": 6 * 1024**3}), flush=True)
failed = False
for row in (root / "expected.tsv").read_text().splitlines():
    if not row or row.startswith("#"):
        continue
    name, expected, category = row.split("\t")
    if args.before and category == "new":
        expected = "declined"
    started = time.monotonic()
    try:
        run = subprocess.run(["taskset", "-c", str(args.cpu), str(binary), "--procedure",
                              "sriqd-kb", str(root / name)], text=True, capture_output=True,
                             timeout=args.timeout, preexec_fn=limits,
                             env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_STACK_SIZE_KB="65536",
                                      MALLOC_ARENA_MAX="2"))
        if run.returncode == 3 and "outside the supported sub-theory" in run.stderr:
            actual = "declined"
        elif run.returncode == 3 and "parse rejected: bad facet:" in run.stderr:
            actual = "parse-rejected"
        elif run.returncode == 0:
            payload = json.loads(run.stdout)
            assert payload["format"] == "owl-consistency-v1"
            assert isinstance(payload["consistent"], bool)
            actual = str(payload["consistent"]).lower()
        else:
            actual = "failure"
        record = {"file": name, "expected": expected, "actual": actual,
                  "exit_code": run.returncode, "stdout": run.stdout, "stderr": run.stderr}
    except (subprocess.TimeoutExpired, ValueError, KeyError, AssertionError) as exc:
        actual = "failure"
        record = {"file": name, "expected": expected, "actual": actual, "error": str(exc)}
    record["elapsed_seconds"] = round(time.monotonic() - started, 6)
    record["pass"] = actual == expected
    failed |= not record["pass"]
    print(json.dumps(record), flush=True)
stable = hashlib.file_digest(binary.open("rb"), "sha256").hexdigest() == digest
print(json.dumps({"binary_unchanged": stable}), flush=True)
raise SystemExit(1 if failed or not stable else 0)
