#!/usr/bin/env python3
"""Run the general nominal regressions with explicit resource bounds.

Pass the compiled km-general-nominal-tests executable. This script never
builds or modifies a dependency cache. A timeout/resource failure is a
failed test, never an ontology answer.
"""
import argparse
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument("executable", type=Path)
parser.add_argument("--timeout", type=int, default=60)
parser.add_argument("--cpu", type=int)
parser.add_argument("--checks", type=int, default=8)
args = parser.parse_args()
executable = args.executable.resolve(strict=True)
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_STACK_SIZE_KB="65536", MALLOC_ARENA_MAX="2")


def limits():
    # Lean startup needs more than 2 GiB of address space on this host;
    # 3 GiB bounds enumeration while allowing its normal reservations.
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    affinity = os.sched_getaffinity(0)
    cpu = args.cpu if args.cpu is not None else min(affinity)
    os.sched_setaffinity(0, {cpu})


started = time.monotonic()
try:
    result = subprocess.run(
        [str(executable)],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=args.timeout, preexec_fn=limits,
    )
except subprocess.TimeoutExpired as exc:
    sys.stdout.buffer.write(exc.stdout or b"")
    print(f"FAIL: runtime exceeded {args.timeout} seconds; no semantic result inferred.")
    raise SystemExit(124)
sys.stdout.buffer.write(result.stdout)
sys.stdout.flush()
print(f"Runtime: {time.monotonic() - started:.2f} seconds; address-space limit: 3 GiB.")
if result.returncode != 0:
    print(f"FAIL: checker process exited {result.returncode}; no semantic result inferred.")
    raise SystemExit(1)
passes = result.stdout.count(b"PASS ")
if passes != args.checks:
    raise SystemExit(f"FAIL: expected {args.checks} passing checks, found {passes}.")
print(f"PASS: all {args.checks} bounded runtime regressions.")
