#!/usr/bin/env python3
"""Speed and output identity of two km binaries on flat_nf1-routed files.

Usage: bench_flat.py OLD NEW FILE... where OLD/NEW is a km path optionally
followed by @VAR=VALUE,VAR=VALUE (extra environment); alternates old/new,
two runs each, 120 s limit, cores 12-23. One JSON line per run in
$BENCH_OUT (default ~/tmp/el-refine/bench-flat.jsonl).
"""
import json, os, subprocess, sys, time, hashlib

CORPUS = "/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files"
OUT = os.environ.get("BENCH_OUT", os.path.expanduser("~/tmp/el-refine/bench-flat.jsonl"))
WORK = os.path.expanduser("~/tmp/el-refine/benchflat")
os.makedirs(WORK, exist_ok=True)
LIMIT = 120
old, new, files = sys.argv[1], sys.argv[2], sys.argv[3:]


def run(spec, tag, path):
    km, _, extra = spec.partition("@")
    outp = os.path.join(WORK, f"out-{tag}.txt")
    env = dict(os.environ, TMPDIR=WORK)
    for kv in filter(None, extra.split(",")):
        k, _, v = kv.partition("=")
        env[k] = v
    t0 = time.time()
    try:
        p = subprocess.run(["taskset", "-c", "12-23", km, "classify", path],
                           stdout=open(outp, "wb"), stderr=subprocess.DEVNULL,
                           env=env, timeout=LIMIT)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        rc = None
    wall = time.time() - t0
    h = hashlib.md5(open(outp, "rb").read()).hexdigest()
    return dict(file=os.path.basename(path), bin=tag, wall=round(wall, 3), rc=rc, md5=h)


with open(OUT, "a") as log:
    for f in files:
        path = os.path.join(CORPUS, f)
        for rep in range(2):
            for km, tag in ((old, "old"), (new, "new")):
                r = run(km, tag, path)
                r["rep"] = rep
                log.write(json.dumps(r) + "\n"); log.flush()
