#!/usr/bin/env python3
"""Plain vs certified (--el-front-checker) km classify on the corpus files:
alternating runs, cores 12-23, 600 s limit; md5 of the outputs; one JSON
line per run to OUT."""
import json, os, subprocess, sys, time, hashlib
W = "/mnt/data1/leechuck/km-work/el-front"
CORPUS = "/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files"
KM, CHECK, OUT, REPS = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
files = sys.argv[5:] or open(W + "/files33.txt").read().split()
os.makedirs(W + "/run", exist_ok=True)
def run(cert, f):
    outp = W + "/run/out-%s.txt" % ("cert" if cert else "plain")
    env = dict(os.environ, TMPDIR=W + "/run", KM_ELC_TIMING="1")
    args = ["taskset", "-c", "12-23", KM, "classify"] + (["--el-front-checker", CHECK] if cert else []) + [os.path.join(CORPUS, f)]
    t0 = time.time()
    try:
        p = subprocess.run(args, stdout=open(outp, "wb"), stderr=subprocess.PIPE, env=env, timeout=600)
        rc, err = p.returncode, p.stderr.decode(errors="replace")
    except subprocess.TimeoutExpired:
        rc, err = None, ""
    wall = time.time() - t0
    h = hashlib.md5(open(outp, "rb").read()).hexdigest()
    info = [l[:300] for l in err.splitlines() if "elfront" in l or "KM_ELFRONT" in l or "certified EL" in l]
    return dict(file=f, mode="cert" if cert else "plain", rc=rc, wall=round(wall, 3), md5=h, info=info)
with open(OUT, "a") as log:
    for f in files:
        for rep in range(REPS):
            for cert in (False, True):
                r = run(cert, f); r["rep"] = rep
                log.write(json.dumps(r) + "\n"); log.flush()
                print(f, r["mode"], r["rc"], r["wall"], flush=True)
