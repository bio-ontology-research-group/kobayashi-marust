#!/usr/bin/env python3
"""Speed of the translated ELC loop vs KM_ELC_LEGACY_LOOP=1 (serial, KM_ELC_PAR_CTX=0).

Phase 1: largest corpus files, new loop; kill early when the route is not elc.
Phase 2: for the first N elc-routed files, alternate new/legacy runs.
Output: one JSON line per run in bench.jsonl.
"""
import json, os, re, subprocess, sys, time, signal

KM = "/mnt/data1/leechuck/km-work/opt/el-bench/km"
CORPUS = "/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files"
OUT = os.path.expanduser("~/tmp/el-refine/bench.jsonl")
WORK = os.path.expanduser("~/tmp/el-refine/benchwork")
os.makedirs(WORK, exist_ok=True)
LIMIT = 120
NWANT = int(sys.argv[1]) if len(sys.argv) > 1 else 20
NSCAN = int(sys.argv[2]) if len(sys.argv) > 2 else 120


def run(path, legacy, early_kill):
    env = dict(os.environ, KM_TIMING="1", KM_ELC_TIMING="1", KM_ELC_PAR_CTX="0",
               TMPDIR=WORK)
    if legacy:
        env["KM_ELC_LEGACY_LOOP"] = "1"
    else:
        env.pop("KM_ELC_LEGACY_LOOP", None)
    outp = os.path.join(WORK, "out.txt")
    t0 = time.time()
    p = subprocess.Popen(["taskset", "-c", "12-23", KM, "classify", path],
                         stdout=open(outp, "wb"), stderr=subprocess.PIPE, env=env,
                         start_new_session=True)
    route, sat, killed, lines = None, [], False, []
    for raw in p.stderr:
        line = raw.decode(errors="replace").rstrip()
        lines.append(line)
        m = re.search(r"frontend done .* route=(\S+)", line)
        if m:
            route = m.group(1)
            if early_kill and route != "elc":
                os.killpg(p.pid, signal.SIGKILL); killed = True; break
        m = re.search(r"KM_ELC_TIMING saturate=([0-9.]+)s", line)
        if m:
            sat.append(float(m.group(1)))
        if time.time() - t0 > LIMIT:
            os.killpg(p.pid, signal.SIGKILL); killed = True; break
    try:
        p.wait(timeout=max(1, LIMIT - (time.time() - t0)))
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); killed = True; p.wait()
    wall = time.time() - t0
    return dict(file=os.path.basename(path), legacy=legacy, route=route,
                saturate=sat, wall=round(wall, 2), rc=p.returncode, killed=killed,
                out_bytes=os.path.getsize(outp), out_md5=subprocess.run(
                    ["md5sum", outp], capture_output=True, text=True).stdout.split()[0],
                tail=lines[-3:] if p.returncode not in (0, None) else [])


files = sorted((os.path.join(CORPUS, f) for f in os.listdir(CORPUS)),
               key=os.path.getsize, reverse=True)[:NSCAN]
elc = []
done = {}
if os.path.exists(OUT):
    for l in open(OUT):
        r = json.loads(l)
        if r.get("phase") == 1:
            done[r["file"]] = r
for r in done.values():
    if r["route"] == "elc" and not r["killed"] and r["saturate"]:
        elc.append(os.path.join(CORPUS, r["file"]))
with open(OUT, "a") as fo:
    for f in files:
        if len(elc) >= NWANT:
            break
        if os.path.basename(f) in done:
            continue
        r = run(f, False, True)
        r["phase"] = 1
        fo.write(json.dumps(r) + "\n"); fo.flush()
        if r["route"] == "elc" and not r["killed"] and r["saturate"]:
            elc.append(f)
    for f in elc:
        for legacy in (True, False, True):
            r = run(f, legacy, False)
            r["phase"] = 2
            fo.write(json.dumps(r) + "\n"); fo.flush()
