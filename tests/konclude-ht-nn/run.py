#!/usr/bin/env python3
"""Run every .ofn in a directory through `km classify --route ht_bridge`
(time and memory limit per run) and through HermiT, and compare
consistency, unsatisfiable classes and the subsumptions between named
classes.  Also counts NN-step firings from the port's NN trace
(KM_HT_NN_TRACE=1, stderr lines starting with `NN-RULE`).

usage: run.py INDIR OUTJSONL [JOBS]
env:   KM (path to km), HERMIT_CP (classpath incl. the compiled Oracle),
       KM_TIMEOUT (s, default 60), KM_MEM_KB (default 4194304)

One JSON line per input: file, km status (ok / timeout / exit code),
km seconds, NN firings, hermit status, verdict (agree / DIFF / skip).
"""
import concurrent.futures as cf
import json
import os
import subprocess
import sys
import time

KM = os.environ.get("KM", "km")
HCP = os.environ.get("HERMIT_CP", "")
TO = int(os.environ.get("KM_TIMEOUT", "60"))
MEM = int(os.environ.get("KM_MEM_KB", str(4 * 1024 * 1024)))


def short(n):
    for sep in ("#", ":"):
        if sep in n:
            n = n.rsplit(sep, 1)[1]
    return n.strip("<>")


def run_km(path):
    env = dict(os.environ)
    env["KM_HT_NN_TRACE"] = "1"
    env["KM_THREADS"] = "1"
    t0 = time.time()
    try:
        p = subprocess.run(
            ["bash", "-c", f'ulimit -v {MEM}; exec "$0" classify --lines --route ht_bridge "$1"', KM, path],
            capture_output=True, text=True, timeout=TO, env=env,
        )
    except subprocess.TimeoutExpired as e:
        err = e.stderr.decode(errors="replace") if isinstance(e.stderr, bytes) else (e.stderr or "")
        return {"status": "timeout", "secs": TO, "nn": err.count("NN-RULE"),
                "conv": err.count("new nominal")}
    dt = time.time() - t0
    res = {"status": "ok" if p.returncode == 0 else f"exit{p.returncode}", "secs": round(dt, 2),
           "nn": p.stderr.count("NN-RULE"), "conv": p.stderr.count("new nominal")}
    if p.returncode != 0:
        res["err"] = p.stderr[-400:]
        return res
    cons, subs, unsat = None, set(), set()
    for line in p.stdout.splitlines():
        f = line.split("\t")
        if f[0].startswith("CONSISTENT"):
            cons = f[0].split()[-1] == "1"
        elif f[0] == "SUB":
            subs.add((short(f[1]), short(f[2])))
        elif f[0] == "UNSAT":
            unsat.add(short(f[1]))
        elif f[0].startswith("DROPPED") and f[0].split()[-1] != "0":
            res["dropped"] = f[0]
    res.update(cons=cons, subs=subs, unsat=unsat)
    return res


def run_hermit(path):
    try:
        p = subprocess.run(["java", "-Xmx1g", "-cp", HCP, "Oracle", path],
                           capture_output=True, text=True, timeout=TO)
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    if p.returncode != 0:
        return {"status": f"exit{p.returncode}", "err": p.stderr[-300:]}
    try:
        j = json.loads(p.stdout)
    except json.JSONDecodeError:
        return {"status": "badjson", "err": p.stdout[:300]}
    return {"status": "ok", "cons": j["consistent"],
            "subs": {(a, b) for a, b in j["subsumptions"]}, "unsat": set(j["unsatisfiable"])}


def norm(r):
    if not r["cons"]:
        return (False, frozenset(), frozenset())
    subs = {(a, b) for a, b in r["subs"]
            if a not in r["unsat"] and b not in ("Thing", "Nothing") and a != b
            and a not in ("Thing", "Nothing")}
    return (True, frozenset(subs), frozenset(r["unsat"] - {"Nothing"}))


def one(path):
    k = run_km(path)
    h = run_hermit(path)
    out = {"file": os.path.basename(path), "km": k["status"], "secs": k["secs"], "nn": k["nn"],
           "conv": k["conv"], "hermit": h["status"]}
    if "err" in k:
        out["km_err"] = k["err"]
    if "dropped" in k:
        out["dropped"] = k["dropped"]
    if k["status"] == "ok" and h["status"] == "ok":
        a, b = norm(k), norm(h)
        out["verdict"] = "agree" if a == b else "DIFF"
        if a != b:
            out["km_ans"] = [a[0], sorted(a[1]), sorted(a[2])]
            out["hermit_ans"] = [b[0], sorted(b[1]), sorted(b[2])]
    else:
        out["verdict"] = "skip"
    return out


def main():
    d, outp = sys.argv[1], sys.argv[2]
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    files = sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(".ofn"))
    with open(outp, "w") as fo, cf.ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(one, files):
            fo.write(json.dumps(r) + "\n")
            fo.flush()


if __name__ == "__main__":
    main()
