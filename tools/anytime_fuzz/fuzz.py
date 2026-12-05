#!/usr/bin/env python3
"""Anytime fuzz with the test hook KM_ANYTIME_TEST_STOP_AFTER=N.
Usage: fuzz.py KM FIRST_SEED LAST_SEED OUT.jsonl [JOBS]
For each seed: generate an ontology, take the unlimited auto answer as the
reference, then run forced CB and tableau routes (and auto) stopped after the
N-th snapshot write for several N, and check every partial row and every
consistency claim against the reference."""
import json, os, random, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

KM, first, last, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 48
HERE = os.path.dirname(os.path.abspath(__file__))
ONTS = os.environ.get("FUZZ_ONTS", os.path.join(os.getcwd(), "onts"))
TMP = os.environ.get("TMPDIR", os.path.join(os.getcwd(), "tmp"))
os.makedirs(ONTS, exist_ok=True)
os.makedirs(TMP, exist_ok=True)
ENV0 = {k: v for k, v in os.environ.items() if not k.startswith("KM_")}
ENV0["TMPDIR"] = TMP
CB = ["cb_plain8", "cb_absorb8", "cb_trigger8", "cb_plain1"]
NOTE = re.compile(r"engine snapshots: CB (\d+), tableau (\d+), ignored (\d+), new rows (\d+)(, consistency established)?")

def run(args, env=None, timeout=120):
    t0 = time.time()
    try:
        p = subprocess.run([KM, "classify", "--lines"] + args, capture_output=True, env=env or ENV0, timeout=timeout)
        return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace"), time.time() - t0
    except subprocess.TimeoutExpired:
        return "timeout", "", "", time.time() - t0

def parse(text):
    cons, subs, unsat, mark = None, set(), set(), None
    for line in text.splitlines():
        if line.startswith("CONSISTENT "): cons = line.split()[1]
        elif line.startswith("SUB\t"): subs.add(tuple(line.split("\t")[1:3]))
        elif line.startswith("UNSAT\t"): unsat.add(line.split("\t")[1])
        elif line == "COMPLETE" or line.startswith("INCOMPLETE"): mark = line
    return cons, subs, unsat, mark

def one(seed):
    ont = os.path.join(ONTS, f"f{seed}.ofn")
    subprocess.run([sys.executable, os.path.join(HERE, "gen.py"), str(seed), ont], check=True)
    rec = {"seed": seed}
    rc, ref, _, t = run([ont], timeout=60)
    rec["ref_rc"], rec["ref_s"] = rc, round(t, 3)
    if rc != 0:
        return rec
    fc, fs, fu, _ = parse(ref)
    rec["ref"] = {"consistent": fc, "subs": len(fs), "unsat": len(fu)}
    R = random.Random(seed * 7919)
    routes = [R.choice(CB), "ht_bridge", "auto"]
    ns = sorted({1, 2, R.randint(3, 6), R.randint(7, 20)})
    rec["runs"] = []
    for route in routes:
        # The route's own unlimited answer (refusal or complete answer).
        urc, uout, _, _ = run(["--route", route, ont], timeout=30)
        for n, stages in [(n, st) for n in ns for st in ("ABCT", "CT")]:
            env = dict(ENV0, KM_ANYTIME_TEST_STOP_AFTER=str(n), KM_ANYTIME_STAGES=stages)
            prc, pout, perr, wall = run(["--route", route, "--time-limit", "1000", ont], env=env, timeout=180)
            pc, ps, pu, mark = parse(pout)
            bad = []
            # A route that refuses at its end may be stopped before it
            # refuses: then the partial answer is published (and checked).
            stopped_first = urc in (2, 3, "timeout") and prc == 0 and (mark or "").startswith("INCOMPLETE")
            if prc != urc and not stopped_first:
                bad.append(f"rc {prc} (unlimited route rc {urc})")
            if prc == 0:
                if fc == "0":
                    if pc == "1": bad.append("claims consistent")
                else:
                    if pc == "0": bad.append("claims inconsistent")
                    ex = sorted(s for s in ps - fs if s[0] not in fu)
                    if ex: bad.append(f"unsound subs {ex[:3]}")
                    if pu - fu: bad.append(f"unsound unsat {sorted(pu - fu)[:3]}")
            m = NOTE.search(perr)
            r = {"route": route, "n": n, "stages": stages, "urc": urc, "rc": prc, "mark": (mark or "")[:10], "cons": pc,
                 "subs": len(ps), "unsat": len(pu), "wall": round(wall, 2), "bad": bad}
            if mark == "COMPLETE" and urc == 0:
                body = [l for l in pout.splitlines() if l != "COMPLETE"]
                r["complete_same"] = body == uout.splitlines()
            if m:
                r["cb"], r["ht"], r["ign"], r["new"] = int(m[1]), int(m[2]), int(m[3]), int(m[4])
                r["ht_cons"] = bool(m[5])
            rec["runs"].append(r)
    return rec

with open(out, "a") as fo, ThreadPoolExecutor(jobs) as ex:
    for rec in ex.map(one, range(first, last + 1)):
        print(json.dumps(rec), file=fo, flush=True)
