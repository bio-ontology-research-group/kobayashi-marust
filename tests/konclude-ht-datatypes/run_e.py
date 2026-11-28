#!/usr/bin/env python3
"""Run the probes of DIR through `km classify --lines` on the bridge route
(`--route ht_bridge`) and on the default route, and through HermiT; compare
consistency, unsatisfiable classes and subsumptions between named classes.

usage: run_e.py DIR OUTJSONL
env:   KM (path to km), HERMIT_CP (classpath incl. the compiled Oracle),
       KM_TIMEOUT (s, default 60)
"""
import json, os, subprocess, sys

KM = os.environ.get("KM", "km")
HCP = os.environ.get("HERMIT_CP", "")
TO = int(os.environ.get("KM_TIMEOUT", "60"))


def short(n):
    for sep in ("#", ":"):
        if sep in n:
            n = n.rsplit(sep, 1)[1]
    return n.strip("<>")


def run_km(path, route):
    env = dict(os.environ, KM_THREADS="1")
    args = [KM, "classify", "--lines"] + (["--route", route] if route else []) + [path]
    try:
        p = subprocess.run(args, capture_output=True, text=True, timeout=TO, env=env)
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    if p.returncode != 0:
        return {"status": f"exit{p.returncode}", "err": p.stderr[-400:]}
    cons, subs, unsat, extra = None, set(), set(), []
    for line in p.stdout.splitlines():
        f = line.split("\t")
        if f[0].startswith("CONSISTENT"):
            cons = f[0].split()[-1] == "1"
        elif f[0] == "SUB":
            subs.add((short(f[1]), short(f[2])))
        elif f[0] == "UNSAT":
            unsat.add(short(f[1]))
        else:
            extra.append(line)
    return {"status": "ok", "cons": cons, "subs": subs, "unsat": unsat, "extra": extra[:6],
            "stderr": p.stderr[-300:]}


def run_hermit(path):
    try:
        p = subprocess.run(["java", "-Xmx1g", "-cp", HCP, "Oracle", path],
                           capture_output=True, text=True, timeout=TO)
    except subprocess.TimeoutExpired:
        return {"status": "timeout"}
    if p.returncode != 0:
        return {"status": f"exit{p.returncode}", "err": p.stderr[-300:]}
    j = json.loads(p.stdout)
    return {"status": "ok", "cons": j["consistent"],
            "subs": {(a, b) for a, b in j["subsumptions"]}, "unsat": set(j["unsatisfiable"])}


def norm(r):
    if not r["cons"]:
        return (False, (), ())
    subs = {(a, b) for a, b in r["subs"]
            if a not in r["unsat"] and b not in ("Thing", "Nothing") and a != b
            and a not in ("Thing", "Nothing")}
    return (True, tuple(sorted(subs)), tuple(sorted(r["unsat"] - {"Nothing"})))


def main():
    d, outp = sys.argv[1], sys.argv[2]
    files = sorted((f for f in os.listdir(d) if f.endswith(".ofn")),
                   key=lambda f: int(''.join(c for c in f if c.isdigit()) or 0))
    with open(outp, "w") as fo:
        for f in files:
            path = os.path.join(d, f)
            h = run_hermit(path)
            out = {"file": f, "hermit": norm(h) if h["status"] == "ok" else h["status"]}
            for name, route in (("bridge", "ht_bridge"), ("default", None)):
                k = run_km(path, route)
                if k["status"] != "ok":
                    out[name] = k
                    continue
                out[name] = norm(k)
                out[name + "_extra"] = k["extra"]
                if h["status"] == "ok":
                    out[name + "_verdict"] = "agree" if norm(k) == norm(h) else "DIFF"
            fo.write(json.dumps(out) + "\n")
            fo.flush()
            print(f, out.get("bridge_verdict"), out.get("default_verdict"), flush=True)


if __name__ == "__main__":
    main()
