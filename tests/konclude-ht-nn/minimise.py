#!/usr/bin/env python3
"""Shrink an .ofn input, one axiom at a time, while `km classify --route
ht_bridge` still fails to answer within LIMIT seconds (timeout, or a
non-zero exit that is not an encoder defer).

usage: minimise.py IN.ofn OUT.ofn [LIMIT]
env:   KM (path to km), KM_MEM_KB (virtual-memory limit per run),
       NN_CAUSED=1: also require that the run with the NN step switched off
       (KM_HT_NO_NN_RULE=1) answers within LIMIT, so the NN step is the cause;
       WRONG_SUB="A B": instead keep inputs where km answers but does not
       list A ⊑ B while HermiT (HERMIT_CP, compiled Oracle) entails it
"""
import json
import os
import subprocess
import sys

KM = os.environ.get("KM", "km")
MEM = int(os.environ.get("KM_MEM_KB", str(16 * 1024 * 1024)))


def split(path):
    lines = open(path).read().splitlines()
    head, axioms = [], []
    for ln in lines:
        if ln.startswith(("Prefix(", "Ontology(", "Declaration(")) or ln.strip() == ")":
            continue
        axioms.append(ln)
    head = [ln for ln in lines if ln.startswith(("Prefix(", "Ontology(", "Declaration("))]
    return head, axioms


def write(path, head, axioms):
    with open(path, "w") as f:
        f.write("\n".join(head + axioms + [")"]) + "\n")


def wrong_sub(path, limit, a, b):
    env = dict(os.environ, KM_THREADS="1")
    try:
        p = subprocess.run(
            ["bash", "-c", f'ulimit -v {MEM}; exec "$0" classify --lines --route ht_bridge "$1"', KM, path],
            capture_output=True, text=True, timeout=limit, env=env)
    except subprocess.TimeoutExpired:
        return False
    if p.returncode != 0 or f"SUB\t:{a}\t:{b}" in p.stdout or "CONSISTENT 0" in p.stdout:
        return False
    h = subprocess.run(["java", "-Xmx1g", "-cp", os.environ["HERMIT_CP"], "Oracle", path],
                       capture_output=True, text=True, timeout=120)
    if h.returncode != 0:
        return False
    j = json.loads(h.stdout)
    return j["consistent"] and ([a, b] in j["subsumptions"] or a in j["unsatisfiable"])


def fails(path, limit):
    if os.environ.get("WRONG_SUB"):
        a, b = os.environ["WRONG_SUB"].split()
        return wrong_sub(path, limit, a, b)
    if os.environ.get("NN_CAUSED") == "1" and run_fails(path, limit, {"KM_HT_NO_NN_RULE": "1"}):
        return False
    return run_fails(path, limit, {})


def run_fails(path, limit, extra):
    env = dict(os.environ, KM_THREADS="1", **extra)
    try:
        p = subprocess.run(
            ["bash", "-c", f'ulimit -v {MEM}; exec "$0" classify --lines --route ht_bridge "$1"', KM, path],
            capture_output=True, text=True, timeout=limit, env=env)
    except subprocess.TimeoutExpired:
        return True
    if p.returncode == 0:
        return False
    return "encoder" not in p.stderr and "cannot express" not in p.stderr


def main():
    src, out = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    head, axioms = split(src)
    tmp = out + ".try.ofn"
    write(tmp, head, axioms)
    assert fails(tmp, limit), "input does not fail"
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(axioms):
            cand = axioms[:i] + axioms[i + 1:]
            write(tmp, head, cand)
            if fails(tmp, limit):
                axioms = cand
                changed = True
                print(f"dropped; {len(axioms)} axioms left", flush=True)
                write(out, head, axioms)
            else:
                i += 1
    write(out, head, axioms)
    os.remove(tmp)
    print("\n".join(axioms))


if __name__ == "__main__":
    main()
