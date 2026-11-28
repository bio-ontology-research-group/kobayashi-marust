"""usage: vs_hermit.py KM_LINES_FILE HERMIT_JSON_FILE
Compares KM's --lines answer with the HermiT oracle's JSON (oracle/Oracle.java):
consistency, unsatisfiable classes, and the transitive closure of the
subsumptions between satisfiable named classes. Prints SAME or DIFF lines."""
import json, sys
km = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
h = json.load(open(sys.argv[2]))
strip = lambda c: c.split(":")[-1].split("#")[-1].split("/")[-1]
def closure(pairs):
    s = set(pairs)
    while True:
        n = {(a, d) for a, b in s for c, d in s if b == c and a != d}
        if n <= s:
            return s
        s |= n
kc = not any(l[0] == "CONSISTENT" and l[1] == "0" for l in km)
ku = {strip(l[1]) for l in km if l[0] == "UNSAT"}
ks = closure({(strip(l[1]), strip(l[2])) for l in km if l[0] == "SUB"})
hu = {strip(c) for c in h["unsatisfiable"]}
hs = closure({(strip(a), strip(b)) for a, b in h["subsumptions"]})
drop = lambda s, u: {(a, b) for a, b in s if a not in u and b not in ("Thing",) and a != b}
out = []
if kc != h["consistent"]:
    out.append(f"consistent km={kc} hermit={h['consistent']}")
elif kc:
    if ku != hu:
        out.append(f"unsat km-only={sorted(ku - hu)} hermit-only={sorted(hu - ku)}")
    a, b = drop(ks, ku | hu), drop(hs, ku | hu)
    if a != b:
        out.append(f"sub km-only={sorted(a - b)} hermit-only={sorted(b - a)}")
print("DIFF " + "; ".join(out) if out else "SAME")
