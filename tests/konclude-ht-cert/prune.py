#!/usr/bin/env python3
"""Keep only the fixpoint files of a KM_HT_CERT_DIR that separate a needed pair.

usage: prune.py CLASSIFICATION.json CERTDIR [COPIES]

Needed facts of the negative half (`checkNeg`): for every class `a` published
satisfiable, an element in `a`, and for every source class `b` not published
above `a` (transitively, as the Lean decoder reads it), an element in `a` and
not in `b`. A file is kept when one of its elements covers a fact that fewer
than COPIES kept files (default 2) cover; files are visited in writing order.
Classes that occur in no element are ignored (the checker reports them).
The script is untrusted: it only deletes files, so it can make the checker
reject more, never accept something false. Prints kept/total files and bytes.
"""
import json, os, sys


def main():
    cl = json.load(open(sys.argv[1]))
    d = sys.argv[2]
    copies = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    files = sorted(f for f in os.listdir(d) if f.endswith(".jsonl"))
    types = []          # per file: set of frozensets
    names = {}
    for f in files:
        ts = set()
        with open(os.path.join(d, f)) as fh:
            for line in fh:
                if '"kind":"element"' not in line.replace(" ", ""):
                    continue
                r = json.loads(line)
                t = frozenset(names.setdefault(c, len(names)) for c in r["classes"])
                ts.add(t)
        types.append(ts)
    n = len(names)
    inv = {v: k for k, v in names.items()}
    sup = {i: set() for i in range(n)}
    for a, b in cl.get("subsumptions", []):
        if a in names and b in names:
            sup[names[a]].add(names[b])
    # transitive closure (the decoder reads rows as reachability)
    changed = True
    while changed:
        changed = False
        for a in range(n):
            new = set(sup[a])
            for b in list(sup[a]):
                new |= sup[b]
            new.discard(a)
            if new != sup[a]:
                sup[a] = new
                changed = True
    unsat = set(names[u] for u in cl.get("unsatisfiable", []) if u in names)
    full = (1 << n) - 1
    # remaining[a][c]: bitmask of b still to separate from a with c more copies
    need = {}
    for a in range(n):
        if a in unsat:
            continue
        mask = full & ~(1 << a)
        for b in sup[a]:
            mask &= ~(1 << b)
        need[a] = [mask] * copies
    wit = {a: copies for a in need}
    kept = 0
    kb = tot = 0
    for f, ts in zip(files, types):
        p = os.path.join(d, f)
        size = os.path.getsize(p)
        tot += size
        useful = False
        for t in ts:
            tm = 0
            for c in t:
                tm |= 1 << c
            for a in t:
                if a not in need:
                    continue
                if wit[a] > 0:
                    useful = True
                for k in range(copies):
                    if need[a][k] & ~tm:
                        useful = True
                        break
        if not useful:
            os.remove(p)
            continue
        kept += 1
        kb += size
        for t in ts:
            tm = 0
            for c in t:
                tm |= 1 << c
            for a in t:
                if a not in need:
                    continue
                wit[a] = max(0, wit[a] - 1)
                # one copy of each newly covered bit
                cov = ~tm
                for k in range(copies):
                    hit = need[a][k] & cov
                    need[a][k] &= ~hit
                    cov &= ~hit
    print(f"kept {kept} of {len(files)} files, {kb//1024} of {tot//1024} KiB")


if __name__ == "__main__":
    main()
