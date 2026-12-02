#!/usr/bin/env python3
"""Correctly solved counts for the random-ontology suite (classification).
Reference = majority of the independent voters (>= 2 votes, more than any
other answer). Inputs without a majority have no reference; answers there are
'unconfirmed', never counted as correct. Adds the final KM 1.9.0 rows from
../2026-12-02-v1.9.0-fix-rerun/random/per-input.tsv and the KM 1.9.1 rows from
../2026-12-02-v1.9.1-rerun/random/per-input.tsv."""
import csv, collections, statistics
from pathlib import Path
here = Path(__file__).resolve().parent
VOTERS = ["konclude", "hermit", "openllet", "jfact", "factpp", "sequoia", "oxidowl", "rustdl"]
ans = collections.defaultdict(dict); onts = set()
for r in csv.DictReader(open(here / "per-input.csv")):
    onts.add(r["ontology"])
    if r["cls_status"] == "solved":
        ans[r["ontology"]][r["reasoner"]] = (r["cls_answer"], float(r["cls_wall_s"]))
for fix, keep in ((here.parent / "2026-12-02-v1.9.0-fix-rerun" / "random" / "per-input.tsv", None),
                  (here.parent / "2026-12-02-v1.9.1-rerun" / "random" / "per-input.tsv", ("km-1.9.1", "km-owlapi-1.9.1"))):
  for r in csv.DictReader(open(fix), delimiter="\t"):
    if r["cls_status"] == "solved" and (keep is None or r["reasoner"] in keep):
        ans[r["ontology"]][r["reasoner"]] = (r["cls_answer"], float(r["cls_wall_s"]))
ref = {}
for o in onts:
    v = collections.Counter(ans[o][x][0] for x in VOTERS if x in ans[o]).most_common(2)
    if v and v[0][1] >= 2 and (len(v) == 1 or v[0][1] > v[1][1]):
        ref[o] = v[0][0]
names = sorted({rz for o in onts for rz in ans[o]})
print(f"# Correctly solved, random suite ({len(onts)} inputs, {len(ref)} with a majority reference)\n")
print("| reasoner | correctly solved | wrong | unconfirmed | median time (s) | total time (s) |")
print("|---|---:|---:|---:|---:|---:|")
rows = []
for rz in names:
    c = w = u = 0; t = []
    for o in onts:
        if rz not in ans[o]: continue
        a, s = ans[o][rz]
        if o not in ref: u += 1
        elif a == ref[o]: c += 1; t.append(s)
        else: w += 1
    rows.append((c, rz, w, u, statistics.median(t) if t else 0, sum(t)))
for c, rz, w, u, m, tot in sorted(rows, reverse=True):
    print(f"| {rz} | {c} | {w} | {u} | {m:.2f} | {tot:,.0f} |")
