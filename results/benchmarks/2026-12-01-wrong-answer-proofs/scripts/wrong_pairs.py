#!/usr/bin/env python3
"""List every wrong classification answer exactly as correct_solved.py counts it,
plus every consistency-task answer against the consistency majority.

  wrong_pairs.py <results/benchmarks dir> > wrong-pairs.tsv

Columns: suite, ontology, reasoner, task, answer, reference answer, km answer,
diff_against (whose stored answer to diff with: the KM 1.9.0 row when it equals
the reference, else a voter whose answer is the reference).
"""
import csv, collections, sys
from pathlib import Path

B = Path(sys.argv[1])
VOTERS = ["konclude", "hermit", "openllet", "jfact", "factpp", "sequoia", "oxidowl", "rustdl"]
HAND = {"ore_ont_3545", "ore_ont_14551", "ore_ont_9429", "ore_ont_9540", "ore_ont_3794", "ore_ont_1123"}
OTHER = ["konclude", "konclude-head", "rustdl", "openllet", "factpp", "jfact", "sequoia",
         "oxidowl", "elk", "whelk", "hermit"]


def majority(ans):
    v = collections.Counter(ans[x] for x in VOTERS if x in ans).most_common(2)
    if v and v[0][1] >= 2 and (len(v) == 1 or v[0][1] > v[1][1]):
        return v[0][0]
    return None


def emit(suite, task, ans, km_name, hand=frozenset()):
    for o in sorted(ans):
        a = ans[o]
        ref = majority(a)
        if ref is None and o in hand and km_name in a:
            ref = a[km_name]
        if ref is None:
            continue
        km = a.get(km_name, "")
        for rz in OTHER:
            if rz not in a or a[rz] == ref:
                continue
            if km == ref:
                against = km_name
            else:
                against = next(x for x in VOTERS if a.get(x) == ref and x != rz)
            print("\t".join([suite, o, rz, task, a[rz], ref, km, against]))


print("\t".join(["suite", "ontology", "reasoner", "task", "answer", "reference", "km_answer", "diff_against"]))
# ORE pool
cls, con = collections.defaultdict(dict), collections.defaultdict(dict)
for r in csv.DictReader(open(B / "2026-12-01-competitors" / "per-input.csv")):
    if r["outcome"] != "solved":
        continue
    (cls if r["task"] == "classification" else con)[r["ontology"]][r["reasoner"]] = r["answer"]
for o, a in cls.items():   # KM has no consistency-only call: its classification verdict
    if "km-head" in a:
        con[o]["km-head"] = a["km-head"].split(":")[0]
emit("ore", "classification", cls, "km-head", HAND)
emit("ore", "consistency", con, "km-head", HAND & {"ore_ont_3545", "ore_ont_1123"})
# random suite
cls, con = collections.defaultdict(dict), collections.defaultdict(dict)
R = B / "2026-12-01-random"
for r in csv.DictReader(open(R / "per-input.csv")):
    if r["cls_status"] == "solved":
        cls[r["ontology"]][r["reasoner"]] = r["cls_answer"]
    if r["con_status"] == "solved":
        con[r["ontology"]][r["reasoner"]] = r["con_answer"]
for r in csv.DictReader(open(B / "2026-12-02-v1.9.0-fix-rerun" / "random" / "per-input.tsv"), delimiter="\t"):
    if r["cls_status"] == "solved":
        cls[r["ontology"]][r["reasoner"]] = r["cls_answer"]
        con[r["ontology"]][r["reasoner"]] = r["cls_answer"].split(":")[0]
emit("random", "classification", cls, "km-1.9.0-fix")
emit("random", "consistency", con, "km-1.9.0-fix")
