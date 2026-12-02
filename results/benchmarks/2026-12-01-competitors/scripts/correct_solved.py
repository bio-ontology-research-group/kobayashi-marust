#!/usr/bin/env python3
"""Count CORRECTLY solved inputs per reasoner on the ORE pool (classification).

An answer (consistency + fingerprint) is correct when it equals the reference
answer of its input:
  1. the majority answer of the independent DL voters (Konclude 0.7.0, HermiT,
     Openllet, JFact, FaCT++, Sequoia, OxidOWL, RustDL): at least two votes and
     more than any other answer; KM and the EL reasoners do not vote; or
  2. where there is no majority, the answer confirmed by a hand check with an
     OWL API justification (README, "Who is right where answers differ").
Inputs with neither have no reference: answers there count as unconfirmed,
never as correct.  Usage: correct_solved.py [per-input.csv] [plugin per-input.csv] [rerun per-input.tsv]
The optional rerun table (2026-12-02-v1.9.1-rerun) adds the KM 1.9.1 command-line row; the
head-to-head table is then against KM 1.9.1.
"""
import csv, statistics, sys, collections
from pathlib import Path

here = Path(__file__).resolve().parent.parent
per_input = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "per-input.csv"
plugin = Path(sys.argv[2]) if len(sys.argv) > 2 else here.parent / "2026-12-01-classification-owlapi" / "per-input.csv"
rerun = Path(sys.argv[3]) if len(sys.argv) > 3 else None

VOTERS = ["konclude", "hermit", "openllet", "jfact", "factpp", "sequoia", "oxidowl", "rustdl"]
# Hand-checked disputes without a voter majority: KM's answer was shown right.
HAND_CHECKED_KM = {"ore_ont_3545", "ore_ont_14551", "ore_ont_9429", "ore_ont_9540",
                   "ore_ont_3794", "ore_ont_1123"}
NAMES = {"km-1.9.1": "KM 1.9.1", "km-head": "KM 1.9.0 (release merge)", "km-1.8.0": "KM 1.8.0", "km-1.7.0": "KM 1.7.0",
         "km-owlapi-head": "KM 1.9.0, Protégé plugin", "konclude": "Konclude 0.7.0",
         "konclude-head": "Konclude master (unreleased)", "hermit": "HermiT 1.4.5",
         "openllet": "Openllet 2.6.5", "jfact": "JFact 5.0.3", "factpp": "FaCT++",
         "sequoia": "Sequoia 0.6.1-alpha", "oxidowl": "OxidOWL 2.1.2",
         "rustdl": "RustDL 0.4.44", "elk": "ELK 0.6.0", "whelk": "Whelk 2.0.0"}

ans = collections.defaultdict(dict)   # ontology -> reasoner -> (answer, seconds)
onts = set()
for r in csv.DictReader(open(per_input)):
    if r["task"] != "classification":
        continue
    onts.add(r["ontology"])
    if r["outcome"] == "solved":
        ans[r["ontology"]][r["reasoner"]] = (r["answer"], float(r["wall_s"]))
for r in csv.DictReader(open(plugin)):
    if r["reasoner"] == "km-owlapi-head" and r["cls_status"] == "solved":
        ans[r["ontology"]][r["reasoner"]] = (r["cls_answer"], float(r["cls_wall_s"]))
if rerun:
    for r in csv.DictReader(open(rerun), delimiter="\t"):
        if r["reasoner"] == "km-1.9.1" and r["cls_status"] == "solved":
            ans[r["ontology"]][r["reasoner"]] = (r["cls_answer"], float(r["cls_wall_s"]))
else:
    del NAMES["km-1.9.1"]

ref = {}
for o in onts:
    votes = collections.Counter(ans[o][v][0] for v in VOTERS if v in ans[o])
    top = votes.most_common(2)
    if top and top[0][1] >= 2 and (len(top) == 1 or top[0][1] > top[1][1]):
        ref[o] = top[0][0]
    elif o in HAND_CHECKED_KM and "km-head" in ans[o]:
        ref[o] = ans[o]["km-head"][0]

rows = []
correct_set = {}
for rz in NAMES:
    c, w, u, times = 0, 0, 0, []
    cs = {}
    for o in onts:
        if rz not in ans[o]:
            continue
        a, t = ans[o][rz]
        if o not in ref:
            u += 1
        elif a == ref[o]:
            c += 1; times.append(t); cs[o] = t
        else:
            w += 1
    correct_set[rz] = cs
    rows.append((rz, c, w, u, statistics.median(times) if times else 0, sum(times)))

out = [f"# Correctly solved, ORE pool classification ({len(onts)} inputs)", "",
       f"Reference answer exists for {len(ref)} inputs (voter majority, or a hand check). "
       "Correct = equal to the reference; wrong = differs from it; unconfirmed = solved but the "
       "input has no reference. Times are over the correctly solved inputs.", "",
       "| reasoner | correctly solved | wrong | unconfirmed | median time (s) | total time (s) |",
       "|---|---:|---:|---:|---:|---:|"]
for rz, c, w, u, med, tot in sorted(rows, key=lambda x: -x[1]):
    out.append(f"| {NAMES[rz]} | {c:,} | {w} | {u} | {med:.2f} | {tot:,.0f} |")
base = "km-1.9.1" if rerun else "km-head"
out += ["", f"## Head to head with {NAMES[base]}, on inputs both solved correctly", "",
        f"| reasoner | both correct | {NAMES[base]} total (s) | other total (s) |", "|---|---:|---:|---:|"]
km = correct_set[base]
for rz in NAMES:
    if rz == base:
        continue
    both = km.keys() & correct_set[rz].keys()
    out.append(f"| {NAMES[rz]} | {len(both):,} | {sum(km[o] for o in both):,.0f} | "
               f"{sum(correct_set[rz][o] for o in both):,.0f} |")
print("\n".join(out))
