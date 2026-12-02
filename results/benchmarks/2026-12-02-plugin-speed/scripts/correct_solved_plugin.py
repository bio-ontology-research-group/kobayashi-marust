#!/usr/bin/env python3
"""Correctly solved ORE-pool classification inputs for plugin rows, as in
results/benchmarks/2026-12-01-competitors/scripts/correct_solved.py.

The reference answer of an input is that script's: the majority answer of the
independent DL voters (at least two votes and more than any other answer) or,
without a majority, KM 1.9.0's answer on the six hand-checked inputs. An answer
counts as correct only when it equals the reference; times are over the
correctly solved inputs.

Usage: correct_solved_plugin.py COMPETITOR_PER_INPUT.csv PLUGIN_PER_INPUT.tsv REASONER [REASONER ...]
Prints a Markdown table, then the pairwise comparison of the first two reasoners
on the inputs both solve correctly.
"""
import collections, csv, statistics, sys

VOTERS = ["konclude", "hermit", "openllet", "jfact", "factpp", "sequoia", "oxidowl", "rustdl"]
HAND_CHECKED_KM = {"ore_ont_3545", "ore_ont_14551", "ore_ont_9429", "ore_ont_9540",
                   "ore_ont_3794", "ore_ont_1123"}

comp, plug, names = sys.argv[1], sys.argv[2], sys.argv[3:]
ans = collections.defaultdict(dict)
onts = set()
for r in csv.DictReader(open(comp)):
    if r["task"] != "classification":
        continue
    onts.add(r["ontology"])
    if r["outcome"] == "solved":
        ans[r["ontology"]][r["reasoner"]] = r["answer"]
ref = {}
for o in onts:
    votes = collections.Counter(ans[o][v] for v in VOTERS if v in ans[o])
    top = votes.most_common(2)
    if top and top[0][1] >= 2 and (len(top) == 1 or top[0][1] > top[1][1]):
        ref[o] = top[0][0]
    elif o in HAND_CHECKED_KM and "km-head" in ans[o]:
        ref[o] = ans[o]["km-head"]

rows = collections.defaultdict(dict)   # reasoner -> ontology -> (status, answer, seconds)
for r in csv.DictReader(open(plug), delimiter="\t"):
    if r["reasoner"] in names:
        rows[r["reasoner"]][r["ontology"]] = (r["cls_status"], r["cls_answer"], float(r["cls_wall_s"] or 0))

print(f"{len(onts)} inputs, {len(ref)} with a reference answer.\n")
print("| reasoner | solved | correctly solved | wrong | unconfirmed | median time (s) | total time (s) |")
print("|---|---:|---:|---:|---:|---:|---:|")
correct = {}
for n in names:
    c = {}
    solved = wrong = unconf = 0
    for o in onts:
        st = rows[n].get(o)
        if not st or st[0] != "solved":
            continue
        solved += 1
        if o not in ref:
            unconf += 1
        elif st[1] == ref[o]:
            c[o] = st[2]
        else:
            wrong += 1
    correct[n] = c
    t = list(c.values())
    print(f"| {n} | {solved:,} | {len(c):,} | {wrong} | {unconf} | {statistics.median(t):.2f} | {sum(t):,.0f} |")
if len(names) >= 2:
    a, b = names[0], names[1]
    both = sorted(set(correct[a]) & set(correct[b]))
    ta = [correct[a][o] for o in both]
    tb = [correct[b][o] for o in both]
    ratio = [x / y for x, y in zip(ta, tb) if y > 0]
    print(f"\nOn the {len(both):,} inputs both solve correctly: {a} total {sum(ta):,.0f} s, median "
          f"{statistics.median(ta):.2f} s; {b} total {sum(tb):,.0f} s, median {statistics.median(tb):.2f} s; "
          f"median per-input ratio {a}/{b} {statistics.median(ratio):.2f}.")
    only_a = sorted(set(correct[a]) - set(correct[b]))
    only_b = sorted(set(correct[b]) - set(correct[a]))
    print(f"\nCorrect only for {a}: {', '.join(only_a) or 'none'}.")
    print(f"Correct only for {b}: {', '.join(only_b) or 'none'}.")
