#!/usr/bin/env python3
"""For every wrong answer (wrong-pairs.tsv), count how it differs from KM's answer
(or, where KM has none, from a voter that gives the reference answer) and pick one
witness entailment per (input, reasoner), shared between reasoners where possible.

  diff_witness.py wrong-pairs.tsv OUTDIR

Roots of the stored answers (strict-adapter output, canon.normalized.json.gz):
  ore    $CMP/out/<reasoner>/<ontology>/cls/
  random $RND/out/<reasoner>/<ontology>/cls/
Writes OUTDIR/pairs.tsv and OUTDIR/witnesses.tsv.

Kinds (priority order for the witness of one (input, reasoner)):
  inconsistent-wrong  reasoner says inconsistent, reference consistent   -> witness "consistent"
  consistent-wrong    reasoner says consistent, reference inconsistent   -> witness "inconsistent"
  extra-unsat         reasoner says A unsatisfiable, reference does not  -> witness "sat A"
  extra-sub           reasoner says A <= B, A and B satisfiable, reference does not -> "nonsub A B"
  missing-unsat       reference says A unsatisfiable, reasoner does not  -> "unsat A"
  missing-sub         reference says A <= B, reasoner (A satisfiable for it) does not -> "sub A B"
"""
import csv, gzip, json, os, sys, collections
from pathlib import Path

OWL = 'http://www.w3.org/2002/07/owl#'
TOP, BOTTOM = OWL + 'Thing', OWL + 'Nothing'
ROOT = {"ore": Path(os.environ.get("CMP", "/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201")),
        "random": Path(os.environ.get("RND", "/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/random-root"))}


def load(suite, r, o):
    d = json.load(gzip.open(ROOT[suite] / 'out' / r / o / 'cls' / 'canon.normalized.json.gz', 'rt'))
    if not d['consistent']:
        return False, set(), set(), set()
    succ = collections.defaultdict(set)
    told = set()
    for a, b in d['subsumptions']:
        succ[a].add(b); told.add((a, b))
    # as the fingerprint: every class is below owl:Thing, so "Thing <= B" reaches every class
    for x in {n for p in d['subsumptions'] for n in p} | set(d['unsatisfiable']) | set(d.get('declared') or []):
        if x not in (TOP, BOTTOM):
            succ[x].add(TOP)
    clo = {}

    def sup(a):
        if a not in clo:
            seen, st = set(), [a]
            while st:
                x = st.pop()
                for y in succ.get(x, ()):
                    if y not in seen:
                        seen.add(y); st.append(y)
            clo[a] = seen
        return clo[a]
    unsat = set(d['unsatisfiable']) | {a for a in list(succ) if BOTTOM in sup(a)}
    unsat -= {BOTTOM}
    pairs = {(a, b) for a in list(succ) if a not in unsat and a != TOP for b in sup(a)
             if b != a and b != TOP and b != BOTTOM and b not in unsat}
    return True, unsat, pairs, told


PRIO = ["inconsistent-wrong", "consistent-wrong", "extra-unsat", "extra-sub", "missing-unsat", "missing-sub"]


def main():
    rows = list(csv.DictReader(open(sys.argv[1]), delimiter='\t'))
    out = Path(sys.argv[2]); out.mkdir(parents=True, exist_ok=True)
    by_input = collections.defaultdict(list)
    for r in rows:
        by_input[(r['suite'], r['ontology'])].append(r)
    pair_rows, wit_rows = [], []
    wid = 0
    for (suite, o), rs in sorted(by_input.items()):
        cache = {}

        def get(rz):
            if rz not in cache:
                cache[rz] = load(suite, rz, o)
            return cache[rz]
        cands = {}   # row index -> (kind, set of witness keys, counts)
        for i, r in enumerate(rs):
            ref_c = r['reference'].split(':')[0] == 'consistent'
            if r['task'] == 'consistency':
                mine = r['answer'] == 'consistent'
                kind = 'inconsistent-wrong' if not mine else 'consistent-wrong'
                key = ('consistent',) if not mine else ('inconsistent',)
                cands[i] = (kind, {key}, {kind: 1}, 1)
                continue
            c1, u1, p1, _ = get(r['reasoner'])
            c2, u2, p2, told2 = get(r['diff_against'])
            assert c2 == ref_c, (o, r)
            if c1 != c2:
                kind = 'inconsistent-wrong' if not c1 else 'consistent-wrong'
                key = ('consistent',) if not c1 else ('inconsistent',)
                cands[i] = (kind, {key}, {kind: 1}, 1)
                continue
            sets = {
                'extra-unsat': {('sat', a) for a in u1 - u2},
                'extra-sub': {('nonsub', a, b) for a, b in p1 - p2 if a not in u2 and b not in u2},
                'missing-unsat': {('unsat', a) for a in u2 - u1},
                'missing-sub': {('sub', a, b) for a, b in p2 - p1 if a not in u1},
            }
            counts = {k: len(v) for k, v in sets.items()}
            total = sum(counts.values())
            kind = next((k for k in PRIO if sets.get(k)), None)
            if kind is None:
                cands[i] = ('no-difference', set(), counts, 0)
                continue
            # prefer told (stored) edges of the reference: shorter derivations
            s = sets[kind]
            if kind == 'missing-sub':
                pref = {w for w in s if (w[1], w[2]) in told2}
                s = pref or s
            cands[i] = (kind, s, counts, total)
        # greedy cover: pick the witness shared by most rows of this input
        todo = {i for i in cands if cands[i][1]}
        assigned = {}
        while todo:
            cnt = collections.Counter(w for i in todo for w in cands[i][1])
            best = max(cnt.values())
            w = min(k for k, v in cnt.items() if v == best)
            wid += 1
            name = f"w{wid:04d}"
            covered = sorted(i for i in todo if w in cands[i][1])
            for i in covered:
                assigned[i] = name
            todo -= set(covered)
            wit_rows.append([name, suite, o, w[0], w[1] if len(w) > 1 else '', w[2] if len(w) > 2 else '',
                             ','.join(sorted({f"{rs[i]['reasoner']}/{rs[i]['task'][:3]}" for i in covered}))])
        for i, r in enumerate(rs):
            kind, _, counts, total = cands[i]
            pair_rows.append([suite, o, r['reasoner'], r['task'], kind, total,
                              counts.get('missing-sub', 0), counts.get('missing-unsat', 0),
                              counts.get('extra-sub', 0), counts.get('extra-unsat', 0),
                              assigned.get(i, ''), r['diff_against']])
        print(suite, o, len(rs), flush=True, file=sys.stderr)
    with open(out / 'pairs.tsv', 'w') as f:
        f.write('suite\tontology\treasoner\ttask\tkind\tdiffering\tmissing_sub\tmissing_unsat\textra_sub\textra_unsat\twitness\tcompared_with\n')
        for p in pair_rows:
            f.write('\t'.join(map(str, p)) + '\n')
    with open(out / 'witnesses.tsv', 'w') as f:
        f.write('witness\tsuite\tontology\tquery\tA\tB\tserves\n')
        for p in wit_rows:
            f.write('\t'.join(p) + '\n')


main()
