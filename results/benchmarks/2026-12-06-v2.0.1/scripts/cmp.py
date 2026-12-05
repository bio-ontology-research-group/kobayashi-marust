#!/usr/bin/env python3
"""cmp.py SET KMCONFIG : compare KM's answer with each OWL API reasoner's answer, as sets.
Rows are strict subsumptions between satisfiable named classes after transitive closure
(KM may print graph edges). One line per ontology and reasoner:
  ontology reasoner verdict only_km only_other   (verdict: same | km_more | km_fewer | differ | cons_differ)
"""
import gzip, json, sys, collections, pathlib
R = pathlib.Path('/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205')
S, KM = sys.argv[1], sys.argv[2]
REF = ['hermit', 'openllet', 'jfact', 'factpp']
TOP, BOT = 'http://www.w3.org/2002/07/owl#Thing', 'http://www.w3.org/2002/07/owl#Nothing'

ids = {}
def iid(x):
    v = ids.get(x)
    if v is None: v = ids[x] = len(ids)
    return v

def adjacency(pairs):
    up = collections.defaultdict(set)
    for a, b in pairs:
        if a != b: up[a].add(b)
    return up

def ancestors(up, x):
    seen = {x}; stack = [x]
    while stack:
        for p in up.get(stack.pop(), ()):
            if p not in seen:
                seen.add(p); stack.append(p)
    seen.discard(x)
    return seen

MAX_ROWS = 30_000_000

def load(reasoner, o):
    """(consistent, adjacency over integer ids, unsatisfiable ids) or None; 'big' above MAX_ROWS."""
    d = R / 'out' / S / reasoner / o
    try:
        res = json.loads((d / 'result.json').read_text())
    except OSError:
        return None
    if res.get('status') != 'solved' or not (d / 'answer.raw.gz').is_file():
        return None
    if (res.get('rows') or 0) > MAX_ROWS:
        return 'big'
    if reasoner.startswith('km-'):
        a = json.load(gzip.open(d / 'answer.raw.gz', 'rt'))
        up = adjacency((iid(x), iid(y)) for x, y in a.get('subsumptions', []))
        return a.get('consistent'), up, {iid(x) for x in a.get('unsatisfiable', [])}
    cons, up, unsat = res.get('consistent'), collections.defaultdict(set), set()
    with gzip.open(d / 'answer.raw.gz', 'rt') as f:
        for line in f:
            p = line.rstrip('\n').split('\t')
            if p[0] == 'S':
                if p[1] != p[2]: up[iid(p[1])].add(iid(p[2]))
            elif p[0] == 'U': unsat.add(iid(p[1]))
            elif p[0] == 'C': cons = p[1] == 'true'
    return cons, up, unsat

def differences(kup, ku, xup, xu):
    """Rows only in KM, rows only in the other, over satisfiable named classes, after closure."""
    bad = ku | xu | {iid(TOP), iid(BOT)}
    only_k = only_x = 0
    for c in set(kup) | set(xup):
        if c in bad: continue
        ka = ancestors(kup, c) - bad
        xa = ancestors(xup, c) - bad
        only_k += len(ka - xa); only_x += len(xa - ka)
    return only_k, only_x

tally = collections.Counter()
for o in (R / 'inputs' / f'{S}.list').read_text().split():
    ids.clear()
    k = load(KM, o)
    if k is None: continue
    if k == 'big':
        print(o, '-', 'too_large', sep='\t', flush=True); continue
    kc, kup, ku = k
    for r in REF:
        x = load(r, o)
        if x is None: continue
        if x == 'big':
            print(o, r, 'too_large', sep='\t', flush=True); continue
        xc, xup, xu = x
        if kc != xc:
            v, a, b = 'cons_differ', 0, 0
        elif not kc:
            v, a, b = 'same', 0, 0
        else:
            a, b = differences(kup, ku, xup, xu)
            ua, ub = len(ku - xu), len(xu - ku)
            v = 'same' if not (a or b or ua or ub) else 'km_more' if not (b or ub) else 'km_fewer' if not (a or ua) else 'differ'
            a, b = f'{a}+{ua}u', f'{b}+{ub}u'
        tally[(r, v)] += 1
        if v != 'same': print(o, r, v, a, b, sep='\t', flush=True)
        del x, xup, xu
print('## tally', KM, S)
for (r, v), n in sorted(tally.items()): print(r, v, n, sep='\t')
