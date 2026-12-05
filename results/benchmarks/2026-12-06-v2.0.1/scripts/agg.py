#!/usr/bin/env python3
"""agg.py SET : per-reasoner counts and the ontologies only KM classifies."""
import json, sys, collections, pathlib
R = pathlib.Path('/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205')
S = sys.argv[1]
ids = (R / 'inputs' / f'{S}.list').read_text().split()
reasoners = sorted(p.name for p in (R / 'out' / S).iterdir())
KM = [r for r in reasoners if r.startswith('km-')]
EL = {'elk', 'whelk'}
meta = {}
for i in ids:
    m = {}
    try:
        for l in (R / 'inputs' / S / i / 'meta.tsv').read_text().splitlines():
            k, _, v = l.partition('\t'); m[k] = v
    except OSError:
        pass
    meta[i] = m
res = collections.defaultdict(dict)
for r in reasoners:
    for i in ids:
        p = R / 'out' / S / r / i / 'result.json'
        if p.is_file():
            res[i][r] = json.loads(p.read_text())
have = [i for i in ids if (R / 'inputs' / S / i / 'input.ofn').is_file()]
print(f'set {S}: listed {len(ids)}, prepared {len(have)}, reasoners {len(reasoners)}')
print('reasoner\tdone\tsolved\ttimeout\tmemout\terror\tbad_output')
for r in reasoners:
    c = collections.Counter(res[i][r]['status'] for i in have if r in res[i])
    print(r, sum(c.values()), c['solved'], c['timeout'], c['memout'], c['process_error'], c['bad_output'], sep='\t')
def solved(i, r): return res[i].get(r, {}).get('status') == 'solved'
def el(i): return meta[i].get('in_el') in ('true', '1', 'True')
others = [r for r in reasoners if r not in KM]
full = [r for r in others if r not in EL]
complete = [i for i in have if all(r in res[i] for r in reasoners)]
print(f'ontologies with all {len(reasoners)} results: {len(complete)}')
km_any = [i for i in complete if any(solved(i, r) for r in KM)]
km_strict = [i for i in complete if any(solved(i, r) for r in KM if not r.endswith("lenient"))]
other_any = [i for i in complete if any(solved(i, r) for r in others)]
other_sound = [i for i in complete if any(solved(i, r) for r in full) or (el(i) and any(solved(i, r) for r in EL))]
print(f'KM strict solved {len(km_strict)}; KM strict or lenient {len(km_any)}')
print(f'some other reasoner solved {len(other_any)}; counting ELK/Whelk only on EL inputs {len(other_sound)}')
only_a = [i for i in km_any if i not in other_any]
only_b = [i for i in km_any if i not in other_sound]
none = [i for i in complete if i not in km_any and i not in other_any]
lost = [i for i in other_sound if i not in km_any]
print(f'ONLY KM (no other reasoner at all): {len(only_a)}')
print(f'ONLY KM (ELK/Whelk not counted on non-EL inputs): {len(only_b)}')
print(f'nobody: {len(none)}; others but not KM: {len(lost)}')
def line(i):
    m = meta[i]
    st = ' '.join(f"{r}={res[i][r]['status']}" for r in reasoners)
    kt = min((res[i][r]['wall_s'] for r in KM if solved(i, r)), default=None)
    return f"{i}\tclasses={m.get('classes')}\tlogical={m.get('logical_axioms')}\tdl={m.get('in_dl')}\tel={m.get('in_el')}\tkm_s={kt}\t{st}"
for name, l in (('ONLY-KM-strictest', only_a), ('ONLY-KM-besides-EL-reasoners', [i for i in only_b if i not in only_a]), ('NOBODY', none), ('OTHERS-NOT-KM', lost)):
    print(f'## {name} ({len(l)})')
    for i in l: print(line(i))
# agreement on rows/unsat among full reasoners and KM
dis = []
for i in complete:
    v = {r: (res[i][r].get('consistent'), res[i][r].get('rows'), res[i][r].get('unsat')) for r in ['hermit','jfact','openllet','factpp'] + KM if solved(i, r) and res[i][r].get('rows') is not None}
    if len(set(v.values())) > 1: dis.append((i, v))
print(f'## DISAGREE on (consistent, rows, unsat) among complete reasoners: {len(dis)}')
for i, v in dis: print(i, json.dumps(v))
