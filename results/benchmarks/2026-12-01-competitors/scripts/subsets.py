"""Where does each reasoner do better or worse than KM? Classification, by input subset.

  subsets.py <per-input.tsv> <features dir> <profiles.tsv> <disagreements-classification.tsv> <out.md> [<reference, default km-head>]

An input counts as solved by a reasoner only if its answer is not a minority answer (aggregate.py).

Subsets come from the OWL API profile check (OWL 2 EL or not, logical axiom count) and from
`km features` (constructs used after normalisation: nominals, number restrictions, datatypes,
inverse roles, disjunction, role chains / transitivity, ABox assertions). For every subset and
reasoner: inputs the reasoner solved, inputs KM solved, and on the inputs both solved the
median of the per-input time ratio (reasoner / KM) and on how many the reasoner was faster.
"""
import collections
import csv
import json
import statistics as st
import sys
from pathlib import Path

per, fdir, prof, dis, out = sys.argv[1], Path(sys.argv[2]), sys.argv[3], sys.argv[4], Path(sys.argv[5])
REF = sys.argv[6] if len(sys.argv) > 6 else 'km-head'
WRONG = {(r['ontology'], r['reasoner']) for r in csv.DictReader(open(dis), delimiter='\t') if r['verdict'] == 'minority'}
rows = collections.defaultdict(dict)
for r in csv.DictReader(open(per), delimiter='\t'):
    rows[r['ontology']][r['reasoner']] = r
names = sorted(rows)
reasoners = [r for r in next(iter(rows.values())) if r != REF]
P = {}
for l in open(prof):
    f = l.rstrip('\n').split('\t')
    if len(f) >= 6 and f[1] in ('true', 'false'):
        P[f[0]] = dict(el=f[1] == 'true', dl=f[4] == 'true', axioms=int(f[5]))
F = {}
for o in names:
    try:
        F[o] = json.loads((fdir / (o + '.json')).read_text())
    except Exception:
        F[o] = {}


def feat(o, k):
    v = F[o].get(k)
    return None if v is None or F[o].get('status') != 'ok' else v


def size_bin(o):
    a = P.get(o, {}).get('axioms')
    if a is None:
        return None
    return '< 1,000 axioms' if a < 1000 else '1,000 - 9,999' if a < 10000 else '10,000 - 99,999' if a < 100000 else '>= 100,000'


def abox_bin(o):
    a = feat(o, 'c_abox')
    if a is None:
        return None
    return 'no ABox' if a == 0 else 'ABox 1 - 999 assertions' if a < 1000 else 'ABox >= 1,000 assertions'


DIMS = [('OWL 2 profile', lambda o: None if o not in P else 'in OWL 2 EL' if P[o]['el'] else 'outside OWL 2 EL'),
        ('size (logical axioms)', size_bin),
        ('nominals', lambda o: None if feat(o, 'has_nominal') is None else 'with nominals' if feat(o, 'has_nominal') else 'no nominals'),
        ('number restrictions', lambda o: None if feat(o, 'has_qcard') is None else 'with number restrictions or functional roles' if (feat(o, 'has_qcard') or feat(o, 'has_functional')) else 'none'),
        ('datatypes', lambda o: None if feat(o, 'has_datatype') is None else 'with datatypes' if feat(o, 'has_datatype') else 'no datatypes'),
        ('inverse roles', lambda o: None if feat(o, 'has_inverse') is None else 'with inverse roles' if feat(o, 'has_inverse') else 'no inverse roles'),
        ('disjunction', lambda o: None if feat(o, 'n_disj') is None else 'with disjunctive clauses' if feat(o, 'n_disj') else 'Horn (no disjunction)'),
        ('role chains / transitivity', lambda o: None if feat(o, 'has_chain') is None else 'with chains or transitive roles' if (feat(o, 'has_chain') or feat(o, 'has_trans')) else 'none'),
        ('ABox', abox_bin)]
NAMES = {'km-1.8.0': 'KM 1.8.0', 'km-1.7.0': 'KM 1.7.0', 'km-owlapi': 'KM via OWL API', 'konclude': 'Konclude 0.7.0-1138',
         'konclude-head': 'Konclude master', 'hermit': 'HermiT', 'openllet': 'Openllet', 'jfact': 'JFact', 'factpp': 'FaCT++',
         'sequoia': 'Sequoia', 'oxidowl': 'OxidOWL', 'rustdl': 'RustDL', 'elk': 'ELK', 'whelk': 'Whelk'}
md = ['# Classification by input subset (reference: %s)' % REF, '',
      'Per subset: how many inputs each reasoner solved (answers in the minority not counted) against how many KM solved, and on the inputs both solved the median '
      'per-input time ratio (reasoner time / KM time; above 1 means KM is faster) and the number of inputs where the reasoner '
      'was faster. Subsets from the OWL API profile check and from `km features`; %d of %d inputs have features.' %
      (sum(1 for o in names if F[o].get('status') == 'ok'), len(names)), '']
better = []
for dim, fn in DIMS:
    groups = collections.defaultdict(list)
    for o in names:
        g = fn(o)
        if g is not None:
            groups[g].append(o)
    md += ['## ' + dim, '']
    for g in sorted(groups):
        S = groups[g]
        km = [o for o in S if rows[o][REF]['cls_status'] == 'solved' and (o, REF) not in WRONG]
        md += [f'### {g} ({len(S)} inputs; KM solved {len(km)})', '',
               '| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |',
               '|---|---:|---:|---:|---:|---:|']
        for r in reasoners:
            sol = {o for o in S if rows[o][r]['cls_status'] == 'solved' and (o, r) not in WRONG}
            both = [o for o in S if o in sol and o in km]
            ratios = [float(rows[o][r]['cls_wall_s']) / max(float(rows[o][REF]['cls_wall_s']), 1e-3) for o in both]
            fast = sum(x < 1 for x in ratios)
            only = len(sol - set(km))
            med = st.median(ratios) if ratios else None
            md.append(f"| {NAMES.get(r, r)} | {len(sol)} | {only} | {len(set(km) - sol)} | "
                      f"{'' if med is None else f'{med:.2f}'} | {fast} of {len(both)} |")
            if ratios and fast > len(both) / 2 and len(both) >= 10:
                better.append((dim, g, NAMES.get(r, r), only, fast, len(both), med))
        md.append('')
md += ['## Where a reasoner beats KM', '',
       'Subsets where the reasoner was faster than KM on more than half of at least 10 inputs both solved (the inputs KM did not solve are listed in README.md).', '',
       '| subset | reasoner | solved, KM did not | faster on | median time ratio |', '|---|---|---:|---:|---:|']
for dim, g, r, only, fast, n, med in better:
    md.append(f'| {dim}: {g} | {r} | {only} | {fast} of {n} | {"" if med is None else f"{med:.2f}"} |')
out.write_text('\n'.join(md) + '\n')
print('\n'.join(md[-len(better) - 6:]))
