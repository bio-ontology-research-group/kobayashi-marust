#!/usr/bin/env python3
"""Incremental suite summary.

  agg_updates.py R OUTDIR

Reads R/updates/out/<source>/<config>/result.json. Writes OUTDIR/per-revision.csv (one row per source,
configuration, repetition, revision), OUTDIR/summary.md and OUTDIR/disagreements.csv.

Reference answer of a (source, revision): the majority of the answers of the voting configurations
(HermiT, Openllet, Openllet incremental, JFact, FaCT++ sessions and fresh Konclude; first repetition that
solved it; one vote each; at least two votes and more than any other answer). KM and the EL
reasoners never vote. Revision kinds: 000 load, 001 delete one axiom, 002 add it back,
003 delete a batch, 004 add the batch back.
"""
import collections
import csv
import json
import statistics as st
import sys
from pathlib import Path

R, OUT = Path(sys.argv[1]), Path(sys.argv[2])
OUT.mkdir(parents=True, exist_ok=True)
ORDER = ['km-1.9.1', 'km-owlapi-1.9.1', 'km-1.9.1:fresh', 'km-1.9.0-fix', 'km-owlapi-1.9.0-fix', 'km-1.9.0-fix:fresh', 'km-head', 'km-1.7.0', 'km-owlapi-head', 'km-owlapi-1.7.0', 'km-head:fresh', 'km-1.7.0:fresh', 'konclude:fresh',
         'elk', 'whelk', 'hermit', 'openllet', 'openllet-inc', 'jfact', 'factpp']
NAMES = {'km-1.9.1': 'KM 1.9.1, CLI session', 'km-owlapi-1.9.1': 'KM 1.9.1, Protégé plugin', 'km-1.9.1:fresh': 'KM 1.9.1, fresh per revision', 'km-1.9.0-fix': 'KM 1.9.0 with the nominal fix, CLI session', 'km-owlapi-1.9.0-fix': 'KM 1.9.0 with the nominal fix, Protégé plugin', 'km-1.9.0-fix:fresh': 'KM 1.9.0 with the nominal fix, fresh per revision',
         'km-head': 'KM head, CLI session (`km incremental-source`)', 'km-1.7.0': 'KM 1.7.0, CLI session',
         'km-owlapi-head': 'KM head, Protégé plugin (OWL API, flush)', 'km-owlapi-1.7.0': 'KM 1.7.0, Protégé plugin',
         'km-head:fresh': 'KM head, fresh `km classify` per revision', 'km-1.7.0:fresh': 'KM 1.7.0, fresh per revision',
         'konclude:fresh': 'Konclude 0.7.0-1138, fresh per revision', 'elk': 'ELK 0.6.0 (incremental)',
         'whelk': 'Whelk 2.0.0', 'hermit': 'HermiT 1.4.5.519 (re-classifies)', 'openllet': 'Openllet 2.6.5',
         'openllet-inc': 'Openllet 2.6.5 incremental (modularity)', 'jfact': 'JFact 5.0.3', 'factpp': 'FaCT++ 1.6.5'}
VOTERS = {'hermit', 'openllet', 'openllet-inc', 'jfact', 'factpp', 'konclude:fresh'}
KIND = {0: 'load', 1: 'delete 1', 2: 'add 1 back', 3: 'delete batch', 4: 'add batch back'}

res = {}
for f in (R / 'updates/out').glob('*/*/result.json'):
    x = json.loads(f.read_text())
    res[(x['source'], x['config'])] = x
sources = sorted({s for s, _ in res})
present = [c for c in ORDER if any(c == k[1] for k in res)]
rows = []
for (s, c), x in res.items():
    for run in x.get('runs', []):
        got = {}
        for stg in run['stages']:
            got[stg['revision']] = stg
        revs = range(5) if not c.endswith(':fresh') else (0, 1, 2, 3, 4)
        for i in revs:
            stg = got.get(i if not c.endswith(':fresh') or i in (0, 1, 3) else 0)
            if stg is None:
                rows.append(dict(source=s, config=c, repetition=run['repetition'], revision=i, status='not_reached'))
                continue
            rows.append(dict(source=s, config=c, repetition=run['repetition'], revision=i, status=stg.get('status'),
                             wall_s=stg.get('wall_s'), peak_mib=(stg.get('peak_bytes') or 0) / 1048576,
                             answer=stg.get('answer') if stg.get('status') == 'solved' else None,
                             reused_fresh_revision=(c.endswith(':fresh') and i in (2, 4))))
    if x.get('status') == 'preparation_failed':
        rows.append(dict(source=s, config=c, repetition=0, revision=0, status='preparation_failed'))

# reference answers
ans = collections.defaultdict(dict)
for r in rows:
    if r.get('answer') and r['config'] not in ans[(r['source'], r['revision'])]:
        ans[(r['source'], r['revision'])][r['config']] = r['answer']
ref = {}
for k, a in ans.items():
    votes = collections.Counter(v for c, v in a.items() if c in VOTERS)
    top = votes.most_common(2)
    ref[k] = top[0][0] if top and top[0][1] >= 2 and (len(top) == 1 or top[0][1] > top[1][1]) else None
for r in rows:
    k = (r['source'], r['revision'])
    if r.get('answer'):
        others = collections.Counter(v for c, v in ans[k].items() if c in VOTERS and c != r['config'])
        top = others.most_common(2)
        maj = top[0][0] if top and top[0][1] >= 2 and (len(top) == 1 or top[0][1] > top[1][1]) else None
        r['verdict'] = 'no_majority' if maj is None else ('agrees' if r['answer'] == maj else 'differs')

cols = ['source', 'config', 'repetition', 'revision', 'status', 'wall_s', 'peak_mib', 'answer', 'verdict', 'reused_fresh_revision']
with (OUT / 'per-revision.csv').open('w', newline='') as f:
    w = csv.DictWriter(f, fieldnames=cols, extrasaction='ignore')
    w.writeheader()
    for r in sorted(rows, key=lambda r: (r['source'], r['config'], r['repetition'], r['revision'])):
        w.writerow({k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})
with (OUT / 'disagreements.csv').open('w', newline='') as f:
    w = csv.writer(f)
    w.writerow(['source', 'revision', 'config', 'repetition', 'answer', 'majority'])
    for r in rows:
        if r.get('verdict') == 'differs':
            w.writerow([r['source'], r['revision'], r['config'], r['repetition'], r['answer'], ref.get((r['source'], r['revision']))])


def by(c):
    return [r for r in rows if r['config'] == c]


md = [f'{len(sources)} sources, five revisions each (load, delete one axiom, add it back, delete a batch, add it back). '
      'Sessions: three repetitions; fresh runs: one repetition of the three distinct revisions (002 and 004 are byte-identical '
      'to 000 and reuse its run). Times: wall-clock seconds per revision; memory: sampled peak of the process tree.', '',
      '### Coverage and agreement (all repetitions)', '',
      '| configuration | revisions answered | timeout | memout | error / refused | not reached after a failure | answers differing from majority |',
      '|---|---:|---:|---:|---:|---:|---:|']
for c in present:
    b = collections.Counter(r['status'] for r in by(c) if not r.get('reused_fresh_revision'))
    d = sum(r.get('verdict') == 'differs' for r in by(c))
    err = sum(v for k, v in b.items() if k not in ('solved', 'timeout', 'memout', 'not_reached'))
    md.append(f"| {NAMES[c]} | {b['solved']} | {b['timeout']} | {b['memout']} | {err} | {b['not_reached']} | {d} |")
md += ['', '### Median time per revision kind (seconds), over answered revisions', '',
       '| configuration | ' + ' | '.join(KIND.values()) + ' | median memory (MiB) |', '|---|' + '---:|' * 6]
for c in present:
    cells = []
    for i in range(5):
        w = [r['wall_s'] for r in by(c) if r['revision'] == i and r['status'] == 'solved']
        cells.append(f'{st.median(w):.3f}' if w else '-')
    m = [r['peak_mib'] for r in by(c) if r['status'] == 'solved']
    md.append(f"| {NAMES[c]} | " + ' | '.join(cells) + f" | {st.median(m):.0f} |" if m else f"| {NAMES[c]} | " + ' | '.join(cells) + ' | - |')


def paired(left):
    out = ['', f'### Updates (revisions 001-004) answered by both {NAMES[left]} and the other configuration', '',
           'Per source and revision the median over repetitions; totals over the common set.', '',
           '| configuration | common revisions | total, left (s) | total, other (s) | left faster on |', '|---|---:|---:|---:|---:|']

    def med(c):
        d = collections.defaultdict(list)
        for r in by(c):
            if r['status'] == 'solved' and r['revision'] > 0 and r.get('verdict') != 'differs':
                d[(r['source'], r['revision'])].append(r['wall_s'])
        return {k: st.median(v) for k, v in d.items()}
    L = med(left)
    for c in present:
        if c == left:
            continue
        O = med(c)
        both = sorted(set(L) & set(O))
        if both:
            out.append(f"| {NAMES[c]} | {len(both)} | {sum(L[k] for k in both):,.1f} | {sum(O[k] for k in both):,.1f} | "
                       f"{sum(L[k] < O[k] for k in both)} |")
    return out


md += paired('km-head') + paired('km-owlapi-head')
if 'km-1.9.1' in present:
    md += paired('km-1.9.1') + paired('km-owlapi-1.9.1')
if 'km-1.9.0-fix' in present:
    md += paired('km-1.9.0-fix') + paired('km-owlapi-1.9.0-fix')
(OUT / 'summary.md').write_text('\n'.join(md) + '\n')
print('\n'.join(md))
