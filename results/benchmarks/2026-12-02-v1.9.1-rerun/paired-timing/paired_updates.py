#!/usr/bin/env python3
"""Paired incremental-suite timing, KM 1.9.0 (final) against 1.9.1, same node per source.
Configs km-p190/km-p191 (CLI session), km-owlapi-p190/-p191 (Protégé plugin), and :fresh
(new `km classify` per revision) are aliases of km-1.9.0-fix / km-1.9.1 in inventory-suites.json;
one Slurm task runs all configs of one source in turn (jobs 56960571, 56960573).
Per source: sum over revisions of the median over repetitions; sources where both answered all.
Usage: paired_updates.py R/updates/out"""
import json, glob, collections, statistics, sys, os
os.chdir(sys.argv[1])
t = collections.defaultdict(dict)
for f in glob.glob('*/*/result.json'):
    src, cfg = f.split('/')[:2]
    if 'p19' not in cfg:
        continue
    st, ok = collections.defaultdict(list), True
    for r in json.load(open(f))['runs']:
        for s in r['stages']:
            ok &= s['status'] == 'solved'
            st[s['revision']].append(s['wall_s'])
    if ok and st:
        t[src][cfg] = sum(statistics.median(v) for v in st.values())
print('| configuration | sources | 1.9.0 total (s) | 1.9.1 total (s) | 1.9.1 faster on |')
print('|---|---:|---:|---:|---:|')
for name, a, b in (('CLI session', 'km-p190', 'km-p191'), ('Protégé plugin', 'km-owlapi-p190', 'km-owlapi-p191'),
                   ('fresh `km classify` per revision', 'km-p190:fresh', 'km-p191:fresh')):
    both = [s for s in t if a in t[s] and b in t[s]]
    print(f'| {name} | {len(both)} | {sum(t[s][a] for s in both):,.1f} | {sum(t[s][b] for s in both):,.1f} | '
          f'{sum(t[s][b] < t[s][a] for s in both)} |')
