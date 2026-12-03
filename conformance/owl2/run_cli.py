#!/usr/bin/env python3
"""Run `km classify --lines` on the premise of every consistency / inconsistency test
(every syntax given) and record what km says.

  run_cli.py KM CASES_DIR OUT.tsv [TIMEOUT_S]

Columns: test, status, species, semantics, expected, syntax, km (consistent |
inconsistent | incomplete (consistent with DROPPED > 0) | refused | timeout | error), seconds, detail (first stderr line).
Imported ontologies are written next to the premise and offered to km via
KM_IMPORT_MAP (IRI=path pairs, ';'-separated) when km supports it."""
import json, os, subprocess, sys, time
from pathlib import Path

km, cases, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
timeout = float(sys.argv[4]) if len(sys.argv) > 4 else 60
rows = []
for m in json.load(open(cases / 'index.json')):
    exp = ('consistent' if 'ConsistencyTest' in m['types'] else
           'inconsistent' if 'InconsistencyTest' in m['types'] else None)
    if exp is None:
        continue
    d = cases / m['dir']
    for syn in m['files'].get('premise', []):
        f = d / f'premise.{syn}'
        env = dict(os.environ)
        if m['imports']:
            env['KM_IMPORT_MAP'] = ';'.join(f"{i['iri']}={d / (i['file'] + '.' + syn)}" for i in m['imports'] if 'iri' in i)
        t0 = time.time()
        try:
            p = subprocess.run([km, 'classify', '--lines', str(f)], capture_output=True, text=True,
                               timeout=timeout, env=env)
            dt = time.time() - t0
            res, detail = 'error', (p.stderr.strip().splitlines() or [''])[0][:300]
            dropped = 0
            for line in p.stdout.splitlines():
                if line.startswith('DROPPED '):
                    dropped = int(line.split()[1])
            for line in p.stdout.splitlines():
                if line.startswith('CONSISTENT '):
                    res = 'consistent' if line.split()[1] == '1' else 'inconsistent'
                    # An answer with dropped axioms is for a weaker ontology:
                    # "inconsistent" still holds, "consistent" is not a claim.
                    if dropped and res == 'consistent':
                        res, detail = 'incomplete', f'DROPPED {dropped}'
                    break
            else:
                if p.returncode != 0 and ('unsupported' in detail or 'out of' in detail or 'refus' in detail
                                          or 'not in OWL 2 DL' in detail or 'outside' in detail):
                    res = 'refused'
        except subprocess.TimeoutExpired:
            dt, res, detail = timeout, 'timeout', ''
        rows.append([m['dir'], m['status'] or 'none', '+'.join(m['species']), '+'.join(m['semantics']),
                     exp, syn, res, f'{dt:.2f}', detail.replace('\t', ' ')])
with open(out, 'w') as fh:
    fh.write('test\tstatus\tspecies\tsemantics\texpected\tsyntax\tkm\tseconds\tdetail\n')
    for r in rows:
        fh.write('\t'.join(r) + '\n')
print(len(rows), 'runs')
