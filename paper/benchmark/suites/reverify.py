#!/usr/bin/env python3
"""Untimed second verification pass of the justification suite (after the VerifyJustifications rendering fix:
an axiom is rendered as the source writes it, so equal justifications written by OWL API 4 (FaCT++) and
OWL API 5 tools compare equal). Re-runs the HermiT (and, for HermiT's output, JFact) check on the stored
justification files of every result and rewrites `verification` and `sets` in result.json.

  reverify.py TASK NTASKS
"""
import csv
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import common  # noqa: E402
from common import R, untimed, watchdog  # noqa: E402

task, n = int(sys.argv[1]), int(sys.argv[2])
inv = common.suites_inventory()
Q = R / 'justifications/queries'
files = sorted((R / 'justifications/out').glob('*/*/result.json'))[task::n]
watchdog.protect_supervisor()
for f in files:
    x = json.loads(f.read_text())
    if x.get('reverified'):
        continue
    out = f.parent
    for q in x['queries']:
        o = out / q['query']
        js = sorted(o.glob('j-*.ofn')) or sorted((o / 'expl').glob('j-*.ofn'))
        if not js:
            continue
        module = Q / x['source'] / (q['query'] + '.ofn')
        # a failed second-opinion check (JFact, 900 s) does not make the generation itself an error
        if q.get('status') == 'adapter_error' and str(q.get('answer_error', '')).startswith('verify-'):
            q['status'], q['verification_error'] = 'solved', q.pop('answer_error')[:300]
        if q.get('status') != 'solved':
            continue
        q['verification'] = {}
        for vname in ['hermit'] + (['jfact'] if x['config'] == 'hermit' else []):
            v = inv[vname]
            try:
                untimed(common.JAVA + ['-cp', v['cp'], 'org.kmbenchmark.VerifyJustifications', v['factory'], str(module),
                                       q['sub'], q['super'], str(o / f'verify-{vname}.tsv')] + [str(p) for p in js],
                        o, f'reverify-{vname}')
                with (o / f'verify-{vname}.tsv').open() as h:
                    q['verification'][vname] = list(csv.DictReader(h, delimiter='\t', quoting=csv.QUOTE_NONE))
            except Exception as e:  # noqa: BLE001
                q['verification_error'] = f'{vname}: {str(e)[:200]}'
        q['sets'] = [v['axioms'] for v in q['verification'].get('hermit', [])]
    x['reverified'] = True
    f.write_text(json.dumps(x) + '\n')
    print(f, flush=True)
