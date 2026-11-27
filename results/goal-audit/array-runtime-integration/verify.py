#!/usr/bin/env python3
"""Validate the historical array-repair result, including unresolved rule OOMs."""
import gzip
import hashlib
import json
from pathlib import Path
import tarfile

here=Path(__file__).resolve().parent
r=json.loads((here/'receipt.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
for path,h in r['evidence'].items():assert sha((here/path).read_bytes())==h,path
with tarfile.open(here/'source.tar.gz') as t:
    assert set(t.getnames())==set(r['sources'])
    for path,h in r['sources'].items():assert sha(t.extractfile(path).read())==h,path
s=json.loads((here/'status.json').read_text())
assert s['sources_unchanged'] and s['binaries_unchanged'] and s['finished_utc']
assert [x['step'] for x in s['steps'] if x['status']!='passed']==['general-rule-queries','general-rule-publication']
for name,count in [('string-lengths',28),('refined-strings',15)]:
    rows=[json.loads(line) for line in (here/'logs'/(name+'.log')).read_text().splitlines()]
    tests=[row for row in rows if 'file' in row]
    assert len(tests)==count and all(row['pass'] for row in tests)
    assert rows[0]['sha256']==r['binary_sha256']['km-owl-reference'] and rows[-1]['binary_unchanged']
for name,count,passes in [('rule-query-tests-results.json',14,6),('rule-publication-tests-results.json',37,35)]:
    tests=json.loads((here/name).read_text())['tests']
    assert len(tests)==count and sum(row['ok'] for row in tests)==passes
    assert all('out of memory' in row['stderr'] and row['exit_code']==1 for row in tests if not row['ok'])
build=gzip.decompress((here/'logs/build.log.gz').read_bytes()).decode()
assert 'Build completed successfully (12685 jobs).' in build and 'sorryAx' not in build
b=json.loads((here/'build-status.json').read_text())
assert b['status']=='passed' and b['sources_unchanged']
assert json.loads((here/'legacy-probe.json').read_text())['exit_code']==124
print('PASS receipt integrity: 43 string controls repaired; ten new rule controls remain failed resource checks')
