#!/usr/bin/env python3
"""Verify frozen whole-call deadline and publication-preservation evidence."""
import argparse,gzip,hashlib,json,subprocess,tarfile
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--current',action='store_true');a=ap.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2]
r=json.loads((here/'receipt.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
for path,digest in r['evidence'].items():assert sha((here/path).read_bytes())==digest,path
with tarfile.open(here/'sources.tar.gz') as t:
    assert set(t.getnames())==set(r['sources'])
    for path,digest in r['sources'].items():
        assert sha(t.extractfile(path).read())==digest,path
        if a.current:assert sha((root/path).read_bytes())==digest,path
assert subprocess.check_output(['git','rev-parse',r['base_commit']+':engine'],cwd=root).decode().strip()==r['base_engine_tree']
assert subprocess.check_output(['git','rev-parse',r['source_commit']+':engine'],cwd=root).decode().strip()==r['engine_tree']
for path,digest in r['sources'].items():
    assert sha(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=root))==digest,path
unit=gzip.decompress((here/'unit.log.gz').read_bytes()).decode()
assert '8 passed; 0 failed' in unit
build=gzip.decompress((here/'build.log.gz').read_bytes()).decode();assert 'Finished `dev` profile' in build
native=json.loads((here/'native-results.json').read_text());assert len(native['tests'])==6
assert all(x['ok'] for x in native['tests'])
assert native['binary_sha256']==native['binary_after_sha256']==r['binary_sha256']
for row in native['tests']:
    if row['expected_exit']==124:assert row['exit_code']==124 and not row['stdout'] and row['seconds']<1.5
binding=json.loads((here/'preservation-binding.json').read_text());assert binding['before']==binding['after']
assert len(binding['steps'])==3 and all(x['exit_code']==0 for x in binding['steps'])
assert binding['before'][r['binary']]==r['binary_sha256']
for name,count in [('query-results.json',67),('classification-results.json',38)]:
    x=json.loads((here/name).read_text());assert len(x['tests'])==count and all(y['ok'] for y in x['tests'])
finite=json.loads((here/'finite-cover-results.json').read_text());assert len(finite)==78
for row in finite:
    assert row['exit_code']==row.get('expected_exit',2),row['test']
before=json.loads((here/'before.json').read_text())
assert len(before['tests'])==3 and all(x['elapsed_seconds']>2 for x in before['tests'])
assert before['tests'][1]['exit_code']==0 and before['tests'][1]['stdout']
old=gzip.decompress((here/'initial-unit-assumption.log.gz').read_bytes()).decode()
assert '7 passed; 1 failed' in old and 'startup_thread_failure(&output)' in old
assert 'ProcessLookupError' in (here/'initial-harness-race.log').read_text()
print('PASS: 8 runtime tests, 6 deadline controls, 183 publication-preservation controls')
