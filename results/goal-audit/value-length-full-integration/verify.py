#!/usr/bin/env python3
"""Verify exact archived build sources, axiom audit and 509 integration controls."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile
here=Path(__file__).resolve().parent; root=here.parents[2]
r=json.loads((here/'receipt.json').read_text())
sha=lambda data:hashlib.sha256(data).hexdigest()
for path,digest in r['evidence'].items():assert sha((here/path).read_bytes())==digest,path
with tarfile.open(here/'source.tar.gz') as archive:
 assert set(archive.getnames())==set(r['sources'])
 for path,digest in r['sources'].items():assert sha(archive.extractfile(path).read())==digest,path
b=json.loads((here/'build-status.json').read_text())
assert b['status']=='passed' and b['sources_unchanged'] and all(x['status']=='passed' for x in b['stages'])
for path,digest in b['sources'].items():
 assert r['sources'][path]==digest
 assert sha(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=root))==digest,path
assert subprocess.check_output(['git','rev-parse',r['rust_source_commit']+':engine'],cwd=root).decode().strip()==r['rust_engine_tree']
for file,steps in [('lean-native-status.json',10),('production-status.json',3),('datatype-status.json',3)]:
 s=json.loads((here/file).read_text()); assert s['sources_unchanged'] and s['binaries_unchanged'] and s['finished_utc']
 assert len(s['steps'])==steps and all(x['status']=='passed' for x in s['steps'])
 for path,digest in s['sources'].items():assert r['sources'][path]==digest,path
 if isinstance(s['binary_sha256'],dict):
  for name,digest in s['binary_sha256'].items():assert r['binary_sha256'][name]==digest
 else:assert s['binary_sha256']==r['binary_sha256']['km-owl-reference']
p=json.loads((here/'production-status.json').read_text())
for path,digest in p['sources'].items():
 assert sha(subprocess.check_output(['git','show',r['rust_source_commit']+':'+path],cwd=root))==digest,path
n=0
for name,binary,count in [('single-query','km-owl-general-query-publication',59),('batch-query','km-owl-general-query-batch-publication',53),('self-query','km-owl-general-query-publication',9),('rule-query','km-general-rule-query-tests',14),('rule-publication','km-owl-general-rule-publication',37),('reference','km-owl-reference',45),('publication','km-owl-general-publication',41),('primary-rules','km-owl-general-publication',37)]:
 x=json.loads((here/(name+'-tests-results.json')).read_text());assert x['binary_sha256']==r['binary_sha256'][binary]
 assert len(x['tests'])==count and all(t['ok'] for t in x['tests']),name
 n+=count
expected={r['binary_sha256'][key] for key in ['km','km-owl-general-publication']}
for name,count in [('production',38),('incremental',22),('rendering',60)]:
 x=json.loads((here/(name+'-tests-results.json')).read_text());assert set(x['binary_sha256'].values())==expected
 assert len(x['tests'])==count and all(t['ok'] for t in x['tests']),name
 n+=count
for name,count in [('value-lengths',37),('string-lengths',28),('refined-strings',15)]:
 rows=[json.loads(line) for line in (here/'logs'/(name+'.jsonl')).read_text().splitlines()]
 assert rows[0]['sha256']==r['binary_sha256']['km-owl-reference'] and rows[-1]['binary_unchanged']
 checks=[x for x in rows if 'pass' in x];assert len(checks)==count and all(x['pass'] for x in checks),name
 n+=count
for name,count in [('ordinary',8),('loop-free',6)]:
 log=(here/'logs'/(name+'.log')).read_text();assert len(re.findall(r'^PASS ',log,re.M))==count
 assert 'FAIL' not in log and f'PASS: all {count} bounded runtime regressions.' in log
 n+=count
assert n==r['native_checks']==509
log=gzip.decompress((here/'logs/full-build.log.gz').read_bytes()).decode();assert f'Build completed successfully ({r["build_jobs"]} jobs).' in log and 'sorryAx' not in log
log=gzip.decompress((here/'logs/project-axioms.log.gz').read_bytes()).decode();assert 'error:' not in log and 'sorryAx' not in log
assert f'PROJECT_AXIOM_AUDIT checked={r["project_declarations"]} allowed=[propext, Quot.sound, Classical.choice]' in log
print(f'PASS: {n} native controls, {r["build_jobs"]} build jobs, {r["project_declarations"]} declarations audited')
