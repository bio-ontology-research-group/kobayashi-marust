#!/usr/bin/env python3
"""Verify the source-bound proof-root/query build and preservation evidence."""
import argparse,gzip,hashlib,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--artifacts',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2]
r=json.loads((here/'receipt.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
for path,h in r['evidence'].items():assert sha((here/path).read_bytes())==h,path
b=json.loads((here/'build-status.json').read_text())
assert b['status']=='passed' and b['sources_unchanged']
assert [x['status'] for x in b['stages']]==['passed','passed']
assert b['source_commit']==r['source_commit']
for path,h in (b['sources']|{r['harness_source']:r['harness_sha256']}).items():
 assert sha(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=root))==h,path
assert r['targets']==['ContextCalculus','km-owl-general-query-publication']
log=gzip.decompress((here/'root-and-query-native-build.log.gz').read_bytes()).decode()
audit=gzip.decompress((here/'project-axiom-audit.log.gz').read_bytes()).decode()
assert 'sorryAx' not in log+audit and 'error:' not in log+audit
assert f'Build completed successfully ({r["build_jobs"]} jobs).' in log
assert f'PROJECT_AXIOM_AUDIT checked={r["project_declarations"]} allowed=[propext, Quot.sound, Classical.choice]' in audit
rows=dict(re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log))
for name in ['KMOWLGeneralQueryPublication.publish_sound','KMOWLGeneralQueryPublication.publishDecision_sound']:
 assert name in rows and {x.strip() for x in rows[name].split(',')}<={'propext','Quot.sound','Classical.choice'},name
m=json.loads((here/'binary-manifest.json').read_text());assert m['source_commit']==r['source_commit'] and m['sources']==b['sources']
n=json.loads((here/'candidate-preservation.json').read_text())
assert n['binary_sha256']==m['sha256'] and len(n['tests'])==r['candidate_controls']==59
assert len({t['name'] for t in n['tests']})==59
for t in n['tests']:
 assert t['ok'] and t['exit_code']==t['expected_exit'],t['name']
 if t['expected_exit']!=0:assert not t['stdout'].strip(),t['name']
 else:
  w=json.loads(t['stdout']);assert set(w)=={'format','accepted','source','query','answer'}
  assert w['format']=='owl-typed-query-publication-v1' and w['accepted'] is True and type(w['answer']) is bool
if a.artifacts:assert sha(Path(m['binary']).read_bytes())==m['sha256']
print(f'PASS: {r["build_jobs"]} root/query jobs, {r["project_declarations"]} audited declarations,59 preserved candidate controls')
