#!/usr/bin/env python3
"""Check exact source binding and value-length integration evidence."""
import argparse,gzip,hashlib,json,re,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent;root=here.parents[2]
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--current',action='store_true');p.add_argument('--proofs-only',action='store_true');args=p.parse_args()
m=json.loads((here/'manifest.json').read_text())
for name,want in (m['sources']|m['fixtures']).items():
 data=subprocess.check_output(['git','show',m['source_commit']+':'+name],cwd=root) if m['source_commit'] else (root/name).read_bytes()
 assert hashlib.sha256(data).hexdigest()==want,name
 if args.current:assert hashlib.sha256((root/name).read_bytes()).hexdigest()==want,name
for line in (here/'SHA256SUMS').read_text().splitlines():
 want,name=line.split('  ',1);assert hashlib.sha256((here/name).read_bytes()).hexdigest()==want,name
logs='\n'.join((here/f).read_text() for f in m['proof_logs'])
assert 'error:' not in logs and 'sorryAx' not in logs
rows=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",logs)
assert len(rows)==m['audit_count']
for name,raw in rows:assert {s.strip() for s in raw.split(',')} <= {'propext','Classical.choice','Quot.sound'},name
assert set(m['capstones']) <= {x[0] for x in rows}
def check_native(filename,count):
 records=[json.loads(x) for x in (here/filename).read_text().splitlines()]
 checks=[x for x in records if 'pass' in x]
 assert len(checks)==count and all(x['pass'] for x in checks),filename
 assert records[-1]['binary_unchanged']
 assert records[0]['address_limit_bytes']==6*1024**3
 return records
check_native('native-before.jsonl',37)
b=json.loads((here/'integration-status.json').read_text())
assert b['status']=='passed' and b['sources_unchanged']
assert 'Build completed successfully (12826 jobs).' in gzip.decompress((here/'integration-build.log.gz').read_bytes()).decode()
if m['source_commit']:
 for name,want in b['sources'].items():
  raw=subprocess.check_output(['git','show',m['source_commit']+':'+name],cwd=root)
  assert hashlib.sha256(raw).hexdigest()==want,name
if not args.proofs_only:
 check_native('native-after.jsonl',37)
 check_native('string-lengths-after.jsonl',28)
 check_native('refined-strings-after.jsonl',15)
 for name in ['native-after.jsonl','string-lengths-after.jsonl','refined-strings-after.jsonl']:
  first=json.loads((here/name).read_text().splitlines()[0]);assert first['sha256']==m['after_binary_sha256']
 state=json.loads((here/'native-status.json').read_text());assert state['sources_unchanged'] and state['binaries_unchanged']
 assert state['binary_sha256']==m['after_binary_sha256']
 print(f'verified {len(m["sources"])} source hashes, {len(rows)} standard-axiom audits, 37 before + 80 after native controls')
else:
 print(f'verified {len(m["sources"])} source hashes, {len(rows)} standard-axiom audits and 37 before controls; native-after not checked')
