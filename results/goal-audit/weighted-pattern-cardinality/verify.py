#!/usr/bin/env python3
"""Verify source binding, kernel axiom audits and bounded native observations."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent;root=here.parents[2]
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--current',action='store_true');args=p.parse_args()
m=json.loads((here/'manifest.json').read_text())
for name,want in m['sources'].items():
 data=subprocess.check_output(['git','show',m['source_commit']+':'+name],cwd=root) if m['source_commit'] else (root/name).read_bytes()
 assert hashlib.sha256(data).hexdigest()==want,name
 if args.current:assert hashlib.sha256((root/name).read_bytes()).hexdigest()==want,name
for line in (here/'SHA256SUMS').read_text().splitlines():
 want,name=line.split('  ',1);assert hashlib.sha256((here/name).read_bytes()).hexdigest()==want,name
log=(here/'build.log').read_text();assert 'error:' not in log and 'sorryAx' not in log
rows=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log)
assert len(rows)==24
for name,raw in rows:assert {s.strip() for s in raw.split(',')} <= {'propext','Classical.choice','Quot.sound'},name
assert [x[0] for x in rows[-14:]]==m['capstones']
assert (here/'capstones.txt').read_text().splitlines()==m['capstones']
for filename in ['before.json','table-only.json','after.json','replay-native.json']:
 record=json.loads((here/filename).read_text())
 assert record['exit_code']==0 and record['seconds']<30
 assert record['address_limit_bytes']==3*1024**3
 assert '12 weighted Unicode pattern controls passed' in record['stdout']
 if filename in ['after.json','replay-native.json']:
  assert '3 shared-window boundary controls passed' in record['stdout']
after=json.loads((here/'after.json').read_text());assert after['binary_sha256']==m['native_binary_sha256']
print(f'verified {len(m["sources"])} source hashes, 14 new + 10 prerequisite standard-axiom audits, 15 native controls and independent replay')
