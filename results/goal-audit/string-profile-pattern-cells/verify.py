#!/usr/bin/env python3
"""Verify the frozen seven-leaf proof/native receipt; --current also checks the worktree."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,tarfile
p=argparse.ArgumentParser();p.add_argument('--current',action='store_true');a=p.parse_args()
here=Path(__file__).resolve().parent;root=here.parents[2]
sha=lambda data:hashlib.sha256(data).hexdigest()
for line in (here/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split('  ',1);assert sha((here/name).read_bytes())==digest,name
m=json.loads((here/'manifest.json').read_text());new={'lean/'+n.replace('.','/')+'.lean' for n in m['modules']}
with tarfile.open(here/'new-sources.tar.gz') as archive:
 for rel,digest in m['sources'].items():
  raw=archive.extractfile(rel).read() if rel in new else subprocess.check_output(['git','show',m['base_commit']+':'+rel],cwd=root)
  assert sha(raw)==digest,rel
  if m['source_commit']:
   assert sha(subprocess.check_output(['git','show',m['source_commit']+':'+rel],cwd=root))==digest,rel+' source commit'
  if a.current:assert sha((root/rel).read_bytes())==digest,rel+' current'
for rel,digest in m['build_metadata'].items():
 raw=subprocess.check_output(['git','show',m['base_commit']+':'+rel],cwd=root)
 assert sha(raw)==digest,rel
 if a.current:assert sha((root/rel).read_bytes())==digest,rel+' current'
audits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(here/'proofs.log').read_text())
assert [n for n,_ in audits]==m['axiom_capstones'] and len(audits)==17
assert all(set(ax.replace('\n','').replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound'} for _,ax in audits)
assert 'error:' not in (here/'proofs.log').read_text()
replay=(here/'proof-replay.log').read_text()
assert 'error:' not in replay
assert re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",replay)==audits
for name in ['native.json','native-replay.json']:
 d=json.loads((here/name).read_text());assert d['exit_code']==0 and d['binary_unchanged']
 assert d['sha256']==m['native_sha256'] and d['stdout'].count('PASS ')==24
 assert '24 shared string-profile pattern controls passed' in d['stdout']
 assert d['address_limit_bytes']==3*1024**3
assert m['source_commit'], 'source commit binding missing'
failed=json.loads((here/'initial-timeout.json').read_text())
assert failed['exit_code']==124 and failed['stdout'].count('PASS ')==11
assert m['sources_unchanged_during_replay'] and not m['base_mismatch']
print(f"PASS: {len(m['sources'])} sources, 17 axiom audits, 24 native controls and replay" + ('; current sources match' if a.current else ''))
