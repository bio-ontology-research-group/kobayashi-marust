#!/usr/bin/env python3
"""Verify the frozen Java boundary evidence, with optional external artifacts."""
from pathlib import Path
import argparse,hashlib,json,subprocess
parser=argparse.ArgumentParser()
parser.add_argument('--current',action='store_true',help='require original Java sources in the live worktree rather than their committed snapshot')
parser.add_argument('--artifacts',action='store_true',help='also verify external class files, jars and native binaries')
args=parser.parse_args();base=Path(__file__).resolve().parent;root=base.parents[2]
receipt=json.loads((base/'receipt.json').read_text())
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def check(record,external=False):
 p=Path(record['path']) if external else root/record['path']
 if sha(p)!=record['sha256']:raise SystemExit('Hash mismatch: '+str(p))
# This receipt precedes the separately checked hierarchy restoration. Preserve
# its original hashes and validate source bytes against the actual old commit.
for record in receipt['sources']+[receipt['report']]:
 if args.current:check(record)
 else:
  content=subprocess.check_output(['git','show','feb0518e8b839a9755c13f176613cc2a945d8dfc:'+record['path']],cwd=root)
  assert hashlib.sha256(content).hexdigest()==record['sha256'],record['path']
for record in receipt['logs']+[receipt['native_run']]:check(record)
native=json.loads((root/receipt['native_run']['path']).read_text())
assert native['exit']==0
for binary in native['binaries']:
 assert binary['sha256_before']==binary['sha256_after']
 if args.artifacts:check({'path':binary['path'],'sha256':binary['sha256_before']},True)
if args.artifacts:
 check(native['wrapper'],True)
 for record in receipt['artifacts']+receipt['libraries']:check(record,True)
assert 'OK (11 tests)' in (base/'strict-java-boundary-tests.log').read_text()
assert 'OK (6 tests)' in (base/'strict-java-native-frozen-tests.log').read_text()
initial=(base/'strict-java-mode-off-tests.log').read_text()
assert 'Tests run: 48,  Failures: 2' in initial and initial.count('java.nio.file.NoSuchFileException: target/stub-runs')==2
assert (base/'strict-java-mode-off-fixture-rerun.log').read_text().count('1 run, 0 failures')==2
print('PASS: 11 strict tests, 6 frozen native groups (32 query controls), 48 mode-off tests after two fixture reruns')
print('PASS: native binary hashes agree before/after the final run; source and log hashes agree')
print('Historical feb0518e evidence only; later hierarchy changes have a separate receipt. Optional artifact checks require the original external build outputs.')
