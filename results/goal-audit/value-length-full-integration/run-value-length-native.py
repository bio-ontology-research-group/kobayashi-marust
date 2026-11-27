import datetime,hashlib,json,os,subprocess,shutil
from pathlib import Path
repo=Path('/mnt/data1/leechuck/km-work/wt/goal-finite-enumeration');work=Path('/mnt/data2/leechuck/km-work/value-length-native');work.mkdir(exist_ok=True)
build=json.loads((repo/'.work/value-length-full-build/build-status.json').read_text());assert build['status']=='passed' and build['sources_unchanged']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for name,h in build['sources'].items():assert sha(repo/name)==h,name
original=repo/'lean/.lake/build/bin/km-owl-reference';binary=work/'km-owl-reference';subprocess.run(['cp','--reflink=auto',str(original),str(binary)],check=True)
state=dict(started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),binary_sha256=sha(binary),steps=[],sources=build['sources'])
for folder in ['value-lengths','string-lengths','refined-strings']:
 for p in (repo/'lean/testdata'/folder).rglob('*'):
  if p.is_file() and p.suffix in ['.py','.ofn','.tsv']:state['sources'][str(p.relative_to(repo))]=sha(p)
def save():(work/'status.json').write_text(json.dumps(state,indent=2)+'\n')
save()
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2',TMPDIR=str(repo/'.work/tmp'))
for folder in ['value-lengths','string-lengths','refined-strings']:
 row=dict(step=folder,status='running');state['steps'].append(row);save()
 cmd=['python3',str(repo/'lean/testdata'/folder/'check.py'),str(binary)]
 if folder!='refined-strings':cmd+=['--cpu','8']
 with (work/(folder+'.jsonl')).open('w') as log:
  code=subprocess.run(['taskset','-c','8']+cmd,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1500).returncode
 row.update(status='passed' if code==0 else 'failed',exit_code=code);save();print(folder,row['status'],flush=True)
state.update(binaries_unchanged=sha(binary)==state['binary_sha256'],sources_unchanged=all(sha(repo/p)==h for p,h in state['sources'].items()),finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save()
raise SystemExit(0 if state['binaries_unchanged'] and state['sources_unchanged'] and all(x['status']=='passed' for x in state['steps']) else 1)
