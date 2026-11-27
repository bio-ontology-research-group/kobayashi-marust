import datetime,hashlib,json,os,subprocess,tarfile
from pathlib import Path
repo=Path('/mnt/data1/leechuck/km-work/wt/goal-finite-enumeration')
work=Path('/mnt/data2/leechuck/km-work/value-length-production');work.mkdir(exist_ok=True);(work/'bin').mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
km=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-rust-target/debug/km')
assert sha(km)=='b5933025de0fce5090eeadd1350c607028292e5a68cfd5e975bf02fbd154b521'
checker=Path('/mnt/data2/leechuck/km-work/value-length-lean-native/bin/km-owl-general-publication')
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo).decode().strip()
assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no','--','engine'],cwd=repo)
bins={'km':km,'km-owl-general-publication':checker}
state=dict(rust_source_commit=head,rust_engine_tree=subprocess.check_output(['git','rev-parse',head+':engine'],cwd=repo).decode().strip(),started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sources={},binary_sha256={n:sha(p) for n,p in bins.items()},steps=[])
for path in subprocess.check_output(['git','ls-files','engine'],cwd=repo).decode().splitlines():state['sources'][path]=sha(repo/path)
for p in (repo/'lean/testdata/general-publication').rglob('*'):
 if p.is_file() and p.suffix in ['.py','.ofn','.json']:state['sources'][str(p.relative_to(repo))]=sha(p)
with tarfile.open(work/'source.tar.gz','w:gz') as tar:
 for path in sorted(state['sources']):tar.add(repo/path,arcname=path,recursive=False)
for n,p in list(bins.items()):
 dest=work/'bin'/n;subprocess.run(['cp','--reflink=auto',str(p),str(dest)],check=True);assert sha(dest)==state['binary_sha256'][n];bins[n]=dest
def save():(work/'status.json').write_text(json.dumps(state,indent=2)+'\n')
save();print('SNAPSHOT_READY',flush=True)
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2',TMPDIR=str(repo/'.work/tmp'))
for label in ['production','incremental','rendering']:
 cmd=['python3',str(repo/'lean/testdata/general-publication'/(label+'.py')),'--km',str(bins['km']),'--checker',str(bins['km-owl-general-publication']),'--workdir',str(work/(label+'-tests')),'--cpu','8']
 row=dict(step=label,status='running',command=cmd);state['steps'].append(row);save()
 with (work/(label+'.log')).open('w') as log:
  try:code=subprocess.run(['taskset','-c','8']+cmd,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=2400).returncode
  except subprocess.TimeoutExpired:code=124
 row.update(status='passed' if code==0 else 'failed',exit_code=code);save();print(label,row['status'],flush=True)
state.update(sources_unchanged=all(sha(repo/p)==h for p,h in state['sources'].items()),binaries_unchanged=all(sha(p)==state['binary_sha256'][n] for n,p in bins.items()),finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save()
raise SystemExit(0 if state['sources_unchanged'] and state['binaries_unchanged'] and all(x['status']=='passed' for x in state['steps']) else 1)
