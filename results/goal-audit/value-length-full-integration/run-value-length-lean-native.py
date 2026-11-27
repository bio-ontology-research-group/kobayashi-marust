import datetime,hashlib,json,os,subprocess,tarfile
from pathlib import Path
repo=Path('/mnt/data1/leechuck/km-work/wt/goal-finite-enumeration');work=Path('/mnt/data2/leechuck/km-work/value-length-lean-native');work.mkdir(exist_ok=True);(work/'bin').mkdir(exist_ok=True)
build=json.loads((repo/'.work/value-length-full-build/build-status.json').read_text());assert build['status']=='passed' and build['sources_unchanged']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bins={n:repo/'lean/.lake/build/bin'/n for n in ['km-owl-reference','km-owl-general-publication','km-owl-general-rule-publication','km-general-rule-query-tests','km-general-nominal-tests','km-general-loop-free-tests','km-owl-general-query-publication','km-owl-general-query-batch-publication']}
state=dict(started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sources=build['sources'],binary_sha256={n:sha(p) for n,p in bins.items()},steps=[])
for folder in ['general-query-publication','general-query-batch-publication','general-query-self','general-rules','general-nominal','general-nominals','general-publication']:
 for p in (repo/'lean/testdata'/folder).rglob('*'):
  if p.is_file() and p.suffix in ['.py','.lean','.ofn','.json','.hint','.tsv']:state['sources'][str(p.relative_to(repo))]=sha(p)
for path,h in state['sources'].items():assert sha(repo/path)==h,path
with tarfile.open(work/'source.tar.gz','w:gz') as tar:
 for path in sorted(state['sources']):tar.add(repo/path,arcname=path,recursive=False)
for n,p in list(bins.items()):
 d=work/'bin'/n;subprocess.run(['cp','--reflink=auto',str(p),str(d)],check=True);assert sha(d)==state['binary_sha256'][n];bins[n]=d
def save():(work/'status.json').write_text(json.dumps(state,indent=2)+'\n')
save()
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2',TMPDIR=str(repo/'.work/tmp'))
commands=[]
for label,folder,binary,harness,extra in [
 ('single-query','general-query-publication','km-owl-general-query-publication','check.py',[]),
 ('batch-query','general-query-batch-publication','km-owl-general-query-batch-publication','check.py',[]),
 ('self-query','general-query-self','km-owl-general-query-publication','check.py',[]),
 ('rule-query','general-rules','km-general-rule-query-tests','check.py',[]),
 ('rule-publication','general-rules','km-owl-general-rule-publication','publication_check.py',[]),
 ('reference','general-nominal','km-owl-reference','check.py',[]),
 ('publication','general-publication','km-owl-general-publication','check.py',[]),
 ('primary-rules','general-rules','km-owl-general-publication','publication_check.py',['--acceptance-format','owl-general-publication-v1'])]:
 commands.append((label,['python3',str(repo/'lean/testdata'/folder/harness),'--binary',str(bins[binary]),'--workdir',str(work/(label+'-tests')),'--cpu','8']+extra))
for label,binary,count in [('ordinary','km-general-nominal-tests',8),('loop-free','km-general-loop-free-tests',6)]:
 commands.append((label,['python3',str(repo/'lean/testdata/general-nominals/check.py'),str(bins[binary]),'--checks',str(count),'--cpu','8']))
for label,cmd in commands:
 row=dict(step=label,status='running',command=cmd);state['steps'].append(row);save()
 with (work/(label+'.log')).open('w') as log:
  try:code=subprocess.run(['taskset','-c','8']+cmd,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1500).returncode
  except subprocess.TimeoutExpired:code=124
 row.update(status='passed' if code==0 else 'failed',exit_code=code);save();print(label,row['status'],flush=True)
state.update(binaries_unchanged=all(sha(p)==state['binary_sha256'][n] for n,p in bins.items()),sources_unchanged=all(sha(repo/p)==h for p,h in state['sources'].items()),finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save()
raise SystemExit(0 if state['binaries_unchanged'] and state['sources_unchanged'] and all(x['status']=='passed' for x in state['steps']) else 1)
