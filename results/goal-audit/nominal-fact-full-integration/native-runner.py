import datetime,hashlib,json,os,subprocess,shutil,tarfile
from pathlib import Path
repo=Path('/mnt/data1/leechuck/km-work/wt/goal-finite-enumeration');lean=repo/'lean'
buildstate=json.loads((repo/'.work/nominal-fact-integration/build-status.json').read_text())
assert buildstate['status']=='passed' and buildstate['sources_unchanged']
work=Path('/mnt/data2/leechuck/km-work/nominal-fact-integrated-native');work.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bins={n:lean/'.lake/build/bin'/n for n in ['km-owl-reference','km-owl-general-publication','km-owl-general-rule-publication','km-general-rule-query-tests','km-general-nominal-tests','km-general-loop-free-tests','km-owl-general-query-publication','km-owl-general-query-batch-publication','km-sriqd-probe']}
bins['km']=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-rust-target/debug/km')
state=dict(rust_source_commit='2eea8915',started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sources=buildstate['sources'],binary_sha256={n:sha(p) for n,p in bins.items()},steps=[])
state['rust_engine_tree']=subprocess.check_output(['git','rev-parse','2eea8915:engine'],cwd=repo).decode().strip()
assert subprocess.check_output(['git','rev-parse','HEAD:engine'],cwd=repo).decode().strip()==state['rust_engine_tree']
assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no','--','engine'],cwd=repo)
# Include precisely the test files used by this run; unrelated new proofs may be developed alongside it.
for folder in ['general-query-publication','general-query-batch-publication','general-query-self','string-lengths','refined-strings','general-rules','general-nominal','general-nominals','general-publication']:
 for p in (lean/'testdata'/folder).rglob('*'):
  if p.is_file() and p.suffix in ['.py','.lean','.ofn','.json','.hint','.tsv']:state['sources'][str(p.relative_to(repo))]=sha(p)
# Preserve exact source and linked binaries before allowing the next repair.
for path,digest in state['sources'].items():assert sha(repo/path)==digest,path
with tarfile.open(work/'source.tar.gz','w:gz') as archive:
 for path in sorted(state['sources']):archive.add(repo/path,arcname=path,recursive=False)
(work/'bin').mkdir(exist_ok=True)
for name,p in list(bins.items()):
 dest=work/'bin'/name
 subprocess.run(['cp','--reflink=auto',str(p),str(dest)],check=True)
 assert sha(dest)==state['binary_sha256'][name]
 bins[name]=dest
prior=json.loads((repo/'.work/nominal-fact-integration/rule-query-tests/results.json').read_text())
assert len(prior['tests'])==14 and all(x['ok'] for x in prior['tests'])
assert prior['binary_sha256']==state['binary_sha256']['km-general-rule-query-tests']
shutil.copy2(repo/'.work/nominal-fact-integration/rule-query-tests/results.json',work/'prior-rule-query-results.json')
state['prior_rule_checks']=14
state['snapshot_ready_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
def save():(work/'status.json').write_text(json.dumps(state,indent=2)+'\n')
save();print('SNAPSHOT_READY',str(work),flush=True)
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2',TMPDIR=str(repo/'.work/tmp'))
commands=[
 ('typed-query-publication',['python3','lean/testdata/general-query-publication/check.py','--binary',bins['km-owl-general-query-publication'],'--workdir',work/'typed-query-tests','--cpu','8']),
 ('query-batch-publication',['python3','lean/testdata/general-query-batch-publication/check.py','--binary',bins['km-owl-general-query-batch-publication'],'--workdir',work/'query-batch-tests','--cpu','8']),
 ('query-self',['python3','lean/testdata/general-query-self/check.py','--binary',bins['km-owl-general-query-publication'],'--workdir',work/'query-self-tests','--cpu','8']),
 ('string-lengths',['python3','lean/testdata/string-lengths/check.py',bins['km-owl-reference'],'--cpu','8']),
 ('refined-strings',['python3','lean/testdata/refined-strings/check.py',bins['km-owl-reference']]),
 ('general-rule-publication',['python3','lean/testdata/general-rules/publication_check.py','--binary',bins['km-owl-general-rule-publication'],'--workdir',work/'rule-publication-tests','--cpu','8']),
 ('general-reference',['python3','lean/testdata/general-nominal/check.py','--binary',bins['km-owl-reference'],'--workdir',work/'reference-tests','--cpu','8']),
 ('general-publication',['python3','lean/testdata/general-publication/check.py','--binary',bins['km-owl-general-publication'],'--workdir',work/'publication-tests','--cpu','8']),
 ('ordinary-search',['python3','lean/testdata/general-nominals/check.py',bins['km-general-nominal-tests'],'--cpu','8']),
 ('loop-free-search',['python3','lean/testdata/general-nominals/check.py',bins['km-general-loop-free-tests'],'--checks','6','--cpu','8']),
 ('primary-rule-publication',['python3','lean/testdata/general-rules/publication_check.py','--binary',bins['km-owl-general-publication'],'--workdir',work/'primary-rule-tests','--cpu','8','--acceptance-format','owl-general-publication-v1']),
 ('production-classification',['python3','lean/testdata/general-publication/production.py','--km',bins['km'],'--checker',bins['km-owl-general-publication'],'--workdir',work/'production-tests','--cpu','8']),
 ('production-incremental',['python3','lean/testdata/general-publication/incremental.py','--km',bins['km'],'--checker',bins['km-owl-general-publication'],'--workdir',work/'incremental-tests','--cpu','8']),
 ('production-rendering',['python3','lean/testdata/general-publication/rendering.py','--km',bins['km'],'--checker',bins['km-owl-general-publication'],'--workdir',work/'rendering-tests','--cpu','8']),
]
for label,cmd in commands:
 row=dict(step=label,status='running',command=list(map(str,cmd)),started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());state['steps'].append(row);save()
 with (work/(label+'.log')).open('w') as log:
  try:r=subprocess.run(['taskset','-c','8']+row['command'],cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=2400);code=r.returncode
  except subprocess.TimeoutExpired:code=124
 row.update(exit_code=code,status='passed' if code==0 else 'failed',finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save();print(label,row['status'],flush=True)
state.update(live_sources_unchanged=all(sha(repo/p)==h for p,h in state['sources'].items()),binaries_unchanged=all(sha(p)==state['binary_sha256'][n] for n,p in bins.items()),finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save()
raise SystemExit(0 if state['binaries_unchanged'] and all(s['status']=='passed' for s in state['steps']) else 1)
