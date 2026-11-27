from pathlib import Path
import os,subprocess,shlex,json
here=Path(__file__).resolve().parent;root=here.parents[2];cache=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build');base=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache');out=root/'.work/nominal-fact-replay';dest=out/'lib/lean'
for top,ds,fs in os.walk(cache/'lib/lean'):
 target=dest/Path(top).relative_to(cache/'lib/lean');target.mkdir(parents=True,exist_ok=True)
 for name in fs:
  p=target/name
  if not p.exists() and not p.is_symlink():p.symlink_to(Path(top)/name)
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
env['LEAN_PATH']=':'.join([str(dest)]+[str(p/'.lake/build/lib/lean') for p in (base/'packages').iterdir()])
cmd0=shlex.split(json.loads((cache/'ir/KMSRIQDProbe.c.o.export.trace').read_text())['log'][0]['message'].removeprefix('.> '))
objs=[]
for name in ['ContextCalculus/SRIQN/SupportedConcepts', 'ContextCalculus/SRIQN/NominalPartition', 'ContextCalculus/SRIQN/BidirectionalTypes', 'ContextCalculus/SRIQN/NominalFamilySearch', 'ContextCalculus/SRIQN/NominalCoreTypes', 'ContextCalculus/SRIQN/C2aNominalCoreSearch', 'ContextCalculus/SRIQN/NominalFactSemantics', 'ContextCalculus/SRIQN/NominalFactAugment', 'ContextCalculus/SRIQN/NominalFactClosure', 'ContextCalculus/SRIQN/NominalFactPreprocess', 'KeyPreparedRun']:
 src=root/'lean'/f'{name}.lean' if '/' in name else here/f'{name}.lean'
 c=out/(src.stem+'.c');obj=c.with_suffix('.o');olean=dest/(name+'.olean');olean.parent.mkdir(parents=True,exist_ok=True)
 if olean.is_symlink():olean.unlink()
 subprocess.run(['taskset','-c','3','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-M6144','-o',str(olean),'-c',str(c),str(src)],cwd=root/'lean' if '/' in name else root,env=env,check=True)
 cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
 subprocess.run(['taskset','-c','3']+cmd,check=True);objs.append(obj)
rsp=(cache/'bin/km-general-rule-query-tests.rsp').read_text()
rsp=rsp.replace(str(root/'lean/.lake/build/ir/GeneralRuleQueryTests.c.o.export'),str(objs[-1]))
rsp+='\n'+ '\n'.join('"'+str(x)+'"' for x in objs[:-1])+'\n'
# Seeded mathlib caches may provide C but no standalone exported object.
for x in shlex.split(rsp):
 if x.endswith('.c.o.export') and not Path(x).exists():
  c=Path(x.removesuffix('.o.export'));obj=out/(c.stem+'.dependency.o')
  if not c.exists(): raise SystemExit(f'Matching completed native cache required: {c}')
  cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
  subprocess.run(['taskset','-c','3']+cmd,check=True);rsp=rsp.replace(x,str(obj))
(out/'KeyPreparedRun.rsp').write_text(rsp)
subprocess.run(['taskset','-c','3',cmd0[0],'-o',str(out/'KeyPreparedRun'),'@'+str(out/'KeyPreparedRun.rsp')],check=True)

import resource,time,hashlib
binary=out/'KeyPreparedRun';rows=[]
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{3})
for case,want in [('equal','false'),('fresh','true')]:
 start=time.monotonic()
 run=subprocess.run([str(binary),case],capture_output=True,text=True,timeout=30,preexec_fn=limits,env=dict(env,LEAN_STACK_SIZE_KB='65536'))
 row=dict(case=case,exit_code=run.returncode,stdout=run.stdout,stderr=run.stderr,seconds=time.monotonic()-start,address_limit_bytes=3*1024**3,binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest())
 rows.append(row);print(json.dumps(row),flush=True)
 assert run.returncode==0 and 'consistent='+want+'\n' in run.stdout
(out/'native.json').write_text(json.dumps(rows,indent=2)+'\n')
