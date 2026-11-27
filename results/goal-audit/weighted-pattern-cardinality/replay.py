from pathlib import Path
import os,subprocess,shlex,json
here=Path(__file__).resolve().parent;root=here.parents[2];cache=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build');base=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache');out=root/'.work/weighted-pattern-replay';dest=out/'lib/lean'
for top,ds,fs in os.walk(cache/'lib/lean'):
 target=dest/Path(top).relative_to(cache/'lib/lean');target.mkdir(parents=True,exist_ok=True)
 for name in fs:
  p=target/name
  if not p.exists() and not p.is_symlink():p.symlink_to(Path(top)/name)
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
env['LEAN_PATH']=':'.join([str(dest)]+[str(p/'.lake/build/lib/lean') for p in (base/'packages').iterdir()])
cmd0=shlex.split(json.loads((cache/'ir/KMSRIQDProbe.c.o.export.trace').read_text())['log'][0]['message'].removeprefix('.> '))
objs=[]
for name in ['ContextCalculus/OWL/Datatypes/FinitePatternAutomaton', 'ContextCalculus/OWL/Datatypes/FinitePatternSyntax', 'ContextCalculus/OWL/Datatypes/FinitePatternCardinality', 'ContextCalculus/OWL/Datatypes/PatternCharacterPartition', 'ContextCalculus/OWL/Datatypes/DescendingDFA', 'ContextCalculus/OWL/Datatypes/FiniteTransitionTable', 'ContextCalculus/OWL/Datatypes/WeightedCountWindow', 'ContextCalculus/OWL/Datatypes/FinitePatternWeighted', 'ContextCalculus/OWL/Datatypes/FinitePatternCountAPI', 'ContextCalculus/OWL/Datatypes/FinitePatternWeightedTests', 'WeightedPatternRuntime']:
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
for name in ['FiniteDFACardinality','FiniteDFACount','FiniteDFAWeighted']:
 c=cache/'ir/ContextCalculus/OWL/Datatypes'/(name+'.c')
 original=str(c)+'.o.export'
 if original not in rsp:
  obj=out/(name+'.dependency.o')
  cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
  subprocess.run(['taskset','-c','3']+cmd,check=True);rsp+='\n"'+str(obj)+'"\n'
c=base/'packages/mathlib/.lake/build/ir/Mathlib/Data/Char.c';obj=out/'Char.dependency.o'
cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
subprocess.run(['taskset','-c','3']+cmd,check=True);rsp+='\n"'+str(obj)+'"\n'
(out/'WeightedPatternRuntime.rsp').write_text(rsp)
subprocess.run(['taskset','-c','3',cmd0[0],'-o',str(out/'WeightedPatternRuntime'),'@'+str(out/'WeightedPatternRuntime.rsp')],check=True)

import resource,time,hashlib
binary=out/'WeightedPatternRuntime'
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{3})
t=time.monotonic()
r=subprocess.run([str(binary)],capture_output=True,text=True,timeout=30,preexec_fn=limits,env=dict(env,LEAN_STACK_SIZE_KB='65536'))
record=dict(exit_code=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-t,address_limit_bytes=3*1024**3,binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest())
(out/'native.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
assert r.returncode==0 and '12 weighted Unicode pattern controls passed' in r.stdout and '3 shared-window boundary controls passed' in r.stdout
