from pathlib import Path
import os,subprocess,shlex,json
here=Path(__file__).resolve().parent;root=here.parents[2];cache=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build');base=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache');out=root/'.work/finite-pattern-replay';dest=out/'lib/lean'
for top,ds,fs in os.walk(cache/'lib/lean'):
 target=dest/Path(top).relative_to(cache/'lib/lean');target.mkdir(parents=True,exist_ok=True)
 for name in fs:
  p=target/name
  if not p.exists() and not p.is_symlink():p.symlink_to(Path(top)/name)
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
env['LEAN_PATH']=':'.join([str(dest)]+[str(p/'.lake/build/lib/lean') for p in (base/'packages').iterdir()])
cmd0=shlex.split(json.loads((cache/'ir/KMSRIQDProbe.c.o.export.trace').read_text())['log'][0]['message'].removeprefix('.> '))
objs=[]
for name in ['ContextCalculus/OWL/Datatypes/FinitePatternAutomaton','ContextCalculus/OWL/Datatypes/FinitePatternSyntax','ContextCalculus/OWL/Datatypes/FinitePatternCardinality','ContextCalculus/OWL/Datatypes/FinitePatternTests','FinitePatternRuntime']:
 src=root/'lean'/f'{name}.lean' if '/' in name else here/f'{name}.lean'
 c=out/(src.stem+'.c');obj=c.with_suffix('.o');olean=dest/(name+'.olean');olean.parent.mkdir(parents=True,exist_ok=True)
 if olean.is_symlink():olean.unlink()
 subprocess.run(['taskset','-c','3','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-M6144','-o',str(olean),'-c',str(c),str(src)],cwd=root/'lean' if '/' in name else root,env=env,check=True)
 cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
 subprocess.run(['taskset','-c','3']+cmd,check=True);objs.append(obj)
# Compile missing dependency objects without modifying the shared cache.
for c in [cache/'ir/ContextCalculus/OWL/Datatypes'/f'{n}.c' for n in ['FiniteDFACardinality','FiniteDFACount']] + [base/'packages/mathlib/.lake/build/ir/Mathlib/Computability'/f'{n}.c' for n in ['DFA','Language']]:
 obj=out/(c.stem+'.dependency.o')
 cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
 subprocess.run(['taskset','-c','3']+cmd,check=True)
 objs.insert(-1,obj)
rsp=(cache/'bin/km-owl-reference.rsp').read_text()
rsp=rsp.replace(str(root/'lean/.lake/build/ir/KMOWLReferenceCheck.c.o.export'),str(objs[-1]))
rsp+='\n'+ '\n'.join('"'+str(x)+'"' for x in objs[:-1])+'\n'
(out/'FinitePatternRuntime.rsp').write_text(rsp)
subprocess.run(['taskset','-c','3',cmd0[0],'-o',str(out/'FinitePatternRuntime'),'@'+str(out/'FinitePatternRuntime.rsp')],check=True)

import resource,time,hashlib
binary=out/'FinitePatternRuntime'
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{3})
t=time.monotonic()
r=subprocess.run([str(binary)],capture_output=True,text=True,timeout=30,preexec_fn=limits,env=dict(env,LEAN_STACK_SIZE_KB='65536'))
record=dict(exit_code=r.returncode,stdout=r.stdout,stderr=r.stderr,seconds=time.monotonic()-t,address_limit_bytes=3*1024**3,binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest())
(out/'native.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
assert r.returncode==0 and r.stdout.startswith('13 finite-pattern controls passed')
