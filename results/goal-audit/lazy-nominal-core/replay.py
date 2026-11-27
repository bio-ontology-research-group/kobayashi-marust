from pathlib import Path
import os,subprocess,shlex,json
here=Path(__file__).resolve().parent;root=here.parents[2];cache=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build');base=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache');out=root/'.work/lazy-core-replay';dest=out/'lib/lean'
for top,ds,fs in os.walk(cache/'lib/lean'):
 target=dest/Path(top).relative_to(cache/'lib/lean');target.mkdir(parents=True,exist_ok=True)
 for name in fs:
  p=target/name
  if not p.exists() and not p.is_symlink():p.symlink_to(Path(top)/name)
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
env['LEAN_PATH']=':'.join([str(dest)]+[str(p/'.lake/build/lib/lean') for p in (base/'packages').iterdir()])
cmd0=shlex.split(json.loads((cache/'ir/KMSRIQDProbe.c.o.export.trace').read_text())['log'][0]['message'].removeprefix('.> '))
objs=[]
for name in ['ContextCalculus/SRIQN/LazyCoreCheck','ContextCalculus/SRIQN/LazyCoreLoopFree','ContextCalculus/SRIQN/LazyCoreCheckTests','ContextCalculus/SRIQN/LazyCoreLoopFreeTests','LazyCoreRuntime']:
 src=root/'lean'/f'{name}.lean' if '/' in name else here/f'{name}.lean'
 c=out/(src.stem+'.c');obj=c.with_suffix('.o');olean=dest/(name+'.olean');olean.parent.mkdir(parents=True,exist_ok=True)
 if olean.is_symlink():olean.unlink()
 subprocess.run(['taskset','-c','3','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-M2048','-o',str(olean),'-c',str(c),str(src)],cwd=root/'lean' if '/' in name else root,env=env,check=True)
 cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
 subprocess.run(['taskset','-c','3']+cmd,check=True);objs.append(obj)
rsp=(cache/'bin/km-owl-reference.rsp').read_text()
rsp=rsp.replace(str(root/'lean/.lake/build/ir/KMOWLReferenceCheck.c.o.export'),str(objs[-1]))
rsp+='\n'+ '\n'.join('"'+str(x)+'"' for x in objs[:-1])+'\n'
(out/'LazyCoreRuntime.rsp').write_text(rsp)
subprocess.run(['taskset','-c','3',cmd0[0],'-o',str(out/'LazyCoreRuntime'),'@'+str(out/'LazyCoreRuntime.rsp')],check=True)
