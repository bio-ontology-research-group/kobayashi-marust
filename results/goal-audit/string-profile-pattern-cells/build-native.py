from pathlib import Path
import os,subprocess,shlex,json
root=Path.cwd();cache=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build');base=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache')
out=root/'.work/string-profile-pattern-native';out.mkdir(exist_ok=True);private=out/'lib/lean';private.mkdir(parents=True,exist_ok=True)
for top,ds,fs in os.walk(cache/'lib/lean'):
 target=private/Path(top).relative_to(cache/'lib/lean');target.mkdir(parents=True,exist_ok=True)
 for name in fs:
  p=target/name
  if not p.exists() and not p.is_symlink():p.symlink_to(Path(top)/name)
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
env['LEAN_PATH']=':'.join([str(private),str(cache/'lib/lean')]+[str(p/'.lake/build/lib/lean') for p in (base/'packages').iterdir()])
cmd0=shlex.split(json.loads((cache/'ir/KMSRIQDProbe.c.o.export.trace').read_text())['log'][0]['message'].removeprefix('.> '))
mods=['StringCharacterPartition','StringPatternPartition','StringKindAutomata','FiniteDFABoundedValues','FinitePatternLengthBound','StringProfilePatternCells','StringProfilePatternTests']
objs=[];deps=set()
for name in mods+['StringProfilePatternRuntime']:
 module='ContextCalculus/OWL/Datatypes/'+name if name in mods else name
 src=root/'lean'/f'{module}.lean' if name in mods else root/'.work'/f'{name}.lean'
 c=out/(name+'.c');obj=c.with_suffix('.o');olean=private/(module+'.olean');olean.parent.mkdir(parents=True,exist_ok=True)
 if olean.is_symlink():raise SystemExit(f'Refusing to overwrite parent dependency: {olean}')
 if obj.exists() and olean.exists() and obj.stat().st_mtime >= src.stat().st_mtime:
  objs.append(obj)
  for line in src.read_text().splitlines():
   if line.startswith('import '):deps.update(line.split()[1:])
  continue
 subprocess.run(['taskset','-c','3','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-M6144','-o',str(olean),'-c',str(c),str(src)],cwd=root/'lean' if name in mods else root,env=env,check=True)
 cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
 subprocess.run(['taskset','-c','3']+cmd,check=True);objs.append(obj)
 for line in src.read_text().splitlines():
  if line.startswith('import '):deps.update(line.split()[1:])
rsp=(cache/'bin/km-owl-reference.rsp').read_text()
rsp=rsp.replace(str(root/'lean/.lake/build/ir/KMOWLReferenceCheck.c.o.export'),str(objs[-1]))
existing={str(Path(x).resolve()) for x in shlex.split(rsp) if x.endswith('.c.o.export')}
seen=set();todo=list(deps);new_names={'ContextCalculus.OWL.Datatypes.'+n for n in mods}
while todo:
 name=todo.pop()
 if name in seen:continue
 seen.add(name)
 src=root/'lean'/(name.replace('.','/')+'.lean')
 if not src.exists():continue
 if name not in new_names:
  obj=cache/'ir'/(name.replace('.','/')+'.c.o.export')
  if str(obj.resolve()) not in existing:
   if not obj.exists():
    c=cache/'ir'/(name.replace('.','/')+'.c')
    if not c.exists():raise SystemExit(f'Missing completed parent C: {c}')
    obj=out/(name+'.dependency.o')
    cmd=[str(obj) if v.endswith('/KMSRIQDProbe.c.o.export') else str(c) if v.endswith('/KMSRIQDProbe.c') else v for v in cmd0]
    subprocess.run(['taskset','-c','3']+cmd,check=True)
   rsp+='\n"'+str(obj)+'"\n';existing.add(str(obj.resolve()))
 for line in src.read_text().splitlines():
  if line.startswith('import '):todo.extend(line.split()[1:])
rsp+='\n'+'\n'.join('"'+str(p)+'"' for p in objs[:-1])+'\n'
for x in shlex.split(rsp):
 if x.endswith('.c.o.export') and not Path(x).exists():
  replacement=root/'.work/weighted-pattern-native'/(Path(x).name.removesuffix('.c.o.export')+'.dependency.o')
  if not replacement.exists():raise SystemExit(f'Missing frozen dependency: {x}')
  rsp=rsp.replace(x,str(replacement))
rsp+='\n\"'+str(root/'.work/weighted-pattern-native/Char.dependency.o')+'\"\n'
(out/'StringProfilePatternRuntime.rsp').write_text(rsp)
subprocess.run(['taskset','-c','3',cmd0[0],'-o',str(out/'StringProfilePatternRuntime'),'@'+str(out/'StringProfilePatternRuntime.rsp')],check=True)
