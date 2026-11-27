from pathlib import Path
import os,subprocess,json,shlex
root=Path.cwd();out=root/'.work/role-query-diagnostic/native';out.mkdir(exist_ok=True);cache=root/'lean/.lake/build';dest=Path('/mnt/data2/leechuck/km-work/goal-data-projection-build/lib/lean');pkgs=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages')
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_PATH=':'.join([str(dest)]+[str(p/'.lake/build/lib/lean') for p in pkgs.iterdir()]))
cmd0=shlex.split(json.loads((cache/'ir/KMOWLGeneralQueryPublication.c.o.export.trace').read_text())['log'][0]['message'].removeprefix('.> '))
objects=[]
for name in ['ContextCalculus/SRIQD/DataSubjectProjection','ContextCalculus/SRIQN/NominalFactShared','ContextCalculus/SRIQN/NominalFactRoleClosure','ContextCalculus/SRIQN/NominalFactSharedSearch','ContextCalculus/SRIQN/ProjectedDataReduction','ProjectedQueryProbe']:
 src=root/'lean'/(name+'.lean') if '/' in name else root/'.work/role-query-diagnostic'/(name+'.lean')
 c=out/(src.stem+'.c');obj=c.with_suffix('.o');olean=dest/(name+'.olean');assert not olean.is_symlink()
 if os.environ.get('PROBE_ONLY') and name!='ProjectedQueryProbe':objects.append(obj);continue
 subprocess.run(['taskset','-c','7','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-M6144','-o',str(olean),'-c',str(c),str(src)],cwd=root/'lean' if '/' in name else src.parent,env=env,check=True)
 cmd=[str(obj) if v.endswith('/KMOWLGeneralQueryPublication.c.o.export') else str(c) if v.endswith('/KMOWLGeneralQueryPublication.c') else v for v in cmd0]
 subprocess.run(['taskset','-c','7',*cmd],check=True);objects.append(obj)
rsp=(cache/'bin/km-owl-general-query-publication.rsp').read_text()
rsp=rsp.replace(str(root/'lean/.lake/build/ir/KMOWLGeneralQueryPublication.c.o.export'),str(objects[-1]))
for overlay in Path('/mnt/data2/leechuck/km-work/goal-mathlib-native-overlay').rglob('*.c.o.export'):
 old='/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages/mathlib/.lake/build/ir/Mathlib/'+str(overlay.relative_to('/mnt/data2/leechuck/km-work/goal-mathlib-native-overlay'));rsp=rsp.replace(old,str(overlay))
rsp=rsp.replace('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages/mathlib/.lake/build/ir/Mathlib/Data/List/ReduceOption.c.o.export','/mnt/data2/leechuck/km-work/goal-mathlib-native-overlay/List/ReduceOption.c.o.export')
rsp+='\n'+'\n'.join('"'+str(p)+'"' for p in objects[:-1])+'\n';(out/'probe.rsp').write_text(rsp)
subprocess.run(['taskset','-c','7',cmd0[0],'-o',str(out/'ProjectedQueryProbe'),'@'+str(out/'probe.rsp')],check=True)
