from pathlib import Path
import os, subprocess, sys
root=Path(__file__).resolve().parents[1]
output_root=Path('/mnt/data2/leechuck/km-work/goal-query-reductions-build/lib/lean')
stable=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build/lib/lean')
packages=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages')
name=Path(sys.argv[1]); output=output_root/name.with_suffix('.olean')
output.parent.mkdir(parents=True,exist_ok=True)
if output.is_symlink(): raise SystemExit('Refusing to write dependency symlink')
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2')
env['LEAN_PATH']=':'.join([str(output_root),'/mnt/data2/leechuck/km-work/goal-fresh-top-build/lib/lean',str(stable)]+[str(p/'.lake/build/lib/lean') for p in packages.iterdir()])
raise SystemExit(subprocess.run(['taskset','-c','3','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-o',str(output),str(name)],cwd=root/'lean',env=env).returncode)
