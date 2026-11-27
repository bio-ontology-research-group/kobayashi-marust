from pathlib import Path
import os,subprocess,sys
root=Path.cwd();base=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build/lib/lean');dest=Path('/mnt/data2/leechuck/km-work/goal-data-projection-build/lib/lean');pkgs=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages')
if not dest.exists():
 for top,ds,fs in os.walk(base):
  out=dest/Path(top).relative_to(base);out.mkdir(parents=True,exist_ok=True)
  for name in fs:(out/name).symlink_to(Path(top)/name)
name=Path(sys.argv[1]);out=dest/name.with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);assert not out.is_symlink()
env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_PATH=':'.join([str(dest)]+[str(p/'.lake/build/lib/lean') for p in pkgs.iterdir()]))
raise SystemExit(subprocess.run(['taskset','-c','7','lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-o',str(out),str(name)],cwd=root/'lean',env=env).returncode)
