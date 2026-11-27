#!/usr/bin/env python3
"""Compile only the two array-counter modules and emit their generated C."""
from pathlib import Path
import argparse, json, os, subprocess
here = Path(__file__).resolve().parent
root = here.parents[2]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--cache', type=Path, default=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache'))
p.add_argument('--dependencies', type=Path, default=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-build/lib/lean'))
p.add_argument('--output', type=Path, default=root / '.work/weighted-array-replay')
p.add_argument('--cpu', type=int, default=6)
a = p.parse_args()
subprocess.run(['python3', str(here / 'verify.py'), '--current'], check=True)
a.output.mkdir(parents=True, exist_ok=True)
owned = {'WeightedArrayDP', 'WeightedArrayDPTests'}
# Lean selects one root for a module namespace; populate its local dependency links.
manifest = json.loads((here / 'manifest.json').read_text())
for name in manifest['sources']:
 path = Path(name)
 if path.suffix != '.lean' or path.stem in owned:
  continue
 rel = path.relative_to('lean').with_suffix('.olean')
 for cache in [a.dependencies, a.cache / 'build/lib/lean']:
  source = cache / rel
  if source.exists():
   target = a.output.resolve() / rel
   target.parent.mkdir(parents=True, exist_ok=True)
   if not target.exists(): target.symlink_to(source.resolve())
   break
 else: raise SystemExit(f'Missing dependency {rel}')
env = dict(os.environ, LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='2')
env['LEAN_PATH'] = ':'.join([str(a.output.resolve()),str(a.dependencies.resolve()),str(a.cache/'build/lib/lean')]+[str(q/'.lake/build/lib/lean') for q in (a.cache/'packages').iterdir()])
for name in ['WeightedArrayDP', 'WeightedArrayDPTests']:
 rel=Path(f'ContextCalculus/OWL/Datatypes/{name}.lean')
 dest=a.output.resolve()/rel.with_suffix('.olean')
 assert not dest.is_symlink()
 dest.parent.mkdir(parents=True,exist_ok=True)
 with (a.output/f'{name}.log').open('w') as log:
  subprocess.run(['taskset','-c',str(a.cpu),'lean','+leanprover/lean4:v4.30.0-rc2','-j1','-s65536','-o',str(dest),'-c',str(a.output.resolve()/f'{name}.c'),str(rel)],cwd=root/'lean',env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
print('Proofs, runtime controls and generated C written to',a.output)
