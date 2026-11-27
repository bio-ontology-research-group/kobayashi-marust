from pathlib import Path
import os, subprocess, sys, resource
root = Path(__file__).resolve().parents[3]
base = Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache')
dest = Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-build/lib/lean')
env = os.environ.copy()
env.update(LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='2')
env['LEAN_PATH'] = ':'.join([str(dest), str(base / 'build/lib/lean')] +
    [str(p / '.lake/build/lib/lean') for p in (base / 'packages').iterdir()])
import json
manifest = json.loads((Path(__file__).resolve().parent / 'manifest.json').read_text())
subprocess.run([sys.executable, str(Path(__file__).resolve().parent / 'verify.py'), '--current'], check=True)
for name in [m.replace('.', '/') + '.lean' for m in manifest['modules']]:
    path = Path(name)
    output = dest / path.with_suffix('.olean')
    if output.is_symlink():
        raise SystemExit(f'Refusing to overwrite dependency link: {output}')
    output.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(['taskset', '-c', '3', 'lean',
        '+leanprover/lean4:v4.30.0-rc2', '-j1', '-s65536', '-M6144', '-o', str(output), str(path)],
        cwd=root / 'lean', env=env)
    if result.returncode:
        raise SystemExit(result.returncode)
