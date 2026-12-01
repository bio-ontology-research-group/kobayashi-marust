#!/usr/bin/env python3
"""incr_build.py ROOTMOD [CHANGED...] -- compile, with lean directly (no lake), every module
of ROOTMOD's import closure inside the worktree whose olean is missing, the CHANGED
modules, and every module that imports one of them, in dependency order.
Unchanged modules keep their oleans.  Needs lenv.sh's LEAN_PATH (run via incr_build.sh)."""
import os, re, subprocess, sys
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean')
W = os.path.normpath(W)
LEAN = os.environ['LEAN']
rx = re.compile(r'^\s*import\s+([\w.]+)', re.M)
def src(m):
    p = os.path.join(W, m.replace('.', '/') + '.lean')
    return p if os.path.exists(p) else None
imps = {}
stack = [sys.argv[1]]
while stack:
    m = stack.pop()
    if m in imps: continue
    s = src(m)
    if s is None: imps[m] = None; continue
    txt = open(s, encoding='utf-8').read()
    head = txt.split('\n/-!')[0] if txt.lstrip().startswith('import') else txt[:4000]
    imps[m] = [i for i in rx.findall(txt[:20000]) if src(i)]
    stack.extend(imps[m])
local = {m: v for m, v in imps.items() if v is not None}
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for i in local[m]: visit(i)
    order.append(m)
visit(sys.argv[1])
olean = lambda m: os.path.join(W, '.lake/build/lib/lean', m.replace('.', '/') + '.olean')
dirty = set(sys.argv[2:]) | {m for m in local if not os.path.exists(olean(m))}
todo = []
for m in order:
    if m in dirty or any(i in dirty for i in local[m]):
        dirty.add(m); todo.append(m)
print(f'{len(local)} modules in the closure, {len(todo)} to compile', flush=True)
for k, m in enumerate(todo):
    f = m.replace('.', '/')
    os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
    os.makedirs(os.path.join(W, '.lake/build/ir', os.path.dirname(f)), exist_ok=True)
    r = subprocess.run([LEAN, f + '.lean', '-R', '.', '-o', olean(m),
                        '-i', olean(m)[:-6] + '.ilean', '-c', os.path.join(W, '.lake/build/ir', f + '.c')],
                       cwd=W, capture_output=True, text=True)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if ': error' in l]
    print(f'[{k+1}/{len(todo)}] {m} exit={r.returncode} errors={len(errs)}', flush=True)
    for l in errs[:5]: print('   ', l, flush=True)
    if r.returncode != 0:
        sys.exit(1)
print('done', flush=True)
