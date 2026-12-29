#!/usr/bin/env python3
"""fuzz.py NEW N BASE WORK [OLD] : exports of random small ontologies, judged outside KM.

NEW, OLD: paths of km binaries (OLD optional, or "-"). N ontologies from gen.py (seeds BASE*1000000 + task*N + i, the
task number from SLURM_ARRAY_TASK_ID, else 0). Each is run as `km classify --lines --export-model` on the default route
and with KM_ROUTE=ht_bridge, and model_check.py (its own reader of the functional syntax, no code of KM) judges the
file. Prints a CASE line for every export of NEW that is not a checked model, a refusal or "inconsistent", for every
classification output that differs from OLD's or between the two routes, and SUM counters; sum.py adds up the
counters of several tasks. The inputs of CASE lines are kept in WORK/diff.  E1_TIMEOUT: seconds per run (40)."""
import sys, os, shutil, hashlib, collections, subprocess as sp, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen, model_check
NEW, n, base, WORK = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), os.path.abspath(sys.argv[4])
OLD = sys.argv[5] if len(sys.argv) > 5 else '-'; K = int(os.environ.get('SLURM_ARRAY_TASK_ID', '0')); tag = os.path.basename(WORK)
T = '%s/t%d' % (WORK, K); D = WORK + '/diff'
shutil.rmtree(T, ignore_errors=True); os.makedirs(T); os.makedirs(D, exist_ok=True); os.environ['TMPDIR'] = T
ce = {k: v for k, v in os.environ.items() if not k.startswith('KM_')}
ROUTES = {'d': {}, 'b': {'KM_ROUTE': 'ht_bridge'}}
BINS = {'new': NEW} if OLD == '-' else {'old': OLD, 'new': NEW}
TIMEOUT = int(os.environ.get('E1_TIMEOUT', '40'))

def run(exe, env, f, m):
    try:
        q = sp.run([exe, 'classify', '--lines', '--export-model', m, '--export-model-budget', '3', f],
                   stdout=sp.PIPE, stderr=sp.PIPE, env=dict(ce, KM_THREADS='1', **env), timeout=TIMEOUT)
        rc, out, err = q.returncode, q.stdout, q.stderr.decode(errors='replace')
    except sp.TimeoutExpired:
        return 'TIMEOUT', '', None, ''
    cls = hashlib.md5(out).hexdigest() if out else None
    if rc < 0 or rc >= 100 or 'panicked' in err:
        return 'CRASH', 'rc=%d %s' % (rc, err[-200:].replace('\n', ' ')), cls, err
    try: exp = open(m).read()
    except OSError: return 'NOFILE', 'rc=%d %s' % (rc, err[-200:].replace('\n', ' ')), cls, err
    v, d = model_check.verdict(open(f).read(), exp)
    if v == 'REFUSED' and rc == 0: v = 'DECLINED'   # no model, exit 0; REFUSED: no model, exit 1
    if v == 'MODEL' and '"route":"finite-search"' in exp.split('\n', 1)[0]: v = 'MODEL-SEARCHED'
    elif v == 'MODEL' and '"folded"' in exp.split('\n', 1)[0]: v = 'MODEL-FOLDED'
    if v in ('MODEL', 'MODEL-SEARCHED', 'MODEL-FOLDED') and rc != 0: v = 'MODEL-RC%d' % rc
    return v, d, cls, err

def case(i):
    seed = base * 1000000 + K * n + i; mode = gen.MODES[seed % len(gen.MODES)]
    f = '%s/%s_%d.ofn' % (T, mode, seed); open(f, 'w').write(gen.gen(seed, mode)); o = {}
    for b, exe in BINS.items():
        for r, env in ROUTES.items():
            o[b + r] = run(exe, env, f, '%s.%s%s.jsonl' % (f, b, r))
    return seed, mode, f, o

def why(d):
    for k in ('blocked element', 'data values', 'unsupported construct', 'no finite model', 'cannot be identified', 'parser drops', 'rules',
              'internal', 'beyond the search bounds', 'declines', 'did not record', 'dropped', 'outside'):
        if k in d: return k
    return d[:60]

N = collections.Counter(); OKV = ('MODEL', 'MODEL-SEARCHED', 'MODEL-FOLDED', 'REFUSED', 'DECLINED', 'INCONSISTENT')
with cf.ThreadPoolExecutor(int(os.environ.get('SLURM_CPUS_PER_TASK', '2'))) as pool:
    for seed, mode, f, o in pool.map(case, range(n)):
        N['cases'] += 1; keep = False
        for k, (v, d, cls, err) in o.items():
            N['%s %s' % (k, v)] += 1; N['%s %s mode=%s' % (k, v, mode)] += 1
            if v in ('REFUSED', 'DECLINED'): N['%s %s because %s' % (k, v, why(d))] += 1
            if k.startswith('new') and v not in OKV:
                print('CASE', seed, mode, k, v, d[:400]); keep = True
        for r in ROUTES:
            if 'old' + r in o:
                a, b = o['old' + r], o['new' + r]
                N['%s: old %s -> new %s' % (r, a[0], b[0])] += 1
                if a[0] != b[0] and a[0] not in ('UNVERIFIED', 'WRONG', 'CRASH', 'TIMEOUT'):
                    print('NOTE', seed, mode, r, a[0], '->', b[0], '|', a[1][:150], '|', b[1][:150]); keep = True
                if a[2] and b[2] and a[2] != b[2]:
                    N['classification differs ' + r] += 1; print('CASE', seed, mode, r, 'CLASSIFICATION-DIFFERS', a[0], b[0]); keep = True
                if a[2] and not b[2]: N['classification lost ' + r] += 1; print('CASE', seed, mode, r, 'CLASSIFICATION-LOST', b[0], b[1][:200]); keep = True
                if b[2] and not a[2]: N['classification gained ' + r] += 1
        if o['newd'][2] and o['newb'][2] and o['newd'][2] != o['newb'][2]:
            N['classification differs between routes'] += 1; print('CASE', seed, mode, 'ROUTES-DIFFER'); keep = True
        if keep: shutil.copy(f, D)
        if keep or os.environ.get('E1_KEEP'):
            for g in os.listdir(T):
                if g.startswith(os.path.basename(f) + '.'): shutil.copy(os.path.join(T, g), D)
        for g in os.listdir(T):
            if g.startswith(os.path.basename(f)): os.remove(os.path.join(T, g))
        sys.stdout.flush()
for k in sorted(N): print('SUM', tag, K, k, '=', N[k])
print('TASK-DONE')
