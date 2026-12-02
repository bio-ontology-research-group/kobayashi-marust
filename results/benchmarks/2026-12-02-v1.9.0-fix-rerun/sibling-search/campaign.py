#!/usr/bin/env python3
"""campaign.py GEN SEED COUNT OUTROOT KM JAVA CP: one array task of the differential campaign.

1. gens.py writes COUNT cases of generator GEN to OUTROOT/GEN/SEED/.
2. Each case runs km (release flags, KM_THREADS=1, timeout 60 per run):
     auto    `classify --lines --realize --values --different`
     bridge  KM_ROUTE=ht_bridge `classify --lines`
     cb      KM_ROUTE=production_all `classify --lines`
     el      KM_ROUTE=elc `classify --lines` (only answers when the input is EL)
   Outputs CASE.<route> hold the sorted rows, or `RC n` for a decline, error or timeout (124).
3. hermit/HCheck writes CASE.ofn.hermit: every row from an isEntailed test, DIFFERENT from the
   inconsistency of O + SameIndividual(a b), 60 s per case (TIMEOUT / ERROR lines otherwise).
4. Writes OUTROOT/GEN/SEED/summary.tsv: one line per case and route with the verdict
   (same / DIFF / route-rc / hermit-timeout / hermit-error) and the differing rows.
Rows compared: CONSISTENT, UNSAT, SUB, TYPE, SAME, VALUE, DIFFERENT for auto; CONSISTENT, UNSAT, SUB
for the classification routes. An inconsistent ontology compares the CONSISTENT row only."""
import os, subprocess, sys, glob

gen, seed, count, root, km, java, cp = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6], sys.argv[7]
HERE = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(root, gen, seed)
os.makedirs(out, exist_ok=True)
SUMMARY_ONLY = os.environ.get('CAMPAIGN_SUMMARY_ONLY') == '1'
if not SUMMARY_ONLY:
    subprocess.run([sys.executable, os.path.join(HERE, 'gens.py'), gen, seed, count, out], check=True)
FLAGS = dict(KM_HT_DDB='1', KM_HT_NATIVE_FULL='1', KM_CACHE_CONFORMANCE='1',
             KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE='1', KM_FAST_IRI_GRAMMAR='1', KM_THREADS='1')
# 1.9.0 sibling search: release defaults only (CAMPAIGN_PLAIN=1).
if os.environ.get('CAMPAIGN_PLAIN') == '1':
    FLAGS = dict(KM_THREADS='1')
ROUTES = {'auto': ({}, ['--lines', '--realize', '--values', '--different']),
          'bridge': ({'KM_ROUTE': 'ht_bridge'}, ['--lines']),
          'cb': ({'KM_ROUTE': 'production_all'}, ['--lines']),
          'el': ({'KM_ROUTE': 'elc'}, ['--lines'])}
# CAMPAIGN_ROUTES=forced: classification (`--lines`) on every route of the nominal CB guard.
if os.environ.get('CAMPAIGN_ROUTES') == 'forced':
    ROUTES = {'auto': ({}, ['--lines'])}
    for r in ['ht_bridge', 'certified_nominals', 'nominals', 'certified_card_nominals', 'cb_plain1',
              'production_all', 'lean', 'default']:
        ROUTES[r] = ({'KM_ROUTE': r}, ['--lines'])
AUTO_KINDS = ('CONSISTENT', 'UNSAT\t', 'SUB\t', 'TYPE\t', 'SAME\t', 'VALUE\t', 'DIFFERENT\t')
CLS_KINDS = ('CONSISTENT', 'UNSAT\t', 'SUB\t')
tmpdir = os.path.join(out, 'tmp')
os.makedirs(tmpdir, exist_ok=True)


def run(f, extra, args):
    e = {k: v for k, v in os.environ.items() if not k.startswith('KM_')}
    e.update(FLAGS); e.update(extra); e['TMPDIR'] = tmpdir
    try:
        p = subprocess.run(['timeout', '60', km, 'classify'] + args + [f], env=e, capture_output=True,
                           text=True, timeout=75)
    except subprocess.TimeoutExpired:
        return 'RC 124\n'
    if p.returncode != 0:
        return f'RC {p.returncode}\n'
    return '\n'.join(sorted(l for l in p.stdout.splitlines() if not l.startswith('DROPPED 0'))) + '\n'


cases = sorted(glob.glob(os.path.join(out, '*.ofn')))
for f in ([] if SUMMARY_ONLY else cases):
    base = f[:-4]
    for name, (extra, args) in ROUTES.items():
        if not os.path.exists(f'{base}.{name}'):
            open(f'{base}.{name}', 'w').write(run(f, extra, args))
todo = [] if SUMMARY_ONLY else [f for f in cases if not os.path.exists(f + '.hermit')]
for i in range(0, len(todo), 20):
    chunk = todo[i:i + 20]
    try:
        subprocess.run(['timeout', str(75 * len(chunk)), java, '-Xmx3g', '-cp', cp + ':' + os.path.join(HERE, 'hermit'),
                        'HCheck'] + chunk, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except Exception:
        pass
for f in todo:
    if not os.path.exists(f + '.hermit'):
        open(f + '.hermit', 'w').write('TIMEOUT batch\n')


def rows(path, kinds):
    s = {l for l in open(path).read().split('\n') if l}
    if any(l.startswith('RC') for l in s):
        return None, next(iter(s))
    s = {l for l in s if l.startswith(kinds)}
    if 'CONSISTENT 0' in s:
        return {'CONSISTENT 0'}, None
    # An unsatisfiable class is a subclass of every class; km's plain --lines output lists those
    # SUB rows, HermiT's rows (and km's --realize output) do not.
    unsat = {l.split('\t')[1] for l in s if l.startswith('UNSAT\t')}
    return {l for l in s if not (l.startswith('SUB\t') and l.split('\t')[1] in unsat)}, None


with open(os.path.join(out, 'summary.tsv'), 'w') as w:
    for f in cases:
        base = f[:-4]
        h_raw = open(f + '.hermit').read()
        if h_raw.startswith(('TIMEOUT', 'ERROR')):
            w.write(f'{os.path.basename(f)}\tall\thermit-{h_raw.split()[0].lower()}\t{h_raw.strip()[:200]}\n')
            continue
        for name in ROUTES:
            kinds = AUTO_KINDS if name == 'auto' and os.environ.get('CAMPAIGN_ROUTES') != 'forced' else CLS_KINDS
            k, rc = rows(f'{base}.{name}', kinds)
            h, _ = rows(f + '.hermit', kinds)
            if k is None:
                w.write(f'{os.path.basename(f)}\t{name}\troute-rc\t{rc}\n')
            elif k == h:
                w.write(f'{os.path.basename(f)}\t{name}\tsame\t\n')
            else:
                w.write(f'{os.path.basename(f)}\t{name}\tDIFF\tonly-km={sorted(k - h)[:6]} only-hermit={sorted(h - k)[:6]}\n')
subprocess.run(['rm', '-rf', tmpdir])
