#!/usr/bin/env python3
"""Untimed preparation, one slice per Slurm array task (before any measured run).

  prep.py random R TASK NTASKS   signature.tsv, input.owlxml (Konclude) and OWL 2 profile of every
                                 random input; writes R/random/prep/<ontology>/...
  prep.py queries R TASK NTASKS  explanation queries (PickQueries with HermiT, K=3, modules of 2..256
                                 logical axioms) for the real ORE sources of the v1.4.5 update/justification
                                 panel and for the smaller random inputs; writes R/justifications/queries/<source>/
  prep.py updates R TASK NTASKS  signatures and OWL/XML (Konclude) of the distinct revisions 000, 001, 003 of the
                                 v1.4.5 prepared update sources (prepared-updates-53201177); writes R/updates/prep/<source>/
  prep.py manifest R             R/random/manifest.tsv in the competitor run_bench.py format
                                 (ontology, path, sha256, owlxml, signature) after the random slices finish

Each Java step runs with one core, -Xmx16g and a 900 s wall limit (tree watchdog of the release protocol).
"""
import csv
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

mode, R = sys.argv[1], Path(sys.argv[2])
C = Path('/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201')
HERMIT = C / 'harness/java/hermit/target/runner-hermit.jar'
TOOLS = R / 'java/tools5'
CP = f'{TOOLS}:{HERMIT}'
JAVA = ['/usr/bin/java', '-Xms256m', '-Xmx16g', '-XX:ActiveProcessorCount=1', '-cp', CP]
# ConvertSyntax refuses to run without the SHA-256 of its own class (artifact binding of the v1.4.5 harness)
CONVERT = JAVA[:-2] + ['-Dkm.converter.sha256=' + hashlib.sha256((TOOLS / 'org/kmbenchmark/ConvertSyntax.class').read_bytes()).hexdigest(),
                       '-cp', CP, 'org.kmbenchmark.ConvertSyntax']
UPDATES = Path('/ibex/scratch/projects/c2014/hohndor/km/v145-comparative-20261004/prepared-updates-53201177')
sys.path.insert(0, str(C / 'harness/protocol'))
import tree_watchdog as watchdog  # noqa: E402


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def run(cmd, log, timeout=900):
    with open(str(log) + '.stdout', 'wb') as so, open(str(log) + '.stderr', 'wb') as se:
        p = subprocess.Popen(cmd, stdout=so, stderr=se, stdin=subprocess.DEVNULL, preexec_fn=watchdog.child_preexec)
        res = watchdog.monitor(p, timeout=timeout, memcap_bytes=20 * 1024**3)
    return res.status if res.status != 'ok' else ('ok' if p.returncode == 0 else f'exit{p.returncode}')


def random_inputs():
    with (R / 'random/inputs.tsv').open() as f:
        return list(csv.DictReader(f, delimiter='\t'))


def real_sources():
    sel = json.loads((R / 'src/workload-selection.json').read_text())['selected']
    out = []
    for s in sel:
        p = Path('/ibex/project/c2014/hohndor/km/corpus/pool_sample/files') / (s['ontology'] + '.owl')
        out.append({'ontology': s['ontology'], 'path': str(p), 'sha256': s['sha256']})
    return out


# explanation queries also for the first 50 standard and 50 blocking fuzz cases (hash order)
FUZZ_Q = set()
if mode == 'queries':
    for fam in ('fuzz-standard', 'fuzz-blocking'):
        FUZZ_Q |= set([r['ontology'] for r in random_inputs() if r['suite'] == fam][:50])

if mode == 'random':
    task, n = int(sys.argv[3]), int(sys.argv[4])
    rows = random_inputs()[task::n]
    for row in rows:
        src = R / 'random/files' / (row['ontology'] + '.ofn')
        d = R / 'random/prep' / row['ontology']
        if (d / 'done.json').exists() and 'exit' not in (d / 'done.json').read_text():
            continue
        d.mkdir(parents=True, exist_ok=True)
        assert sha(src) == row['sha256'], row['ontology']
        st = {'signature': run(JAVA + ['org.kmbenchmark.SourceSignature', str(src), str(d / 'signature.tsv')], d / 'signature'),
              'owlxml': run(CONVERT + [str(src), str(d / 'input.owlxml'), str(d / 'roundtrip.tsv'), 'owlxml'], d / 'owlxml'),
              'profile': run(JAVA + ['org.kmbenchmark.ProfileCheck', row['ontology'], str(src)], d / 'profile')}
        (d / 'done.json').write_text(json.dumps(st) + '\n')
        print(row['ontology'], st, flush=True)
elif mode == 'queries':
    task, n = int(sys.argv[3]), int(sys.argv[4])
    srcs = [dict(s, kind='real') for s in real_sources()]
    for row in random_inputs():
        if (row['suite'] == 'scaled' and int(row['classes']) <= 2500) or \
           (row['suite'].startswith('fuzz') and row['ontology'] in FUZZ_Q):
            srcs.append({'ontology': row['ontology'], 'path': str(R / 'random/files' / (row['ontology'] + '.ofn')),
                         'sha256': row['sha256'], 'kind': row['suite']})
    for s in srcs[task::n]:
        d = R / 'justifications/queries' / s['ontology']
        if (d / 'done.json').exists():
            continue
        d.mkdir(parents=True, exist_ok=True)
        ok = sha(s['path']) == s['sha256']
        st = run(JAVA + ['org.kmbenchmark.PickQueries', 'org.semanticweb.HermiT.ReasonerFactory', s['path'], '3', '256', str(d)], d / 'pick') \
            if ok else 'source_hash_mismatch'
        (d / 'done.json').write_text(json.dumps(dict(s, status=st)) + '\n')
        print(s['ontology'], st, flush=True)
elif mode == 'updates':
    task, n = int(sys.argv[3]), int(sys.argv[4])
    for s in real_sources()[task::n]:
        prepared = UPDATES / s['ontology']
        d = R / 'updates/prep' / s['ontology']
        if (d / 'done.json').exists() and 'exit' not in (d / 'done.json').read_text():
            continue
        d.mkdir(parents=True, exist_ok=True)
        receipt = json.loads((prepared / 'receipt.json').read_text())
        st = {'ontology': s['ontology'], 'preparation': receipt['status']}
        if receipt['status'] == 'prepared':
            for i in (0, 1, 3):
                f = prepared / 'revisions' / f'{i:03}.ofn'
                assert sha(f) == receipt['files'][f.name], f
                st[f'{i:03}'] = {'path': str(f), 'sha256': receipt['files'][f.name],
                                 'signature': run(JAVA + ['org.kmbenchmark.SourceSignature', str(f), str(d / f'{i:03}.signature.tsv')], d / f'{i:03}.signature'),
                                 'owlxml': run(CONVERT + [str(f), str(d / f'{i:03}.owlxml'), str(d / f'{i:03}.roundtrip.tsv'), 'owlxml'], d / f'{i:03}.owlxml')}
            # revisions 2 and 4 restore the original: byte-identical to revision 0
            for i in (2, 4):
                assert receipt['files'][f'{i:03}.ofn'] == receipt['files']['000.ofn']
        (d / 'done.json').write_text(json.dumps(st) + '\n')
        print(s['ontology'], st, flush=True)
elif mode == 'manifest':
    with (R / 'random/manifest.tsv').open('w') as w:
        w.write('ontology\tpath\tsha256\towlxml\tsignature\n')
        for row in random_inputs():
            d = R / 'random/prep' / row['ontology']
            st = json.loads((d / 'done.json').read_text())
            xml = str(d / 'input.owlxml') if st['owlxml'] == 'ok' else 'NONE'
            assert st['signature'] == 'ok', row['ontology']
            w.write('\t'.join([row['ontology'], str(R / 'random/files' / (row['ontology'] + '.ofn')), row['sha256'], xml,
                               str(d / 'signature.tsv')]) + '\n')
    print('manifest written')
