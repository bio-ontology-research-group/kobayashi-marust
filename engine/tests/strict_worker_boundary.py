#!/usr/bin/env python3
"""Check raw worker refusal and original-source supervised worker publication."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--km', type=Path, required=True)
    ap.add_argument('--checker', type=Path, required=True)
    ap.add_argument('--workdir', type=Path, required=True)
    ap.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    a = ap.parse_args()
    km, checker, work = a.km.resolve(strict=True), a.checker.resolve(strict=True), a.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work/'tmp').mkdir(exist_ok=True)
    env = {k:v for k,v in os.environ.items() if not k.startswith('KM_')}
    env.update(KM_CLASSIFICATION_CHECK='1', KM_CLASSIFICATION_CHECKER=str(checker),
               KM_CLASSIFICATION_CHECK_BUDGET_S='30', TMPDIR=str(work/'tmp'),
               KM_THREADS='1', LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    tests = []
    hashes = {str(p):hashlib.sha256(p.read_bytes()).hexdigest()
              for p in [km, checker, *(km.parent/n for n in ['elc','kobayashi-marust','tableau_cli'])]}

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (6*1024**3, 6*1024**3))
        os.sched_setaffinity(0, {a.cpu})

    def run(name, cmd, stdin='', overrides=None, expected_code=0, verify=None):
        row = dict(name=name, command=[str(x) for x in cmd], expected_exit=expected_code)
        started = time.monotonic()
        try:
            p = subprocess.run(cmd, input=stdin, text=True, capture_output=True,
                               env={**env, **(overrides or {})}, preexec_fn=limits, timeout=45)
            row.update(exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr)
            assert p.returncode == expected_code, p.stderr[-1000:]
            if expected_code:
                assert not p.stdout.strip(), 'failure published output'
            elif verify:
                verify(p)
            else:
                got = json.loads(p.stdout)
                assert got.get('inconsistent') is False or got.get('consistent') is True
            row['ok'] = True
        except (subprocess.TimeoutExpired, AssertionError, ValueError, KeyError) as error:
            row.update(ok=False, error=str(error))
        row['seconds'] = round(time.monotonic()-started, 3)
        tests.append(row)
        (work/'results.json').write_text(json.dumps(dict(binary_sha256=hashes, tests=tests), indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name, flush=True)

    for sub, standalone in [('engine','kobayashi-marust'), ('elc','elc'), ('tableau','tableau_cli')]:
        payload = json.dumps(dict(clauses=[], concepts=[], roles=[]))
        for form, cmd in [('multicall',[str(km),sub]), ('standalone',[str(km.parent/standalone)])]:
            for flag in ['KM_CLASSIFICATION_CHECK', 'KM_FINITE_COVER_CHECK']:
                strict = {'KM_CLASSIFICATION_CHECK':'0', 'KM_FINITE_COVER_CHECK':'0', flag:'1',
                          'KM_CLASSIFICATION_CHECKER':str(work/'missing')}
                run(f'{sub}-{form}-{flag}-strict-refusal', cmd, payload, strict, expected_code=3)
                run(f'{sub}-{form}-{flag}-refusal-before-parse', cmd, 'not-json', strict, expected_code=3)
            # A raw tableau worker answers through the Konclude port
            # (KM_HT_BRIDGE); KM's own hypertableau declines (docs/OWN-HT-OFF.md).
            bridge = {'KM_HT_BRIDGE':'1'} if sub == 'tableau' else {}
            run(f'{sub}-{form}-mode-off', cmd, payload, {'KM_CLASSIFICATION_CHECK':'0','KM_TAB_STACK_MB':'32', **bridge})

    for flag in ['KM_CLASSIFICATION_CHECK', 'KM_FINITE_COVER_CHECK']:
        strict = {'KM_CLASSIFICATION_CHECK':'0', 'KM_FINITE_COVER_CHECK':'0', flag:'1'}
        run('normalized-session-'+flag, [str(km),'incremental'], 'not-json', strict, expected_code=3)
        run('legacy-session-'+flag, [str(km),'incremental-source'], 'not-json',
            {**strict,'KM_SOURCE_SESSION':'legacy'}, expected_code=3)
    run('current-source-session-finite-cover', [str(km),'incremental-source'], 'not-json',
        {'KM_CLASSIFICATION_CHECK':'0','KM_FINITE_COVER_CHECK':'1'}, expected_code=3)
    def session_result(p):
        rows = [json.loads(line) for line in p.stdout.splitlines()]
        assert len(rows) == 2 and all(row['status'] == 'ok' for row in rows), rows
    for command, payload, overrides in [
        ('incremental', {'op':'init','clauses':[]}, {}),
        ('incremental-source', {'op':'init','functional_syntax':'Ontology()'}, {'KM_SOURCE_SESSION':'legacy'}),
        ('incremental-source', {'op':'init','functional_syntax':'Ontology()'}, {'KM_SOURCE_SESSION':'current'}),
    ]:
        run('session-mode-off-'+command+'-'+overrides.get('KM_SOURCE_SESSION','normalized'),
            [str(km),command], json.dumps(payload)+'\n'+json.dumps({'op':'classify'})+'\n',
            {'KM_CLASSIFICATION_CHECK':'0','KM_FINITE_COVER_CHECK':'0',**overrides}, verify=session_result)

    source = work/'source.ofn'
    source.write_text('Prefix(:=<urn:strict-worker:>)\nOntology(Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B))\n')
    expected = dict(consistent=True, subsumptions=[['urn:strict-worker:A','urn:strict-worker:B']],
                    unsatisfiable=[], dropped=0)
    def classified(p):
        assert json.loads(p.stdout) == expected, p.stdout
        assert 'KM_CLASSIFICATION_CHECK accepted original-source classification' in p.stderr

    def wrapper(sub, name, body=None):
        path, log = work/(name+'.py'), work/(name+'.jsonl')
        log.unlink(missing_ok=True)
        path.write_text(f'#!{sys.executable}\nimport json,os\n'
                       f'with open({str(log)!r},"a") as out: out.write(json.dumps(dict(strict=os.environ.get("KM_CLASSIFICATION_CHECK")))+"\\n")\n'
                       + (body or f'os.execv({str(km)!r}, [{str(km)!r}, {sub!r}])\n'))
        path.chmod(0o755)
        return path, log

    for sub, route, variable in [('engine','cb_plain1','KM_ENGINE'), ('elc','elc','KM_ELC_BIN'),
                                 # ht_general is switched off (docs/OWN-HT-OFF.md);
                                 # ht_bridge runs the Konclude port in the same km tableau worker.
                                 ('tableau','ht_bridge','KM_TAB_BIN')]:
        path, log = wrapper(sub, 'supervised-'+sub)
        overrides = {variable:str(path), 'KM_NO_INPROC_ELC':'1', 'KM_NO_INPROC_HT':'1', 'KM_TAB_STACK_MB':'32'}
        def checked_worker(p):
            classified(p)
            rows = [json.loads(line) for line in log.read_text().splitlines()]
            assert rows and all(row['strict'] is None for row in rows), rows
        cmd = [str(km),'classify','--route',route,str(source)]
        run('supervised-'+sub, cmd, overrides=overrides, verify=checked_worker)
        run('supervised-'+sub+'-missing-checker', cmd,
            overrides={**overrides,'KM_CLASSIFICATION_CHECKER':str(work/'missing')}, expected_code=3)

    bad, _ = wrapper('engine','false-candidate',
        'print(json.dumps(dict(subsumptions={},derived_clauses=[],inconsistent=True,dropped=0)))\n')
    run('supervised-wrong-answer-rejected', [str(km),'classify','--route','cb_plain1',str(source)],
        overrides={'KM_ENGINE':str(bad)}, expected_code=3)
    for name, body, budget, code in [('malformed','print("not-json")','30',3),
        ('timeout','import time; time.sleep(10)','0.02',124)]:
        stub = work/('checker-'+name+'.py')
        stub.write_text(f'#!{sys.executable}\n'+body+'\n'); stub.chmod(0o755)
        run('supervised-checker-'+name,[str(km),'classify','--route','cb_plain1',str(source)],
            overrides={'KM_CLASSIFICATION_CHECKER':str(stub),'KM_CLASSIFICATION_CHECK_BUDGET_S':budget},expected_code=code)
    return 0 if all(row['ok'] for row in tests) else 1

if __name__ == '__main__':
    raise SystemExit(main())
