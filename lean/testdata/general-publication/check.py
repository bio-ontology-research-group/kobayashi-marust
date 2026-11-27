#!/usr/bin/env python3
"""Exact whole-classification publication checks, with bounded native processes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

LEAN = Path(__file__).resolve().parents[2]
FORMAT = 'km-finite-cover-classification-v1'

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary', type=Path, default=LEAN / '.lake/build/bin/km-owl-general-publication')
    ap.add_argument('--workdir', type=Path, default=LEAN.parent / '.work/general-publication-tests')
    ap.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    a = ap.parse_args()
    binary = a.binary.resolve(strict=True)
    binary_hash = hashlib.sha256(binary.read_bytes()).hexdigest()
    work = a.workdir.resolve(); work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='2', LEAN_STACK_SIZE_KB='65536')
    tests = []
    def limit():
        resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
        os.sched_setaffinity(0, {a.cpu})
    def candidate(rows=(), consistent=True):
        return {'format': FORMAT, 'consistent': consistent,
                'rows': [{'iri': name, 'supers': supers} for name, supers in rows]}
    def run(name, body='', rows=(), consistent=True, code=0, wire=None, raw=None,
            missing_source=False, missing_candidate=False, usage=False):
        source = work / (name + '.ofn')
        cand = work / (name + '.json')
        if not missing_source:
            source.write_text('Prefix(:=<urn:ex:>)\nOntology(\n' + body + '\n)\n')
        if not missing_candidate:
            cand.write_text(raw if raw is not None else json.dumps(wire if wire is not None else candidate(rows, consistent)))
        cmd = [str(binary)] if usage else [str(binary), str(source), str(cand)]
        row = {'name':name, 'command':cmd, 'expected_exit':code}
        start = time.monotonic()
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, env=env, preexec_fn=limit, timeout=45)
            row.update(exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr)
            assert p.returncode == code, f'exit {p.returncode} != {code}: {p.stderr[:250]}'
            if code == 0:
                assert json.loads(p.stdout) == {'format':'owl-general-publication-v1','accepted':True}
            else:
                assert not p.stdout.strip(), f'refusal printed an acceptance: {p.stdout}'
            row['ok'] = True
        except (subprocess.TimeoutExpired, AssertionError, ValueError) as e:
            row.update(ok=False, error=str(e))
        row['seconds'] = round(time.monotonic()-start, 3)
        tests.append(row)
        (work / 'results.json').write_text(json.dumps({'binary':str(binary),'binary_sha256':binary_hash,'tests':tests}, indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ') + name, flush=True)

    A, B = 'urn:ex:A', 'urn:ex:B'
    run('empty')
    run('empty-wrong-consistency', consistent=False, code=1)
    run('declared-only', 'Declaration(Class(:A))', [(A,[])])
    run('missing-source-class', 'Declaration(Class(:A))', code=1)
    run('foreign-class', rows=[(A,[])], code=1)
    run('duplicate-class', 'Declaration(Class(:A))', [(A,[]),(A,[])], code=1)
    run('self-superclass', 'Declaration(Class(:A))', [(A,[A])], code=1)
    run('foreign-superclass', 'Declaration(Class(:A))', [(A,[B])], code=1)
    run('declared-unsat-forgery', 'Declaration(Class(:A))', [(A,None)], code=1)
    run('unsatisfiable-class', 'SubClassOf(:A owl:Nothing)', [(A,None)])
    run('unsatisfiable-as-sat-forgery', 'SubClassOf(:A owl:Nothing)', [(A,[])], code=1)
    run('inclusion', 'SubClassOf(:A :B)', [(A,[B]),(B,[])])
    run('omitted-inclusion', 'SubClassOf(:A :B)', [(A,[]),(B,[])], code=1)
    run('forged-reverse-inclusion', 'SubClassOf(:A :B)', [(A,[B]),(B,[A])], code=1)
    run('independent-classes', 'Declaration(Class(:A)) Declaration(Class(:B))', [(A,[]),(B,[])])
    run('forged-absent-pair', 'Declaration(Class(:A)) Declaration(Class(:B))', [(A,[B]),(B,[])], code=1)
    run('equivalent-classes', 'EquivalentClasses(:A :B)', [(A,[B]),(B,[A])])
    run('inconsistent-empty', 'SubClassOf(owl:Thing owl:Nothing)', consistent=False)
    run('inconsistent-named', 'SubClassOf(owl:Thing owl:Nothing) Declaration(Class(:A))', [(A,None)], consistent=False)
    run('inconsistent-missing-class', 'SubClassOf(owl:Thing owl:Nothing) Declaration(Class(:A))', consistent=False, code=1)
    run('inconsistent-wrong-bit', 'SubClassOf(owl:Thing owl:Nothing)', code=1)
    run('anonymous-assertion', 'ClassAssertion(:A _:x)', [(A,[])])
    run('named-anon-looking-assertion', 'ClassAssertion(:A <_:x>)', [(A,[])])
    run('builtin-declarations', 'Declaration(Class(owl:Thing)) Declaration(Class(owl:Nothing))')
    run('full-builtin-declarations', 'Declaration(Class(<http://www.w3.org/2002/07/owl#Thing>)) Declaration(Class(<http://www.w3.org/2002/07/owl#Nothing>))')
    run('ordinary-short-nothing', 'Declaration(Class(<owl:Nothing>))', [('owl:Nothing',[])])
    run('ordinary-short-nothing-asserted', 'ClassAssertion(<owl:Nothing> :a)', [('owl:Nothing',[])])
    run('ordinary-short-nothing-unsat-forgery', 'Declaration(Class(<owl:Nothing>))', [('owl:Nothing',None)], code=1)
    run('short-vs-full-name-forgery', 'Declaration(Class(<owl:Nothing>))', [('http://www.w3.org/2002/07/owl#Nothing',[])], code=1)
    run('builtin-inconsistency', 'ClassAssertion(owl:Nothing :a)', consistent=False)
    run('source-object-key', 'HasKey(:A (:r) ())', [(A,[])])
    run('source-data-key-decline', 'HasKey(:A () (:d))', [(A,[])], code=3)
    run('nonsimple-negative-self-decline', 'TransitiveObjectProperty(:r) IrreflexiveObjectProperty(:r)', code=3)
    run('malformed-source', 'not valid OFN', code=3)
    run('malformed-json', raw='{', code=3)
    run('wrong-wire-format', wire={'format':'other','consistent':True,'rows':[]}, code=3)
    run('wrong-boolean-type', wire={'format':FORMAT,'consistent':'true','rows':[]}, code=3)
    run('missing-row-array', wire={'format':FORMAT,'consistent':True}, code=3)
    run('missing-source', missing_source=True, code=2)
    run('missing-candidate', missing_candidate=True, code=2)
    run('usage', usage=True, code=2)
    passed = sum(row['ok'] for row in tests)
    print(f'{passed}/{len(tests)} passed; evidence {work / "results.json"}')
    return 0 if passed == len(tests) else 1

if __name__ == '__main__':
    raise SystemExit(main())
