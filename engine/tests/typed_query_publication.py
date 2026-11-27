#!/usr/bin/env python3
"""Native Rust final-query boundary: six families, exact bindings and failures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def document(body):
    return 'Prefix(:=<urn:query-check:>)\nOntology(\n'+body+'\n)\n'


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
    env.update(KM_QUERY_CHECKER=str(checker), KM_QUERY_CHECK_BUDGET_S='30',
               TMPDIR=str(work/'tmp'), LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    hashes = {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [km,checker]}
    tests = []

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (3*1024**3, 3*1024**3))
        os.sched_setaffinity(0, {a.cpu})

    def run(name, body='', query='ClassAssertion(owl:Thing :a)', answer=True,
            code=0, overrides=None, raw_source=None, raw_query=None, cli=None, invalid=None):
        source, query = raw_source if raw_source is not None else document(body), raw_query if raw_query is not None else document(query)
        source_path, query_path = work/(name+'.source.ofn'), work/(name+'.query.ofn')
        source_path.write_bytes(b'\xff' if invalid=='source' else source.encode())
        query_path.write_bytes(b'\xff' if invalid=='query' else query.encode())
        cmd = [str(km),'check-query',str(source_path),str(query_path),'--answer',str(answer).lower()]
        if cli is not None: cmd = [str(km),'check-query',*cli]
        row = dict(name=name, command=cmd, expected_exit=code)
        start = time.monotonic()
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, env={**env, **(overrides or {})},
                               preexec_fn=limits, timeout=45)
            row.update(exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr)
            assert p.returncode == code, p.stderr[-500:]
            if code:
                assert not p.stdout.strip(), 'failed check published an answer'
            else:
                assert json.loads(p.stdout) == dict(format='owl-typed-query-publication-v1',
                    accepted=True, source=source, query=query, answer=answer)
            row['ok'] = True
        except (AssertionError, ValueError, subprocess.TimeoutExpired) as error:
            row.update(ok=False, error=str(error))
        row['seconds'] = round(time.monotonic()-start, 3); tests.append(row)
        (work/'results.json').write_text(json.dumps(dict(binary_sha256=hashes, tests=tests), indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name, flush=True)

    families = [('sub','SubClassOf(:A :B)'), ('type','ClassAssertion(:A :a)'),
        ('same','SameIndividual(:a :b)'), ('different','DifferentIndividuals(:a :b)'),
        ('role','ObjectPropertyAssertion(:r :a :b)'), ('negative-role','NegativeObjectPropertyAssertion(:r :a :b)')]
    for name, query in families:
        run(name+'-true', query, query)
        run(name+'-false', '', query, False)
        run(name+'-forged-true', '', query, True, 3)
        run(name+'-forged-false', query, query, False, 3)
    run('compound-class','ClassAssertion(:A :a) ClassAssertion(:B :a)',
        'ClassAssertion(ObjectIntersectionOf(:A :B) :a)')
    run('inverse-role','ObjectPropertyAssertion(:r :a :b)', 'ObjectPropertyAssertion(ObjectInverseOf(:r) :b :a)')
    run('builtin-top'); run('builtin-bottom',query='ClassAssertion(owl:Nothing :a)',answer=False)
    run('literal-builtin-looking','ClassAssertion(<owl:Nothing> :a)', 'ClassAssertion(<owl:Nothing> :a)')
    run('literal-not-builtin','ClassAssertion(<owl:Nothing> :a)', 'ClassAssertion(owl:Nothing :a)',False)
    run('anonymous','ClassAssertion(:A _:x)','ClassAssertion(:A _:x)')
    run('named-versus-anonymous','ClassAssertion(:A _:x)','ClassAssertion(:A <_:x>)',False)
    rule = 'DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))'
    run('empty-rule-domain',rule,'ClassAssertion(:B :fresh)',False)
    run('fresh-outside-rule-domain','Declaration(NamedIndividual(:a)) '+rule,'ClassAssertion(:B :fresh)',False)
    run('rule-domain','Declaration(NamedIndividual(:a)) '+rule,'ClassAssertion(:B :a)')
    key = 'HasKey(owl:Thing () ()) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))'
    run('key-equality',key,'SameIndividual(:a :b)')
    run('fresh-key-name',key,'SameIndividual(:a :fresh)',False)
    run('self-loop','ObjectPropertyAssertion(:r :a :a)','ClassAssertion(ObjectHasSelf(:r) :a)')
    run('always-check-with-mode-off',query='ClassAssertion(:A :a)',answer=False,overrides={'KM_CLASSIFICATION_CHECK':'0'})
    run('two-query-axioms',query='ClassAssertion(owl:Thing :a) ClassAssertion(owl:Thing :b)',code=3)
    run('unsupported-query',query='SubObjectPropertyOf(:r :s)',code=3)
    run('unsupported-builtin-subclass',query='SubClassOf(owl:Thing :A)',code=3)
    run('data-key',body='HasKey(owl:Thing () (:d))',code=3)
    run('source-import',body='Import(<urn:missing>)',code=3)
    run('query-import',query='Import(<urn:missing>) ClassAssertion(owl:Thing :a)',code=3)
    run('malformed-source',raw_source='Ontology(',code=3)
    run('malformed-query',raw_query='not a query',code=3)
    run('xml-source',raw_source='<Ontology/>',code=3)
    run('invalid-source-utf8',invalid='source',code=2)
    run('invalid-query-utf8',invalid='query',code=2)
    run('usage',cli=[],code=2)
    run('missing-file',cli=[str(work/'missing'),str(work/'missing'),'--answer','false'],code=2)
    run('invalid-boolean',cli=[str(work/'missing'),str(work/'missing'),'--answer','0'],code=2)
    run('missing-checker',overrides={'KM_QUERY_CHECKER':str(work/'missing')},code=3)
    run('invalid-budget',overrides={'KM_QUERY_CHECK_BUDGET_S':'bad'},code=3)

    def stub(name, body):
        path = work/(name+'.py')
        path.write_text(f'#!{sys.executable}\n'+body+'\n'); path.chmod(0o755)
        return str(path)
    base = '''import json,sys
with open(sys.argv[1]) as f: source=f.read()
with open(sys.argv[2]) as f: query=f.read()
with open(sys.argv[3]) as f: candidate=json.load(f)
assert candidate == dict(format='km-typed-query-answer-v1',source=source,query=query,answer=True)
a=dict(format='owl-typed-query-publication-v1',accepted=True,source=source,query=query,answer=True)
'''
    mutations = {'wrong-source':"a['source']+=' '", 'wrong-query':"a['query']+=' '",
        'wrong-answer':"a['answer']=False", 'wrong-format':"a['format']='other'",
        'not-accepted':"a['accepted']=False", 'extra-field':"a['extra']=True",
        'missing-field':"del a['query']"}
    for name, mutation in mutations.items():
        run('checker-'+name,overrides={'KM_QUERY_CHECKER':stub(name,base+mutation+'\nprint(json.dumps(a))')},code=3)
    run('checker-duplicate-field',overrides={'KM_QUERY_CHECKER':stub('duplicate',base+
        "print('{\\\"answer\\\":false,'+json.dumps(a)[1:])")},code=3)
    run('checker-malformed',overrides={'KM_QUERY_CHECKER':stub('malformed','print("not-json")')},code=3)
    run('checker-declined',overrides={'KM_QUERY_CHECKER':stub('declined','raise SystemExit(3)')},code=3)
    run('checker-nonzero-accepted-response',overrides={'KM_QUERY_CHECKER':stub('nonzero',base+'print(json.dumps(a))\nraise SystemExit(1)')},code=3)
    run('checker-timeout',overrides={'KM_QUERY_CHECKER':stub('timeout','import time; time.sleep(10)'),
        'KM_QUERY_CHECK_BUDGET_S':'0.02'},code=124)
    return 0 if all(row['ok'] for row in tests) else 1

if __name__ == '__main__':
    raise SystemExit(main())
