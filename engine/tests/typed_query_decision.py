#!/usr/bin/env python3
"""Original-source decision boundary: actual Booleans, exact binding, fail closed."""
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
    return 'Prefix(:=<urn:query-decision:>)\nOntology(\n' + body + '\n)\n'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--km', type=Path, required=True)
    ap.add_argument('--checker', type=Path, required=True)
    ap.add_argument('--workdir', type=Path, required=True)
    ap.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    a = ap.parse_args()
    km, checker, work = a.km.resolve(strict=True), a.checker.resolve(strict=True), a.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / 'tmp').mkdir(exist_ok=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith('KM_')}
    env.update(KM_QUERY_CHECKER=str(checker), KM_QUERY_CHECK_BUDGET_S='30',
               TMPDIR=str(work / 'tmp'), LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    def hashes():
        return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in (km, checker)}
    initial = hashes()
    tests = []
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
        os.sched_setaffinity(0, {a.cpu})
    def run(name, body='', query='ClassAssertion(owl:Thing :a)', answer=True,
            code=0, overrides=None, raw_source=None, raw_query=None, args=None, invalid=None):
        source = document(body) if raw_source is None else raw_source
        query = document(query) if raw_query is None else raw_query
        sp, qp = work / (name + '.source.ofn'), work / (name + '.query.ofn')
        sp.write_bytes(b'\xff' if invalid == 'source' else source.encode())
        qp.write_bytes(b'\xff' if invalid == 'query' else query.encode())
        cmd = [str(km), 'decide-query', *(args if args is not None else [str(sp), str(qp)])]
        row = dict(name=name, command=cmd, expected_exit=code)
        start = time.monotonic()
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, env={**env, **(overrides or {})},
                               preexec_fn=limits, timeout=45)
            row.update(exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr)
            assert p.returncode == code, p.stderr[-500:]
            if code:
                assert not p.stdout.strip(), 'failure published an answer'
            else:
                assert json.loads(p.stdout) == dict(format='owl-typed-query-publication-v1',
                    accepted=True, source=source, query=query, answer=answer)
            row['ok'] = True
        except (AssertionError, ValueError, subprocess.TimeoutExpired) as error:
            row.update(ok=False, error=str(error))
        row['seconds'] = round(time.monotonic() - start, 3)
        tests.append(row)
        (work / 'results.json').write_text(json.dumps(dict(binary_sha256_before=initial,
            binary_sha256_after=hashes(), tests=tests), indent=2) + '\n')
        print(('PASS ' if row['ok'] else 'FAIL ') + name, flush=True)
    families = [('sub', 'SubClassOf(:A :B)'), ('type', 'ClassAssertion(:A :a)'),
        ('same', 'SameIndividual(:a :b)'), ('different', 'DifferentIndividuals(:a :b)'),
        ('role', 'ObjectPropertyAssertion(:r :a :b)'), ('negative-role', 'NegativeObjectPropertyAssertion(:r :a :b)')]
    for name, query in families:
        run(name + '-true', query, query)
        run(name + '-false', '', query, False)
    run('builtin-top')
    run('builtin-bottom', query='ClassAssertion(owl:Nothing :a)', answer=False)
    run('literal-builtin-looking', 'ClassAssertion(<owl:Nothing> :a)', 'ClassAssertion(<owl:Nothing> :a)')
    run('anonymous', 'ClassAssertion(:A _:x)', 'ClassAssertion(:A _:x)')
    run('named-anonymous-distinct', 'ClassAssertion(:A _:x)', 'ClassAssertion(:A <_:x>)', False)
    run('unicode-exact-bytes', raw_source='Ontology(\nClassAssertion(<urn:α> <urn:a>)\n)\n',
        raw_query='Ontology(ClassAssertion(<urn:α> <urn:a>))\n')
    rule = 'DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))'
    run('empty-rule-domain', rule, 'ClassAssertion(:B :fresh)', False)
    run('query-name-outside-rule-domain', 'Declaration(NamedIndividual(:a)) ' + rule, 'ClassAssertion(:B :fresh)', False)
    run('original-rule-domain', 'Declaration(NamedIndividual(:a)) ' + rule, 'ClassAssertion(:B :a)')
    run('explicit-independent-mode', query='ClassAssertion(:A :a)', answer=False,
        overrides={'KM_CLASSIFICATION_CHECK': '0'})
    for name, body, query in [('two-query-axioms', '', 'ClassAssertion(owl:Thing :a) ClassAssertion(owl:Thing :b)'),
        ('unsupported-query', '', 'SubObjectPropertyOf(:r :s)'),
        ('unsupported-builtin-subclass', '', 'SubClassOf(owl:Thing :A)'),
        ('data-key', 'HasKey(owl:Thing () (:d))', 'ClassAssertion(owl:Thing :a)'),
        ('source-import', 'Import(<urn:missing>)', 'ClassAssertion(owl:Thing :a)'),
        ('query-import', '', 'Import(<urn:missing>) ClassAssertion(owl:Thing :a)')]:
        run(name, body, query, code=3)
    run('malformed-source', raw_source='Ontology(', code=3)
    run('malformed-query', raw_query='not a query', code=3)
    run('invalid-source-utf8', invalid='source', code=2)
    run('invalid-query-utf8', invalid='query', code=2)
    run('usage', args=[], code=2)
    run('candidate-argument-forbidden', args=['unused', 'unused', '--answer', 'false'], code=2)
    run('missing-file', args=[str(work / 'missing'), str(work / 'missing')], code=2)
    run('missing-checker', overrides={'KM_QUERY_CHECKER': str(work / 'missing')}, code=3)
    run('invalid-budget', overrides={'KM_QUERY_CHECK_BUDGET_S': 'bad'}, code=3)
    def stub(name, body):
        path = work / (name + '.py')
        path.write_text(f'#!{sys.executable}\n' + body + '\n')
        path.chmod(0o755)
        return str(path)
    base = '''import json,sys
assert len(sys.argv)==4 and sys.argv[1]=='--decide'
with open(sys.argv[2]) as f: source=f.read()
with open(sys.argv[3]) as f: query=f.read()
a=dict(format='owl-typed-query-publication-v1',accepted=True,source=source,query=query,answer=False)
'''
    run('checker-actual-false', answer=False, overrides={'KM_QUERY_CHECKER': stub('valid-false', base + 'print(json.dumps(a))')})
    mutations = {'wrong-source': "a['source']+=' '", 'wrong-query': "a['query']+=' '",
        'wrong-format': "a['format']='other'", 'not-accepted': "a['accepted']=False",
        'extra-field': "a['extra']=True", 'string-answer': "a['answer']='false'", 'null-answer': "a['answer']=None"}
    for field in ['format', 'accepted', 'source', 'query', 'answer']:
        mutations['missing-' + field] = 'del a[' + repr(field) + ']'
    for name, mutation in mutations.items():
        run('checker-' + name, overrides={'KM_QUERY_CHECKER': stub(name, base + mutation + '\nprint(json.dumps(a))')}, code=3)
    for name, statement in [('duplicate', "print('{\"answer\":true,'+json.dumps(a)[1:])"),
        ('escaped-duplicate', "print('{\"\\\\u0061nswer\":true,'+json.dumps(a)[1:])"),
        ('trailing', "print(json.dumps(a)+'{}')"), ('malformed', "print('not-json')"),
        ('nonzero-output', "print(json.dumps(a));sys.exit(1)"), ('declined', 'sys.exit(3)')]:
        run('checker-' + name, overrides={'KM_QUERY_CHECKER': stub(name, base + statement)}, code=3)
    run('checker-timeout', overrides={'KM_QUERY_CHECKER': stub('timeout', 'import time;time.sleep(10)'),
        'KM_QUERY_CHECK_BUDGET_S': '0.02'}, code=124)
    assert hashes() == initial, 'native binaries changed during controls'
    return 0 if all(t['ok'] for t in tests) else 1


if __name__ == '__main__':
    raise SystemExit(main())
