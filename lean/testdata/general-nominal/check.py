#!/usr/bin/env python3
"""Bounded native tests for the explicitly selected general reference route."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
OWL = 'http://www.w3.org/2002/07/owl#'

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary', type=Path, default=ROOT / '.lake/build/bin/km-owl-reference')
    ap.add_argument('--workdir', type=Path, default=ROOT.parent / '.work/general-native-tests')
    ap.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    args = ap.parse_args()
    binary = args.binary.resolve(strict=True)
    binary_hash = hashlib.sha256(binary.read_bytes()).hexdigest()
    work = args.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='2', LEAN_STACK_SIZE_KB='65536')
    records = []

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
        os.sched_setaffinity(0, {args.cpu})

    def case(name, body='', options=(), code=0, expected=None, source=None, legacy=False):
        path = source or work / (name + '.ofn')
        if source is None:
            path.write_text('Prefix(:=<urn:ex:>)\nOntology(\n' + body + '\n)\n')
        cmd = [str(binary)] + ([] if legacy else ['--procedure', 'sroiq-general']) + list(options) + [str(path)]
        start = time.monotonic()
        row = {'name': name, 'command': cmd}
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, env=env,
                               timeout=45, preexec_fn=limits)
            row.update(exit_code=p.returncode, stdout=p.stdout, stderr=p.stderr)
            assert p.returncode == code, f'exit {p.returncode}, expected {code}: {p.stderr[:300]}'
            if code:
                assert not p.stdout.strip(), f'refusal printed an answer: {p.stdout}'
            elif expected == 'accepted':
                assert p.stdout.strip() == 'accepted', p.stdout
            else:
                result = json.loads(p.stdout)
                for key, value in expected.items():
                    assert result.get(key) == value, f'{key}: {result.get(key)!r} != {value!r}'
            row['ok'] = True
        except (subprocess.TimeoutExpired, AssertionError, ValueError) as e:
            row.update(ok=False, error=str(e))
        row['seconds'] = round(time.monotonic() - start, 3)
        records.append(row)
        (work / 'results.json').write_text(json.dumps({'binary': str(binary),
            'binary_sha256': binary_hash,
            'tests': records}, indent=2) + '\n')
        print(('PASS ' if row['ok'] else 'FAIL ') + name, flush=True)

    def typ(name, body, cls, ind='urn:ex:a', value=True, kind='named', canonical=None):
        case(name, body, ['--type', cls, ind], expected={
            'format': 'owl-type-v1', 'class': canonical or cls.strip('<>'),
            'individual': ind.strip('<>'), 'individual_kind': kind, 'entailed': value})

    case('empty', expected={'format': 'owl-consistency-v1', 'consistent': True})
    case('inconsistent', 'SubClassOf(owl:Thing owl:Nothing)',
         expected={'format': 'owl-consistency-v1', 'consistent': False})
    for short, value in [('Thing', True), ('Nothing', False)]:
        for label, spelling in [('prefix', 'owl:' + short), ('full', OWL + short),
                                ('bracketed', '<' + OWL + short + '>')]:
            typ('builtin-' + short + '-' + label, '', spelling, value=value, canonical=OWL + short)
    typ('fresh-class', '', 'urn:ex:Fresh', value=False)
    typ('asserted-class', 'ClassAssertion(:A :a)', '<urn:ex:A>', '<urn:ex:a>')
    typ('ordinary-short-nothing', 'ClassAssertion(<owl:Nothing> :a)', '<owl:Nothing>')
    typ('ordinary-short-not-builtin', 'ClassAssertion(<owl:Nothing> :a)', 'owl:Nothing',
        value=False, canonical=OWL + 'Nothing')
    typ('ordinary-short-thing-not-builtin', '', '<owl:Thing>', value=False)
    typ('anonymous-asserted', 'ClassAssertion(:A _:x)', 'urn:ex:A', '_:x', kind='anonymous')
    typ('named-same-spelling-unforced', 'ClassAssertion(:A _:x)', 'urn:ex:A', '<_:x>', value=False)
    typ('named-same-spelling-asserted', 'ClassAssertion(:A <_:x>)', 'urn:ex:A', '<_:x>')
    typ('anonymous-same-spelling-unforced', 'ClassAssertion(:A <_:x>)', 'urn:ex:A', '_:x',
        value=False, kind='anonymous')
    typ('inconsistent-type', 'SubClassOf(owl:Thing owl:Nothing)', 'urn:ex:Fresh')
    case('empty-admission', options=['--check'], expected='accepted')
    case('self-admission', 'ClassAssertion(ObjectHasSelf(:r) _:x)', ['--check'], expected='accepted')
    case('self-query-admission', 'ClassAssertion(ObjectHasSelf(:r) _:x)',
         ['--check', '--type', 'owl:Thing', '_:x'], expected='accepted')
    loop = ('SubClassOf(ObjectOneOf(:o) ObjectSomeValuesFrom(:t :X))\n'
            'DisjointClasses(:X ObjectOneOf(:o))\n'
            'SubClassOf(:X ObjectSomeValuesFrom(:r ObjectOneOf(:o)))\n'
            'SubClassOf(ObjectOneOf(:o) ObjectMaxCardinality(1 ObjectInverseOf(:r) :X))\n'
            'SubClassOf(:X ObjectSomeValuesFrom(:s :X))\nIrreflexiveObjectProperty(:s)')
    case('general-nominal-self-admission', loop, ['--check'], expected='accepted')
    case('nonsimple-negative-self', 'TransitiveObjectProperty(:r)\nIrreflexiveObjectProperty(:r)',
         ['--check'], code=3)
    case('key-refusal', 'HasKey(:A (:r) ())', ['--check'], code=3)
    case('query-key-refusal', 'HasKey(:A (:r) ())', ['--check', '--type', 'urn:ex:A', 'urn:ex:a'], code=3)
    case('parse-refusal', 'not valid functional syntax', code=3)
    case('row-refusal', options=['--row', 'consistent'], code=2)
    case('index-refusal', options=['--print-index'], code=2)
    case('bad-query-bracket', options=['--type', '<urn:ex:A', 'urn:ex:a'], code=2)
    case('empty-anonymous-query', options=['--type', 'urn:ex:A', '_:'], code=2)
    case('missing-hint', options=['--hint', str(work / 'missing.hint')], code=2)
    badhint = work / 'bad.hint'; badhint.write_text('not a hint\n')
    case('malformed-hint', options=['--hint', str(badhint)], code=2)
    case('missing-source', source=work / 'missing.ofn', code=2)
    case('self-consistent-with-hint', source=ROOT / 'testdata/sroiq/irreflexive-sat.ofn',
         options=['--hint', str(ROOT / 'testdata/sroiq/irreflexive-sat.hint')],
         expected={'format': 'owl-consistency-v1', 'consistent': True})
    # The old bounded role listing stops before this finite chain closes.
    # Check admission only: ranked completeness does not imply practical search.
    ranked_chain = ('SubObjectPropertyOf(ObjectPropertyChain(' +
                    ' '.join([':b'] * 65) + ') :a)\n'
                    'SubClassOf(:A ObjectAllValuesFrom(:a :B))')
    case('ranked-beyond-legacy-rounds', ranked_chain, ['--check'], expected='accepted')
    case('ranked-query-beyond-legacy-rounds', ranked_chain,
         ['--check', '--type', 'owl:Thing', '_:fresh'], expected='accepted')
    case('legacy-role-rounds-refusal', ranked_chain,
         ['--procedure', 'sroiq-c2a', '--check'], legacy=True, code=3)
    # Alias normalization admits this finite role language beyond the old union.
    strong_alias = ('EquivalentObjectProperties(:r :s)\n'
                    'SubObjectPropertyOf(ObjectPropertyChain(:r :r) :s)\n'
                    'ObjectPropertyAssertion(:r :a :b)\n'
                    'ObjectPropertyAssertion(:r :b _:c)')
    case('strong-alias-admission', strong_alias, ['--check'], expected='accepted')
    case('strong-alias-thing-query', strong_alias,
         ['--check', '--type', 'owl:Thing', '_:c'], expected='accepted')
    case('strong-alias-nothing-query', strong_alias,
         ['--check', '--type', 'owl:Nothing', '_:c'], expected='accepted')
    case('legacy-alias-refusal', strong_alias,
         ['--procedure', 'sroiq-c2a', '--check'], legacy=True, code=3)
    case('strong-alias-unsafe-count', strong_alias+' SubClassOf(owl:Thing ObjectMaxCardinality(1 :r owl:Thing))',
         ['--check'], code=3)
    case('strong-alias-unsafe-self', strong_alias+' SubClassOf(:A ObjectComplementOf(ObjectHasSelf(:r)))',
         ['--check'], code=3)
    case('strong-alias-safe-self', strong_alias+' SubClassOf(:A ObjectHasSelf(:t))',
         ['--check'], expected='accepted')
    case('legacy-default', legacy=True, expected={'format': 'owl-sparse-v1'})
    passed = sum(r['ok'] for r in records)
    print(f'{passed}/{len(records)} passed; evidence {work / "results.json"}')
    return 0 if passed == len(records) else 1

if __name__ == '__main__':
    raise SystemExit(main())
