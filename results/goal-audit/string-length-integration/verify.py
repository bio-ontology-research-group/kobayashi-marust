#!/usr/bin/env python3
"""Verify string-length sources, axiom audits and paired native controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--current', action='store_true')
parser.add_argument('--compile', action='store_true', help='replay changed modules using matching dependency caches')
parser.add_argument('--require-after', action='store_true')
parser.add_argument('--cache', type=Path, default=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache'))
parser.add_argument('--dependency-build', type=Path, default=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-build/lib/lean'))
parser.add_argument('--build', type=Path, default=root / '.work/string-length-replay')
parser.add_argument('--cpu', type=int, default=6)
args = parser.parse_args()
manifest = json.loads((here / 'source-manifest.json').read_text())
for name, expected in manifest['sources'].items():
    if manifest['source_commit']:
        source = subprocess.check_output(['git', 'show', manifest['source_commit'] + ':' + name], cwd=root)
    else:
        source = (root / name).read_bytes()
    assert hashlib.sha256(source).hexdigest() == expected, name
    if args.current or args.compile:
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == expected, name
for line in (here / 'SHA256SUMS').read_text().splitlines():
    expected, name = line.split('  ', 1)
    assert hashlib.sha256((here / name).read_bytes()).hexdigest() == expected, name

required = {'length_bound_lt', 'lengthCellEval_correct', 'restCell_strR_iff',
            'facet_string_length', 'cellSpec', 'evalCell_correct',
            'ext_iff_drEval', 'oracleSpec_owl'}


def audit(text):
    assert 'error:' not in text and 'sorryAx' not in text
    names = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text):
        assert {s.strip() for s in raw.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}, name
        names.add(name.removeprefix('ContextCalculus.OWL.Datatypes.'))
    assert required <= names, required - names


audit('\n'.join(p.read_text() for p in here.glob('*.log')))
attempt = here / 'native-after-attempt1.jsonl'
if attempt.exists():
    rows = [json.loads(line) for line in attempt.read_text().splitlines()]
    cases = [r for r in rows if 'pass' in r]
    assert len(cases) == 28 and sum(r['pass'] for r in cases) == 26
    failed = [r for r in cases if not r['pass']]
    assert {r['file'] for r in failed} == {'range-positive.ofn', 'min-tail.ofn'}
    assert all(r['actual'] == 'failure' and 'timed out' in r['error'] for r in failed)
    assert rows[-1]['binary_unchanged']
labels = []
for label in ['before', 'after']:
    path = here / f'native-{label}.jsonl'
    if not path.exists():
        assert label == 'after' and not args.require_after, path
        continue
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    cases = [r for r in rows if 'pass' in r]
    assert len(cases) == 28 and all(r['pass'] for r in cases), label
    assert rows[-1]['binary_unchanged'], label
    labels.append(label)

if args.compile:
    output = args.build.resolve() / 'lib/lean'
    logs = args.build.resolve() / 'logs'
    logs.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    env['LEAN_PATH'] = ':'.join([str(output), str(args.dependency_build.resolve()),
        str(args.cache.resolve() / 'build/lib/lean')] +
        [str(p / '.lake/build/lib/lean') for p in (args.cache.resolve() / 'packages').iterdir()])
    for name in manifest['compile_modules']:
        relative = Path(name).relative_to('lean')
        target = output / relative.with_suffix('.olean')
        assert not target.is_symlink(), target
        target.parent.mkdir(parents=True, exist_ok=True)
        with (logs / (relative.stem + '.log')).open('w') as log:
            subprocess.run(['taskset', '-c', str(args.cpu), 'lean', '+' + manifest['toolchain'],
                '-j1', '-s65536', '-o', str(target), str(relative)], cwd=root / 'lean',
                env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    audit('\n'.join(p.read_text() for p in logs.glob('*.log')))

print(f"verified {len(manifest['sources'])} source hashes, 8 capstones, native: {', '.join(labels)}")
