#!/usr/bin/env python3
"""Check evidence hashes/axioms; optionally compile only the two new proof modules.

Compilation needs the already populated dependency cache. It performs no Lake
build, package download, native compilation, or classifier run.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULES = ['RegularLanguageObstacle', 'RegularLanguageObstacleDFA']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def check_axioms(text, expected):
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text)
    actual = {}
    for name, axiom_text in reports:
        axioms = {s.strip() for s in axiom_text.split(',') if s.strip()}
        if not axioms <= ALLOWED_AXIOMS:
            raise SystemExit(f'Unexpected axioms for {name}: {axioms - ALLOWED_AXIOMS}')
        actual[name] = sorted(axioms)
    if set(actual) != set(expected):
        raise SystemExit(f'Axiom-report theorem mismatch: {set(actual) ^ set(expected)}')
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compile', action='store_true')
    parser.add_argument('--cpu', type=int, default=6)
    parser.add_argument('--cache', type=Path,
        default=Path('/mnt/data2/leechuck/km-work/goal-lean-completeness-cache'))
    parser.add_argument('--private-deps', type=Path,
        default=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-build/lib/lean'))
    args = parser.parse_args()
    manifest = json.loads((HERE / 'manifest.json').read_text())
    for rel, expected in manifest['sha256'].items():
        actual = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f'Hash mismatch: {rel}')
    for module in MODULES:
        check_axioms((HERE / (module + '.log')).read_text(), manifest['theorems'][module])
    print(f'Verified {len(manifest["sha256"])} hashes and seven standard-only axiom reports')
    observed = json.loads((HERE / 'classify.json').read_text())
    print(f'Recorded classifier exit {observed["returncode"]}; timed out: {observed["timed_out"]}')
    if not args.compile:
        return
    output = ROOT / '.work/regular-language-verification/lib/lean'
    dest = output / 'ContextCalculus/SROIQ'
    dest.mkdir(parents=True, exist_ok=True)
    paths = [output, args.private_deps, args.cache / 'build/lib/lean']
    paths += sorted((args.cache / 'packages').glob('*/.lake/build/lib/lean'))
    env = dict(os.environ, LEAN_PATH=':'.join(map(str, paths)), LEAN_NUM_THREADS='1',
               MALLOC_ARENA_MAX='2')
    for module in MODULES:
        target = dest / (module + '.olean')
        if target.is_symlink():
            raise SystemExit(f'Refusing to overwrite linked dependency: {target}')
        command = ['taskset', '-c', str(args.cpu), 'lean', '+' + manifest['toolchain'],
                   '-j1', '-s65536', '-o', str(target),
                   'ContextCalculus/SROIQ/' + module + '.lean']
        result = subprocess.run(command, cwd=ROOT / 'lean', env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = ROOT / '.work/regular-language-verification' / (module + '.log')
        log.write_text(result.stdout)
        if result.returncode:
            raise SystemExit(f'{module} failed; see {log}')
        check_axioms(result.stdout, manifest['theorems'][module])
        print(f'{module}: compiled; allowed axioms only')


if __name__ == '__main__':
    main()
