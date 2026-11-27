#!/usr/bin/env python3
"""Verify recorded source hashes and legacy compatibility; optionally recompile.

Run after other Lean builds have finished. --compile uses a private output
folder and the checkout's existing pinned dependency cache; it performs no
native enumeration or package downloads.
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
MODULES = [
    'AutomatonRanked', 'AutomatonRankCheck', 'ChainEncodingWithListing',
    'ChainEnc', 'ChainRanked', 'AutomatonRankedTests',
    'ChainFast', 'ChainEncN', 'ChainSelf',
]


def declarations(source, kind):
    result = {}
    for match in re.finditer(r'^(' + kind + r') (\w+)\b.*?(?=\n\n|\Z)', source, re.M | re.S):
        body = match.group()
        if kind == 'theorem':
            body = body.split(':=', 1)[0].split('\n  |', 1)[0].rstrip()
        result[match.group(2)] = body
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compile', action='store_true')
    args = parser.parse_args()
    manifest = json.loads((HERE / 'manifest.json').read_text())
    for rel, expected in manifest['sha256'].items():
        actual = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f'Hash mismatch: {rel}')
    evidence = (HERE / 'checked-theorems.log').read_text()
    for axioms in re.findall(r'depends on axioms: \[(.*?)\]', evidence):
        unexpected = set(axioms.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}
        if unexpected:
            raise SystemExit(f'Unexpected theorem axioms: {unexpected}')
    rel = 'lean/ContextCalculus/SROIQ/ChainEnc.lean'
    previous = subprocess.check_output(
        ['git', 'show', manifest['baseline'] + ':' + rel], cwd=ROOT, text=True)
    current = (ROOT / rel).read_text()
    for kind in ['def|abbrev', 'theorem']:
        old, new = declarations(previous, kind), declarations(current, kind)
        if old != new:
            raise SystemExit(f'Legacy {kind} compatibility mismatch')
        print(f'Unchanged legacy {kind}: {len(old)} declarations')
    print(f'Verified {len(manifest["sha256"])} source/evidence hashes')
    if args.compile:
        lean = ROOT / 'lean'
        output = ROOT / '.work/role-ranked-verification/lib/lean'
        dest = output / 'ContextCalculus/SROIQ'
        dest.mkdir(parents=True, exist_ok=True)
        paths = [output, lean / '.lake/build/lib/lean']
        paths += sorted((lean / '.lake/packages').glob('*/.lake/build/lib/lean'))
        env = dict(os.environ, LEAN_PATH=':'.join(map(str, paths)),
                   LEAN_NUM_THREADS='1', MALLOC_ARENA_MAX='2', MIMALLOC_PURGE_DELAY='0')
        toolchain = (lean / 'lean-toolchain').read_text().strip()
        for name in MODULES:
            print(f'Checking {name}', flush=True)
            subprocess.run(['lean', '+' + toolchain, '-j1', '-o', str(dest / (name + '.olean')),
                            str(lean / 'ContextCalculus/SROIQ' / (name + '.lean'))],
                           cwd=lean, env=env, check=True)
        print('All ranked modules and direct legacy dependents compiled')


if __name__ == '__main__':
    main()
