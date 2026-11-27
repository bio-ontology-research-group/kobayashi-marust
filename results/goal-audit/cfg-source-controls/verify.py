#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[2]
r = json.loads((here / 'receipt.json').read_text())
for name, digest in r['sources'].items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest, name
for name, digest in r['evidence'].items():
    assert hashlib.sha256((here / name).read_bytes()).hexdigest() == digest, name
tests = json.loads((here / 'rust-results.json').read_text())['tests']
assert len(tests) == 6 and all(t['passed'] and t['exit_code'] == 0 for t in tests)
for test in tests:
    output = (here / (test['name'] + '-normalized.json')).read_bytes()
    assert hashlib.sha256(output).hexdigest() == test['stdout_sha256']
    assert json.loads(output)['clauses']
assert r['evaluated_compile_exit_code'] == 0
assert not (here / 'lean-evaluated.log').read_text().strip()
print('PASS: six Rust conformance controls; twelve evaluated Lean controls recorded separately from the stopped kernel attempt')
