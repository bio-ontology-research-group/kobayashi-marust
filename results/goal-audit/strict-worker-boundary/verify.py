#!/usr/bin/env python3
"""Check the historical strict-worker evidence without depending on live binaries."""
import hashlib
import json
from pathlib import Path
import tarfile

HERE = Path(__file__).resolve().parent
receipt = json.loads((HERE/'receipt.json').read_text())
sha = lambda b: hashlib.sha256(b).hexdigest()
for name, digest in receipt['evidence'].items():
    assert sha((HERE/name).read_bytes()) == digest, name
with tarfile.open(HERE/'sources.tar.gz') as archive:
    assert set(archive.getnames()) == set(receipt['sources'])
    for name, digest in receipt['sources'].items():
        assert sha(archive.extractfile(name).read()) == digest, name
results = json.loads((HERE/'native-results.json').read_text())
assert len(results['tests']) == 27 and all(row['ok'] for row in results['tests'])
assert results['binary_sha256'] == receipt['binary_sha256']
initial = json.loads((HERE/'initial-harness-results.json').read_text())
assert {row['name'] for row in initial['tests'] if not row['ok']} == {
    'tableau-multicall-mode-off', 'tableau-standalone-mode-off', 'supervised-tableau'}
assert '2 passed; 0 failed' in (HERE/'unit.log').read_text()
assert '8 passed; 0 failed' in (HERE/'runner-tests.log').read_text()
assert 'Finished `dev` profile' in (HERE/'build.log').read_text()
print('PASS: 27 native controls, 2 context tests, 8 worker-runner tests; initial harness failures retained')
