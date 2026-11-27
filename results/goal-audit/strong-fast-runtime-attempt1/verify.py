#!/usr/bin/env python3
"""Verify a historical failed runtime attempt without claiming a release pass."""
import gzip
import hashlib
import json
from pathlib import Path
import tarfile

here = Path(__file__).resolve().parent
r = json.loads((here / 'receipt.json').read_text())
sha = lambda b: hashlib.sha256(b).hexdigest()
for path, digest in r['evidence'].items():
    assert sha((here / path).read_bytes()) == digest, path
with tarfile.open(here / 'source.tar.gz') as archive:
    assert set(archive.getnames()) == set(r['sources'])
    for path, digest in r['sources'].items():
        assert sha(archive.extractfile(path).read()) == digest, path
s = json.loads((here / 'build-status.json').read_text())
assert s['status'] == 'failed' and s['exit_code'] == 1 and s['sources_unchanged']
assert [(x['name'], x['status']) for x in s['stages']] == [
    ('rule-native-build', 'passed'), ('rule-native-tests', 'failed')]
for path, digest in s['sources'].items():
    assert r['sources'][path] == digest, path
t = json.loads((here / 'results.json').read_text())
assert t['binary_sha256'] == r['binary_sha256']
assert t['address_space_bytes'] == 3 * 1024**3 and t['timeout_seconds'] == 45
assert len(t['tests']) == 14 and sum(x['ok'] for x in t['tests']) == 11
failed = [x for x in t['tests'] if not x['ok']]
assert [x['name'] for x in failed] == [
    'fresh-self-role', 'object-key-equality', 'object-key-fresh-outside-domain']
assert all('timed out after 45 seconds' in x['error'] for x in failed)
build = gzip.decompress((here / 'rule-native-build.log.gz').read_bytes()).decode()
assert 'Build completed successfully' in build and 'sorryAx' not in build
print('PASS historical receipt: 11/14 native controls pass; three timeouts remain')
