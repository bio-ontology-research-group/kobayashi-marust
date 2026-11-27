#!/usr/bin/env python3
"""Verify the focused publication pass and retain the invalid first fixtures."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

here = Path(__file__).resolve().parent
root = here.parents[2]
r = json.loads((here / 'receipt.json').read_text())
sha = lambda b: hashlib.sha256(b).hexdigest()
for path, digest in r['evidence'].items():
    assert sha((here / path).read_bytes()) == digest, path
with tarfile.open(here / 'source.tar.gz') as archive:
    assert set(archive.getnames()) == set(r['sources'])
    for path, digest in r['sources'].items():
        assert sha(archive.extractfile(path).read()) == digest, path
b = json.loads((here / 'build-status.json').read_text())
assert b['status'] == 'passed' and b['sources_unchanged']
for path, digest in b['sources'].items():
    assert r['sources'][path] == digest, path
    source = subprocess.check_output(['git', 'show', r['source_commit'] + ':' + path], cwd=root)
    assert sha(source) == digest, path
assert subprocess.check_output(['git', 'rev-parse', r['rust_source_commit'] + ':engine'], cwd=root).decode().strip() == r['rust_engine_tree']
s = json.loads((here / 'status.json').read_text())
assert s['binaries_unchanged'] and s['finished_utc'] and s['snapshot_ready_utc']
assert s['sources'] == r['sources'] and s['binary_sha256'] == r['binary_sha256']
assert [x['step'] for x in s['steps'] if x['status'] != 'passed'] == ['production-classification']
total = 0
for name, binary, count in [
    ('query-self', 'km-owl-general-query-publication', 9),
    ('publication', 'km-owl-general-publication', 41),
    ('rule-publication', 'km-owl-general-rule-publication', 37),
    ('primary-rule', 'km-owl-general-publication', 37),
]:
    result = json.loads((here / (name + '-results.json')).read_text())
    assert result['binary_sha256'] == r['binary_sha256'][binary], name
    assert len(result['tests']) == count and all(x['ok'] for x in result['tests']), name
    total += count
expected_binaries = {r['binary_sha256']['km'], r['binary_sha256']['km-owl-general-publication']}
for name, count in [('production-tests-corrected', 38), ('incremental', 22), ('rendering', 60)]:
    result = json.loads((here / (name + '-results.json')).read_text())
    assert set(result['binary_sha256'].values()) == expected_binaries
    assert len(result['tests']) == count and all(x['ok'] for x in result['tests']), name
    if name == 'incremental':
        assert result['binaries_unchanged']
    total += count
assert total == 244
initial = json.loads((here / 'production-results.json').read_text())
assert set(initial['binary_sha256'].values()) == expected_binaries
assert len(initial['tests']) == 38 and sum(x['ok'] for x in initial['tests']) == 34
failed = [x for x in initial['tests'] if not x['ok']]
assert [x['name'] for x in failed] == [
    'rule-only-class-empty-domain', 'rule-only-class-named-domain',
    'object-key-empty-domain', 'data-key-refused']
assert all(x['exit_code'] == 2 and not x['stdout'].strip() for x in failed)
assert all('invalid OWL 2 DL input' in x['stderr'] for x in failed)
build = gzip.decompress((here / 'logs/full-build.log.gz').read_bytes()).decode()
assert 'Build completed successfully (12776 jobs).' in build and 'sorryAx' not in build
print('PASS focused receipt: 244 checks; four original invalid fixtures retained; full key-query gate remains separate')
