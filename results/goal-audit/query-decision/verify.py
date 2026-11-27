#!/usr/bin/env python3
"""Verify the historical query-decision sources, native controls and both Java profiles."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ap = argparse.ArgumentParser()
ap.add_argument('--current', action='store_true', help='also require current source bytes')
ap.add_argument('--artifacts', action='store_true', help='require retained local binaries and Java classes')
a = ap.parse_args()
base = Path(__file__).resolve().parent
root = base.parents[2]
r = json.loads((base / 'receipt.json').read_text())
def digest(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()
def git_hash(commit, path):
    return hashlib.sha256(subprocess.check_output(['git', 'show', commit + ':' + path], cwd=root)).hexdigest()
for path, value in r['sources'].items():
    actual = digest(root / path) if a.current or not r['source_commit'] else git_hash(r['source_commit'], path)
    assert actual == value, path
for path, value in r['evidence'].items():
    assert digest(base / path) == value, path
proof = json.loads((base / 'lean-native-manifest.json').read_text())
for path, value in proof['sources'].items():
    assert git_hash(proof['source_commit'], path) == value, path
build = json.loads((base / 'lean-build-status.json').read_text())
assert build['status'] == 'passed' and build['sources_unchanged']
assert all(s['exit_code'] == 0 for s in build['stages'])
assert 'PROJECT_AXIOM_AUDIT checked=73997 allowed=[propext, Quot.sound, Classical.choice]' in (base / 'lean-project-axiom-audit.log').read_text()
status = json.loads((base / 'query-decision-maven-status.json').read_text())
assert len(status['runs']) == 6 and all(x['exit'] == 0 for x in status['runs'])
assert status['binary_hashes_before'] == status['binary_hashes_after']
for run in status['runs']:
    log = (base / ('query-decision-maven-' + run['profile'] + '-' + run['suite'] + '.log')).read_text()
    assert 'BUILD SUCCESS' in log
    n = 59 if run['suite'] == 'strict' else 3
    assert f'Tests run: {n}, Failures: 0, Errors: 0, Skipped: 0' in log
for path, value in r['sources'].items():
    if path.startswith('protege/'):
        assert status['sources'][path[len('protege/'):]] == value, path
for filename, count in [('decision-results.json', 57), ('candidate-results.json', 67)]:
    result = json.loads((base / filename).read_text())
    assert len(result['tests']) == count and all(t['ok'] for t in result['tests']), filename
    if filename == 'decision-results.json':
        assert result['binary_sha256_before'] == result['binary_sha256_after']
        expected = result['binary_sha256_before']
    else:
        expected = result['binary_sha256']
    for path, value in expected.items():
        assert status['binary_hashes_before'][path] == value, path
assert '4 passed; 0 failed' in (base / 'query-decision-rust-unit.log').read_text()
assert 'OK (11 tests)' in (base / 'query-decision-java-unit.log').read_text()
if a.artifacts:
    for path, value in status['binary_hashes_before'].items():
        assert digest(Path(path)) == value, path
    for path, value in r['artifacts'].items():
        assert digest(Path(path)) == value, path
print('PASS: historical sources; 57 decision and 67 candidate native checks; 59 strict/renderer plus 6 finite-mode Java checks per profile; stable artifact hashes.')
print('Scope: explicit admitted original-source Boolean decisions; no property collection integration or whole-release claim.')
