#!/usr/bin/env python3
"""Verify the frozen integrated candidate, including its twelve timeouts."""
import gzip
import hashlib
import json
from pathlib import Path
import re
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
    committed = subprocess.check_output(['git', 'show', r['source_commit'] + ':' + path], cwd=root)
    assert sha(committed) == digest, path
s = json.loads((here / 'status.json').read_text())
assert s['binaries_unchanged'] and s['finished_utc'] and s['snapshot_ready_utc']
assert s['sources'] == r['sources'] and s['binary_sha256'] == r['binary_sha256']
assert [x['step'] for x in s['steps'] if x['status'] != 'passed'] == [
    'typed-query-publication', 'query-batch-publication', 'query-self']
total = passed = 0
for name, binary, count, good in [
    ('typed-query', 'km-owl-general-query-publication', 59, 57),
    ('query-batch', 'km-owl-general-query-batch-publication', 53, 52),
    ('query-self', 'km-owl-general-query-publication', 9, 0),
    ('rule-publication', 'km-owl-general-rule-publication', 37, 37),
    ('reference', 'km-owl-reference', 45, 45),
    ('publication', 'km-owl-general-publication', 40, 40),
]:
    result = json.loads((here / (name + '-results.json')).read_text())
    assert result['binary_sha256'] == r['binary_sha256'][binary], name
    rows = result['tests']
    assert len(rows) == count and sum(x['ok'] for x in rows) == good, name
    assert all('timed out after 45 seconds' in x['error'] for x in rows if not x['ok']), name
    total += count
    passed += good
for name, count in [('string-lengths', 28), ('refined-strings', 15)]:
    rows = [json.loads(line) for line in (here / 'logs' / (name + '.log')).read_text().splitlines()]
    tests = [x for x in rows if 'file' in x]
    assert len(tests) == count and all(x['pass'] for x in tests)
    assert rows[0]['sha256'] == r['binary_sha256']['km-owl-reference']
    assert rows[-1]['binary_unchanged']
    total += count
    passed += count
for name, count in [('ordinary-search', 8), ('loop-free-search', 6)]:
    log = (here / 'logs' / (name + '.log')).read_text()
    assert f'PASS: all {count} bounded runtime regressions.' in log
    assert len(re.findall(r'^PASS ', log, re.M)) == count
    total += count
    passed += count
assert (passed, total) == (288, 300)
build = gzip.decompress((here / 'logs/full-build.log.gz').read_bytes()).decode()
assert 'Build completed successfully (12753 jobs).' in build and 'sorryAx' not in build
audit = gzip.decompress((here / 'logs/project-axioms.log.gz').read_bytes()).decode()
m = re.search(r'PROJECT_AXIOM_AUDIT checked=(\d+) allowed=\[([^]]*)\]', audit)
assert m and int(m[1]) == r['project_declarations'] == 71353
assert set(x.strip() for x in m[2].split(',')) == {'propext', 'Classical.choice', 'Quot.sound'}
assert 'sorryAx' not in audit
legacy = json.loads((here / 'legacy-probe.json').read_text())
assert legacy['passed'] and legacy['exit_code'] == 0
assert legacy['binary_sha256'] == r['binary_sha256']['km-sriqd-probe']
assert legacy['source_sha256'] == sha((here / 'legacy-probe.ofn').read_bytes())
assert legacy['stdout'] == legacy['expected_stdout']
print('PASS historical receipt: full build/audit pass; 288/300 native controls, twelve timeouts; legacy probe repaired')
