#!/usr/bin/env python3
"""Verify archived sources, builds, axiom audit and 472 native controls."""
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
assert all(x['status'] == 'passed' for x in b['stages'])
for path, digest in b['sources'].items():
    assert r['sources'][path] == digest, path
    assert sha(subprocess.check_output(['git', 'show', r['source_commit'] + ':' + path], cwd=root)) == digest, path
assert subprocess.check_output(['git', 'rev-parse', r['rust_source_commit'] + ':engine'], cwd=root).decode().strip() == r['rust_engine_tree']
s = json.loads((here / 'status.json').read_text())
assert s['live_sources_unchanged'] and s['binaries_unchanged'] and s['finished_utc']
assert s['sources'] == r['sources'] and s['binary_sha256'] == r['binary_sha256']
assert len(s['steps']) == 14 and all(x['status'] == 'passed' for x in s['steps'])
total = 0
for name, binary, count in [
    ('typed-query-tests', 'km-owl-general-query-publication', 59),
    ('query-batch-tests', 'km-owl-general-query-batch-publication', 53),
    ('query-self-tests', 'km-owl-general-query-publication', 9),
    ('publication-tests', 'km-owl-general-publication', 41),
    ('reference-tests', 'km-owl-reference', 45),
    ('rule-publication-tests', 'km-owl-general-rule-publication', 37),
    ('primary-rule-tests', 'km-owl-general-publication', 37),
    ('prior-rule-query', 'km-general-rule-query-tests', 14),
]:
    result = json.loads((here / (name + '-results.json')).read_text())
    assert result['binary_sha256'] == r['binary_sha256'][binary], name
    assert len(result['tests']) == count and all(x['ok'] for x in result['tests']), name
    total += count
expected = {r['binary_sha256']['km'], r['binary_sha256']['km-owl-general-publication']}
for name, count in [('production', 38), ('incremental', 22), ('rendering', 60)]:
    result = json.loads((here / (name + '-tests-results.json')).read_text())
    assert set(result['binary_sha256'].values()) == expected
    assert len(result['tests']) == count and all(x['ok'] for x in result['tests']), name
    total += count
for name, count in [('string-lengths', 28), ('refined-strings', 15)]:
    rows = [json.loads(line) for line in (here / 'logs' / (name + '.log')).read_text().splitlines()]
    assert rows[0]['sha256'] == r['binary_sha256']['km-owl-reference']
    assert rows[-1]['binary_unchanged']
    assert len(rows[1:-1]) == count and all(x['pass'] for x in rows[1:-1])
    total += count
for name, count in [('ordinary-search', 8), ('loop-free-search', 6)]:
    log = (here / 'logs' / (name + '.log')).read_text()
    assert len(re.findall(r'^PASS ', log, re.M)) == count
    assert 'FAIL' not in log and f'PASS: all {count} bounded runtime regressions.' in log
    total += count
assert total == r['native_checks'] == 472
build = gzip.decompress((here / 'logs/full-build.log.gz').read_bytes()).decode()
assert 'Build completed successfully (12788 jobs).' in build and 'sorryAx' not in build
audit = gzip.decompress((here / 'logs/project-axioms.log.gz').read_bytes()).decode()
assert 'error:' not in audit and 'sorryAx' not in audit
assert re.search(r'PROJECT_AXIOM_AUDIT checked=(\d+)', audit).group(1) == str(r['project_declarations'])
print(f'PASS: 472 native controls, full build, {r["project_declarations"]} project declarations audited')
