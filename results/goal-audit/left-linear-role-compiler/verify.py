#!/usr/bin/env python3
"""Verify the frozen compiler sources and their retained direct-build audits."""
import hashlib
import json
from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = here.parents[2]
state = json.loads((here / 'validation.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert state['status'] == 'PASS'
assert sha(root / state['report']) == state['report_sha256']
audits = 0
guards = 0
for row in state['modules']:
    source = root / row['module']
    log = here / Path(row['log']).name
    assert sha(source) == row['sha256'], source
    assert sha(log) == row['log_sha256'], log
    text = log.read_text()
    assert 'sorryAx' not in text and 'error:' not in text
    reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S))
    assert set(reports) == set(row['capstones'])
    for axioms in reports.values():
        assert set(a.strip() for a in axioms.split(',') if a.strip()) <= {
            'propext', 'Classical.choice', 'Quot.sound'}
    audits += len(reports)
    guards += len(re.findall(r'^#guard\b', source.read_text(), re.M))
assert audits == state['audits'] == 17
assert guards == state['evaluated_controls'] == 33
print('PASS compiler receipt: three sources, 17 permitted audits, 33 evaluated controls')
