#!/usr/bin/env python3
"""Verify the frozen CFG reduction sources and direct-compile audit logs."""
from pathlib import Path
import argparse, hashlib, json, re
parser=argparse.ArgumentParser()
parser.add_argument('--artifacts', action='store_true', help='also verify external private-cache .olean files')
args=parser.parse_args()
root=Path(__file__).resolve().parents[3]
receipt=json.loads(Path(__file__).with_name('receipt.json').read_text())
def check(path, expected):
    actual=hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f'Hash mismatch: {path}')
count=0
for module in receipt['modules']:
    check(root/module['source'],module['sha256'])
    log=root/module['log'];check(log,module['log_sha256'])
    text=log.read_text()
    if 'error:' in text or 'error(' in text or 'sorryAx' in text:
        raise SystemExit(f'Invalid compiler audit: {log}')
    audits=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
    if [name for name,_ in audits] != module['audits']:
        raise SystemExit(f'Audit declaration mismatch: {log}')
    for name,axioms in audits:
        if not set(x.strip() for x in axioms.split(',')) <= set(receipt['permitted_axioms']):
            raise SystemExit(f'Unexpected axiom: {name}')
    count += len(audits)
    if args.artifacts:
        check(Path(module['olean']),module['olean_sha256'])
check(root/receipt['report']['path'],receipt['report']['sha256'])
if count != receipt['audit_count']:
    raise SystemExit('Audit count mismatch')
tests=(root/'lean/ContextCalculus/SROIQ/CFGReductionTests.lean').read_text()
if len(re.findall(r'^#guard ',tests,re.M)) != receipt['evaluated_controls']:
    raise SystemExit('Control count mismatch')
print(f"PASS: {len(receipt['modules'])} sources, {count} standard-axiom audits, {receipt['evaluated_controls']} compiled controls")
print('Direct compilation evidence; production integration and internal undecidability formalization are not claimed.')
