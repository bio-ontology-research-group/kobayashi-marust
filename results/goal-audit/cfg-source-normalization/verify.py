#!/usr/bin/env python3
"""Check the frozen universal source-normalization proof evidence."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess
parser=argparse.ArgumentParser()
parser.add_argument('--artifacts', action='store_true', help='verify external private .olean artifacts')
parser.add_argument('--dependencies', action='store_true', help='require captured project import sources to remain current')
args=parser.parse_args()
root=Path(__file__).resolve().parents[3]
receipt=json.loads(Path(__file__).with_name('receipt.json').read_text())
def check(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f'Hash mismatch: {path}')
def check_record(record):
    check(root/record['path'],record['sha256'])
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
        if not set(x.strip() for x in axioms.split(',') if x.strip()) <= set(receipt['permitted_axioms']):
            raise SystemExit(f'Unexpected axiom: {name}')
    count += len(audits)
    if args.artifacts:
        check(Path(module['olean']),module['olean_sha256'])
for key in ['report','compiler_helper','prior_reduction_receipt']:
    check_record(receipt[key])
for item in receipt['configuration']:
    check_record(item)
if receipt.get('source_commit'):
    for item in receipt['project_import_sources']:
        raw=subprocess.check_output(['git','show',receipt['source_commit']+':'+item['path']],cwd=root)
        if hashlib.sha256(raw).hexdigest()!=item['sha256']:
            raise SystemExit('Historical dependency mismatch: '+item['path'])
if args.dependencies:
    for item in receipt['project_import_sources']:
        check_record(item)
if count != receipt['audit_count'] or count != 17:
    raise SystemExit('Audit count mismatch')
print(f"PASS: {len(receipt['modules'])} proof sources and {count} standard-axiom audits")
if args.dependencies:
    print(f"PASS: {len(receipt['project_import_sources'])} captured project import sources remain current")
print('Universal Lean AST normalization only; text/Rust refinement and release gates are not claimed.')
