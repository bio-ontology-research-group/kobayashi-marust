#!/usr/bin/env python3
from pathlib import Path
import json,hashlib
base=Path(__file__).resolve().parent;r=json.loads((base/'receipt.json').read_text())
for f in r['files']:assert hashlib.sha256((base/f['path']).read_bytes()).hexdigest()==f['sha256'],f['path']
rows=json.loads((base/'exact-replay-status.json').read_text());assert len(rows)==2
source=hashlib.sha256((base/'inverse-probe-reduction.ofn').read_bytes()).hexdigest()
for r in rows:
 assert r['exit']==3 and r['source_sha256']==source
 assert r['binary_sha256_before']==r['binary_sha256_after']
assert (base/'debug-exact-replay.log').read_bytes()==(base/'baseline-exact-replay.log').read_bytes()
print('PASS: identical captured source, stable binary hashes, same exit3 refusal under debug and comparison-only optimized baseline')
