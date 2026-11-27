#!/usr/bin/env python3
import gzip,hashlib,json,tarfile
from pathlib import Path
here=Path(__file__).resolve().parent
r=json.loads((here/'receipt.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
for name,digest in r['evidence'].items():assert sha((here/name).read_bytes())==digest,name
with tarfile.open(here/'sources.tar.gz') as t:
    assert set(t.getnames())==set(r['sources'])
    for name,digest in r['sources'].items():assert sha(t.extractfile(name).read())==digest,name
log=gzip.decompress((here/'tests.log.gz').read_bytes()).decode()
assert '4 passed; 0 failed' in log
for name in ['mode_off_preserves_explanation','refuses_explanations_before_input',
             'mode_off_preserves_realization','refuses_every_extended_family_before_input']:
    assert 'strict_publication_api_'+name+' ... ok' in log
assert r['refusal_calls']==26 and r['mode_off_calls']==2
print('PASS: 4 direct API tests, covering 26 strict refusals and 2 mode-off results')
