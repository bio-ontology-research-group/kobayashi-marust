#!/usr/bin/env python3
"""Validate this historical FAILURE receipt; success does not mean tests passed."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--commit',help='Additionally compare all source bytes with this Git snapshot.')
a=ap.parse_args()
r=json.loads((here/'receipt.json').read_text())
digest=lambda b:hashlib.sha256(b).hexdigest()
for path,sha in r['evidence'].items():assert digest((here/path).read_bytes())==sha,path
with tarfile.open(here/'source.tar.gz') as archive:
    assert set(archive.getnames())==set(r['sources'])
    for path,sha in r['sources'].items():
        assert digest(archive.extractfile(path).read())==sha,path
        if a.commit:
            raw=subprocess.check_output(['git','show',a.commit+':'+path],cwd=here.parents[2])
            assert digest(raw)==sha,path
s=json.loads((here/'status.json').read_text())
assert s['sources_unchanged'] and s['binaries_unchanged'] and s['finished_utc']
assert len(s['steps'])==13
assert [x['step'] for x in s['steps'] if x['status']!='passed']==['string-lengths','refined-strings']
for name,n,failures in [('string-lengths',28,{'range-positive.ofn','min-tail.ofn'}),
                       ('refined-strings',15,{'unsupported-length.ofn'})]:
    rows=[json.loads(line) for line in (here/'logs'/(name+'.log')).read_text().splitlines()]
    tests=[row for row in rows if 'file' in row]
    assert len(tests)==n and {row['file'] for row in tests if not row['pass']}==failures
    assert all('timed out after 30 seconds' in row['error'] for row in tests if not row['pass'])
    assert rows[0]['sha256']==r['binary_sha256']['km-owl-reference'] and rows[-1]['binary_unchanged']
audit=(here/'logs/project-axioms.log').read_text()
match=re.search(r'PROJECT_AXIOM_AUDIT checked=(\d+) allowed=\[([^]]*)\]',audit)
assert match and int(match[1])==r['project_declarations']==69911
assert set(x.strip() for x in match[2].split(','))=={'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in audit
build=gzip.decompress((here/'logs/general-ranked-length-integrated-rebuild.log.gz').read_bytes()).decode()
assert 'Build completed successfully (12657 jobs).' in build and 'sorryAx' not in build
render=json.loads((here/'rendering-results.json').read_text())
assert len(render['tests'])==60 and all(row['ok'] for row in render['tests'])
render_hashes={Path(path).name:sha for path,sha in render['binary_sha256'].items()}
assert render_hashes['km']==r['binary_sha256']['km']
assert render_hashes['km-owl-general-publication']==r['binary_sha256']['km-owl-general-publication']
assert json.loads((here/'legacy-string-length-probe.json').read_text())['exit_code']==124
print(f'PASS receipt integrity: {len(r["sources"])} archived sources, 69911 audited declarations; runtime validation FAILED as recorded')
