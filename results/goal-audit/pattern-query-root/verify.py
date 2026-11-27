#!/usr/bin/env python3
"""Verify the integrated proof-root build and whole-project axiom audit."""
import gzip,hashlib,json,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent;root=here.parents[2];r=json.loads((here/'receipt.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
for path,h in r['evidence'].items():assert sha((here/path).read_bytes())==h,path
b=json.loads((here/'build-status.json').read_text());assert b['status']=='passed' and b['sources_unchanged'] and all(x['status']=='passed' for x in b['stages'])
for path,h in b['sources'].items():assert sha(subprocess.check_output(['git','show',r['source_commit']+':'+path],cwd=root))==h,path
assert r['build_target']=='ContextCalculus'
log=gzip.decompress((here/'full-build.log.gz').read_bytes()).decode();assert f'Build completed successfully ({r["build_jobs"]} jobs).' in log and 'sorryAx' not in log and 'error:' not in log
log=gzip.decompress((here/'project-axioms.log.gz').read_bytes()).decode();assert f'PROJECT_AXIOM_AUDIT checked={r["project_declarations"]} allowed=[propext, Quot.sound, Classical.choice]' in log and 'sorryAx' not in log and 'error:' not in log
print(f'PASS: root target, {r["build_jobs"]} build jobs, {r["project_declarations"]} declarations audited; native executables not rebuilt')
