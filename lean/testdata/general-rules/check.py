#!/usr/bin/env python3
"""Bounded native rules/key/query-domain preservation controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

LEAN=Path(__file__).resolve().parents[2]
CASES=['empty-consistent','empty-fresh-type','empty-anonymous-type','empty-top','empty-bottom',
       'named-rule-type','fresh-not-in-rule-domain','anonymous-not-in-rule-domain',
       'helper-capture-control','helper-capture-avoided','fresh-self-role',
       'object-key-equality','object-key-fresh-outside-domain','data-key-refused']
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path,default=LEAN/'.lake/build/bin/km-general-rule-query-tests')
    ap.add_argument('--workdir',type=Path,default=LEAN.parent/'.work/general-rule-native-tests')
    ap.add_argument('--cpu',type=int,default=min(os.sched_getaffinity(0)))
    a=ap.parse_args(); binary=a.binary.resolve(strict=True); work=a.workdir.resolve();work.mkdir(parents=True,exist_ok=True)
    sha=hashlib.sha256(binary.read_bytes()).hexdigest()
    env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_STACK_SIZE_KB='65536')
    tests=[]
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
        os.sched_setaffinity(0,{a.cpu})
    for name in CASES:
        row={'name':name};start=time.monotonic()
        try:
            p=subprocess.run([str(binary),name],capture_output=True,text=True,env=env,preexec_fn=limits,timeout=45)
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
            assert p.returncode==0, f'exit {p.returncode}: {p.stderr[:250]}'
            assert p.stdout.startswith('PASS '+name+': '),p.stdout
            row['ok']=True
        except (subprocess.TimeoutExpired,AssertionError) as e:row.update(ok=False,error=str(e))
        row['seconds']=round(time.monotonic()-start,3);tests.append(row)
        (work/'results.json').write_text(json.dumps({'binary':str(binary),'binary_sha256':sha,
            'address_space_bytes':3*1024**3,'timeout_seconds':45,'tests':tests},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    passed=sum(t['ok'] for t in tests);print(f'{passed}/{len(tests)} passed; evidence {work/"results.json"}')
    return 0 if passed==len(tests) else 1
if __name__=='__main__':raise SystemExit(main())
