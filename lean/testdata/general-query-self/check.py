#!/usr/bin/env python3
"""Original-source Self query controls, including UNSAT counterexamples."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time
LEAN=Path(__file__).resolve().parents[2]
def doc(body):return 'Prefix(:=<urn:self:>)\nOntology('+body+')\n'
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path,default=LEAN/'.lake/build/bin/km-owl-general-query-publication')
    ap.add_argument('--workdir',type=Path,default=LEAN.parent/'.work/general-query-self-native')
    ap.add_argument('--cpu',type=int,default=min(os.sched_getaffinity(0)))
    a=ap.parse_args();binary=a.binary.resolve(strict=True);work=a.workdir.resolve();work.mkdir(parents=True,exist_ok=True)
    sha=hashlib.sha256(binary.read_bytes()).hexdigest();tests=[]
    env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_STACK_SIZE_KB='65536')
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{a.cpu})
    def run(name,source,query,answer,code=0):
        s,q=doc(source),doc(query)
        paths=[work/(name+'.source.ofn'),work/(name+'.query.ofn'),work/(name+'.candidate.json')]
        for p,text in zip(paths,[s,q,json.dumps({'format':'km-typed-query-answer-v1','source':s,'query':q,'answer':answer})]):p.write_text(text)
        row={'name':name,'expected_exit':code};started=time.monotonic()
        try:
            p=subprocess.run([str(binary),*map(str,paths)],capture_output=True,text=True,env=env,preexec_fn=limits,timeout=45)
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
            assert p.returncode==code,f'exit {p.returncode} != {code}: {p.stderr[:250]}'
            if code==0:assert json.loads(p.stdout)=={'format':'owl-typed-query-publication-v1','accepted':True,'source':s,'query':q,'answer':answer}
            else:assert not p.stdout.strip(),'failure published an answer'
            row['ok']=True
        except (subprocess.TimeoutExpired,AssertionError,ValueError) as e:row.update(ok=False,error=str(e))
        row['seconds']=round(time.monotonic()-started,3);tests.append(row)
        (work/'results.json').write_text(json.dumps({'binary':str(binary),'binary_sha256':sha,'address_space_bytes':3*1024**3,'timeout_seconds':45,'tests':tests},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    loop='ObjectPropertyAssertion(:r :a :a)';selfq='ClassAssertion(ObjectHasSelf(:r) :a)'
    run('asserted-loop-self',loop,selfq,True)
    run('asserted-loop-forged-negative',loop,selfq,False,1)
    run('unasserted-self','',selfq,False)
    run('unasserted-self-forged-positive','',selfq,True,1)
    run('asserted-self',selfq,selfq,True)
    run('negative-self','ClassAssertion(ObjectComplementOf(ObjectHasSelf(:r)) :a)',selfq,False)
    run('inverse-self',loop,'ClassAssertion(ObjectHasSelf(ObjectInverseOf(:r)) :a)',True)
    run('anonymous-loop-self','ObjectPropertyAssertion(:r _:x _:x)','ClassAssertion(ObjectHasSelf(:r) _:x)',True)
    run('typed-individual-distinction','ObjectPropertyAssertion(:r _:x _:x)','ClassAssertion(ObjectHasSelf(:r) <_:x>)',False)
    passed=sum(t['ok'] for t in tests);print(f'{passed}/{len(tests)} passed; evidence {work/"results.json"}')
    return 0 if passed==len(tests) else 1
if __name__=='__main__':raise SystemExit(main())
