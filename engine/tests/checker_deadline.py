#!/usr/bin/env python3
"""Whole-call checker deadline, including descendants, pipes and startup retries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--km', type=Path, required=True)
    ap.add_argument('--workdir', type=Path, required=True)
    ap.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    a = ap.parse_args()
    km, work = a.km.resolve(strict=True), a.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source, query = 'Ontology()\n', 'Ontology(ClassAssertion(owl:Thing <urn:a>))\n'
    (work/'source.ofn').write_text(source); (work/'query.ofn').write_text(query)
    env = {k:v for k,v in os.environ.items() if not k.startswith('KM_')}
    env.update(TMPDIR=str(work), LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    before = sha(km)
    tests = []

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (3*1024**3,3*1024**3))
        resource.setrlimit(resource.RLIMIT_CORE, (0,0))
        os.sched_setaffinity(0, {a.cpu})

    def gone(pid):
        try:
            return Path(f'/proc/{pid}/stat').read_text().rsplit(')',1)[1].split()[0] in ['Z','X']
        except (FileNotFoundError, ProcessLookupError):
            return True

    for name, mode, budget, code in [
        ('live-wrapper-descendant','waiting','0.1',124),
        ('early-success-wrapper-descendant','early','0.1',124),
        ('detached-descendant-pipe','detached','0.1',124),
        ('startup-retry-budget','startup','0.05',124),
        ('ordinary-success','ordinary','1',0),
        ('child-completes-before-deadline','short','1',0),
    ]:
        child_file, wrapper = work/(name+'.pid'), work/(name+'.py')
        child_file.unlink(missing_ok=True)
        code_text = f'''#!{sys.executable}
import json,os,resource,signal,subprocess,sys,time
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
mode={mode!r}
if mode=='startup':
    print('failed to create thread',file=sys.stderr,flush=True)
    os.kill(os.getpid(),signal.SIGABRT)
if mode in ['waiting','early','detached','short']:
    child=subprocess.Popen(['/bin/sleep','0.02' if mode=='short' else '30'],start_new_session=mode=='detached')
    with open({str(child_file)!r},'w') as f: f.write(str(child.pid))
    if mode=='waiting':time.sleep(30)
    if mode=='short':child.wait()
p=json.load(open(sys.argv[3]))
p['format']='owl-typed-query-publication-v1';p['accepted']=True
print(json.dumps(p))
'''
        wrapper.write_text(code_text); wrapper.chmod(0o755)
        cmd=[str(km),'check-query',str(work/'source.ofn'),str(work/'query.ofn'),'--answer','true']
        row=dict(name=name,command=cmd,budget_seconds=float(budget),expected_exit=code)
        start=time.monotonic()
        try:
            p=subprocess.run(cmd,capture_output=True,text=True,env={**env,'KM_QUERY_CHECKER':str(wrapper),
                'KM_QUERY_CHECK_BUDGET_S':budget},preexec_fn=limits,timeout=3)
            elapsed=time.monotonic()-start
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr,seconds=elapsed)
            assert p.returncode==code, p.stderr
            assert elapsed < 1.5, f'call exceeded bounded test allowance: {elapsed}'
            if code:assert not p.stdout.strip(), 'timeout published an answer'
            else:assert json.loads(p.stdout)==dict(format='owl-typed-query-publication-v1',accepted=True,
                source=source,query=query,answer=True)
            if mode in ['waiting','early']:
                pid=int(child_file.read_text())
                end=time.monotonic()+0.5
                while not gone(pid) and time.monotonic()<end:time.sleep(0.005)
                row['descendant_terminated']=gone(pid)
                assert row['descendant_terminated'], f'descendant survived: {pid}'
            row['ok']=True
        except (AssertionError,ValueError,subprocess.TimeoutExpired) as error:
            row.update(ok=False,error=str(error),seconds=time.monotonic()-start)
        finally:
            if child_file.exists():
                # Detached children are outside the checker's owned group;
                # they must not delay collection, and this test owns cleanup.
                pid=int(child_file.read_text())
                if not gone(pid):
                    try:os.kill(pid,signal.SIGKILL)
                    except ProcessLookupError:pass
        tests.append(row)
        (work/'results.json').write_text(json.dumps(dict(binary=str(km),binary_sha256=before,
            binary_after_sha256=sha(km),tests=tests),indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    return 0 if all(row['ok'] for row in tests) and before==sha(km) else 1

if __name__=='__main__':
    raise SystemExit(main())
