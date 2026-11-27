#!/usr/bin/env python3
"""Exercise the bound query command outside the checkout with dev paths hidden.
This stages only two query executables; it is not a complete release bundle.
"""
import datetime, hashlib, json, os, resource, shutil, subprocess, time
from pathlib import Path
repo=Path('/mnt/data1/leechuck/km-work/wt/goal-finite-enumeration')
native=Path('/mnt/data2/leechuck/km-work/query-decision-native')
work=Path('/mnt/data2/leechuck/km-work/query-decision-installed-smoke')
work.mkdir(exist_ok=False)
for part in ['bundle/bin','bundle/libexec','home','tmp','inputs','hold']:(work/part).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
km=work/'bundle/libexec/km';checker=work/'bundle/libexec/km-owl-general-query-publication'
shutil.copy2(native/'km',km);shutil.copy2(native/checker.name,checker)
launcher=work/'bundle/bin/km-query'
launcher.write_text('''#!/bin/sh
set -eu
base=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
export KM_QUERY_CHECKER="$base/libexec/km-owl-general-query-publication"
exec "$base/libexec/km" decide-query "$@"
''');launcher.chmod(0o755)
inputs=work/'inputs';source=inputs/'source.ofn';query=inputs/'query.ofn'
env={'PATH':'/usr/bin:/bin','HOME':str(work/'home'),'TMPDIR':str(work/'tmp'),
     'LEAN_NUM_THREADS':'1','LEAN_STACK_SIZE_KB':'65536','MALLOC_ARENA_MAX':'2',
     'KM_QUERY_CHECK_BUDGET_S':'10'}
hidden=[str(repo),'/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake',
 '/mnt/data2/leechuck/km-work/goal-lean-completeness-cache','/home/leechuck/.elan']
prefix=['bwrap','--die-with-parent','--unshare-pid','--ro-bind','/','/',
 '--bind',str(work),str(work),'--dev-bind','/dev','/dev','--proc','/proc']
for path in hidden:prefix+=['--tmpfs',path]
prefix+=['--chdir',str(work/'home')]
state={'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'query-only installation smoke; not final release bundle or final-source five gates',
 'environment':env,'hidden_development_paths':hidden,'command_prefix':prefix,
 'binaries':{str(km):sha(km),str(checker):sha(checker)},'launcher_sha256':sha(launcher),
 'system_dependencies':{},'tests':[]}
for p in [km,checker]:
 state['system_dependencies'][p.name]=subprocess.check_output(['ldd',str(p)],text=True)
def limits():
 os.sched_setaffinity(0,{8});resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
def save():(work/'results.json').write_text(json.dumps(state,indent=2)+'\n')
def run(name,s,q,answer=None):
 source.write_text(s);query.write_text(q)
 row={'name':name,'source':s,'query':q,'expected_answer':answer,'checker_sha256':sha(checker) if checker.exists() else None}
 start=time.monotonic()
 try:
  r=subprocess.run(prefix+[str(launcher),str(source),str(query)],env=env,preexec_fn=limits,capture_output=True,text=True,timeout=20)
  row.update(exit_code=r.returncode,stdout=r.stdout,stderr=r.stderr)
  if answer is None:assert r.returncode!=0 and not r.stdout.strip(),row
  else:
   assert r.returncode==0,row
   assert json.loads(r.stdout)=={'format':'owl-typed-query-publication-v1','accepted':True,'source':s,'query':q,'answer':answer},row
  row['ok']=True
 except Exception as e:row.update(ok=False,error=str(e))
 row['seconds']=time.monotonic()-start;state['tests'].append(row);save();print(name,row['ok'],flush=True)
s='Ontology(Declaration(Class(<urn:A>)) Declaration(Class(<urn:B>)) SubClassOf(<urn:A> <urn:B>))\n'
run('inclusion-true',s,'Ontology(SubClassOf(<urn:A> <urn:B>))\n',True)
run('inclusion-false',s,'Ontology(SubClassOf(<urn:B> <urn:A>))\n',False)
run('source-rule-domain-preserved','Ontology(Declaration(NamedIndividual(<urn:a>)) DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(<urn:A> Variable(<urn:x>)))))\n','Ontology(ClassAssertion(<urn:A> <urn:fresh>))\n',False)
run('unsupported-refuses',s,'Ontology(TransitiveObjectProperty(<urn:r>))\n')
held=work/'hold'/checker.name;checker.rename(held)
try:run('missing-installed-checker-refuses',s,'Ontology(SubClassOf(<urn:A> <urn:B>))\n')
finally:held.rename(checker)
old=Path('/mnt/data2/leechuck/km-work/value-length-lean-native/bin')/checker.name
state['stale_checker_source']=str(old);state['stale_checker_sha256']=sha(old)
checker.rename(held)
try:
 shutil.copy2(old,checker)
 run('old-candidate-only-checker-refuses',s,'Ontology(SubClassOf(<urn:A> <urn:B>))\n')
finally:
 checker.unlink();held.rename(checker)
run('restored-checker-accepts',s,'Ontology(SubClassOf(<urn:A> <urn:B>))\n',True)
state['binaries_unchanged']=all(sha(Path(p))==h for p,h in state['binaries'].items());save()
raise SystemExit(0 if state['binaries_unchanged'] and all(t['ok'] for t in state['tests']) else 1)
