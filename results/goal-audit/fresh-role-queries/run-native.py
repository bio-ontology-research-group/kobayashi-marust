import hashlib,json,os,resource,subprocess,time
from pathlib import Path
work=Path('/mnt/data2/leechuck/km-work/fresh-role-native');work.mkdir(exist_ok=True);(work/'tmp').mkdir(exist_ok=True)
km=Path('/mnt/data2/leechuck/km-work/strict-serialized-api-native/bin/km')
checker=Path('/mnt/data2/leechuck/km-work/value-length-lean-native/bin/km-owl-general-query-publication')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
state=dict(binary_sha256={str(p):sha(p) for p in [km,checker]},tests=[])
env={k:v for k,v in os.environ.items() if not k.startswith('KM_')};env.update(KM_QUERY_CHECKER=str(checker),KM_QUERY_CHECK_BUDGET_S='30',TMPDIR=str(work/'tmp'),LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3));os.sched_setaffinity(0,{3})
def doc(body):return 'Prefix(:=<urn:query-reductions:>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n'+body+'\n)\n'
def value(r):
 if r=='owl:topObjectProperty':return 'owl:Thing'
 if r=='owl:bottomObjectProperty':return 'owl:Nothing'
 return 'ObjectHasValue('+r+' :freshB)'
def query(r,s):return 'ClassAssertion(ObjectUnionOf(ObjectComplementOf('+value(r)+') '+value(s)+') :freshA)'
cases=[('inclusion-true','SubObjectPropertyOf(:r :s)',query(':r',':s'),True),('inclusion-absent','',query(':r',':s'),False),('reverse-absent','SubObjectPropertyOf(:r :s)',query(':s',':r'),False),('inverse-true','InverseObjectProperties(:r :s)',query('ObjectInverseOf(:r)',':s'),True),('reflexive-inclusion','',query(':r',':r'),True),('into-top','',query(':r','owl:topObjectProperty'),True),('from-bottom','',query('owl:bottomObjectProperty',':r'),True),('from-top-absent','',query('owl:topObjectProperty',':r'),False),('into-bottom-absent','',query(':r','owl:bottomObjectProperty'),False),('top-into-bottom','',query('owl:topObjectProperty','owl:bottomObjectProperty'),False),('bottom-into-top','',query('owl:bottomObjectProperty','owl:topObjectProperty'),True),('empty-role','SubClassOf(ObjectSomeValuesFrom(:r owl:Thing) owl:Nothing)',query(':r','owl:bottomObjectProperty'),True),('inconsistent','SubClassOf(owl:Thing owl:Nothing)',query(':r',':s'),True)]
for name,body,query,answer in cases:
 source_text,query_text=doc(body),doc(query);sp=work/(name+'.ofn');qp=work/(name+'.query.ofn');sp.write_text(source_text);qp.write_text(query_text)
 start=time.monotonic();expected_code=0;row=dict(name=name,source=source_text,query=query_text,expected=answer,expected_code=expected_code)
 try:
  p=subprocess.run([str(km),'check-query',str(sp),str(qp),'--answer',str(answer).lower()],env=env,preexec_fn=limits,capture_output=True,text=True,timeout=40)
  row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
  assert p.returncode==expected_code,p.stderr[-500:]
  if expected_code:assert not p.stdout.strip() and 'outside the admitted' in p.stderr
  else:assert json.loads(p.stdout)==dict(format='owl-typed-query-publication-v1',accepted=True,source=source_text,query=query_text,answer=answer)
  row['ok']=True
 except (subprocess.TimeoutExpired,AssertionError,ValueError) as e:row.update(ok=False,error=str(e))
 row['seconds']=time.monotonic()-start;state['tests'].append(row);(work/'results.json').write_text(json.dumps(state,indent=2)+'\n');print(name,row['ok'],flush=True)
state['binaries_unchanged']=all(sha(Path(p))==h for p,h in state['binary_sha256'].items());(work/'results.json').write_text(json.dumps(state,indent=2)+'\n')
raise SystemExit(0 if state['binaries_unchanged'] and all(x['ok'] for x in state['tests']) else 1)
