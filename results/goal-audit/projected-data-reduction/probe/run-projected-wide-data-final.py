from pathlib import Path
import subprocess,os,resource,json,time,hashlib
w=Path(__file__).resolve().parent;binary=w/'native/ProjectedQueryProbe';records=[]
def limits():resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{7})
for name,answer in [('wide-data-true',True),('wide-data-false',False)]:
 start=time.monotonic()
 try:
  p=subprocess.run([str(binary),str(w/'wide-data-source.ofn'),str(w/(name+'.ofn'))],capture_output=True,text=True,timeout=45,preexec_fn=limits,env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2'))
  row=dict(name=name,answer=answer,exit=p.returncode,stdout=p.stdout,stderr=p.stderr,ok=p.returncode==0 and ('answer='+str(answer).lower()+' ') in p.stdout)
 except subprocess.TimeoutExpired as e:row=dict(name=name,answer=answer,timeout=True,stdout=(e.stdout or b'').decode(),ok=False)
 row['seconds']=time.monotonic()-start;records.append(row)
 (w/'projected-wide-data-final.json').write_text(json.dumps(dict(binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),tests=records),indent=2)+'\n');print(name,row.get('exit','timeout'),row['ok'],round(row['seconds'],3),flush=True)
