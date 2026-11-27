from pathlib import Path
import subprocess,resource,os,time,hashlib,json
root=Path.cwd();p=root/'.work/finite-pattern-reading-native/FinitePatternReadingRuntime'
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{3})
h=hashlib.sha256(p.read_bytes()).hexdigest();start=time.monotonic()
try:
 r=subprocess.run([str(p)],text=True,capture_output=True,preexec_fn=limit,timeout=45,env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2'))
 d=dict(exit_code=r.returncode,stdout=r.stdout,stderr=r.stderr)
except subprocess.TimeoutExpired as e:d=dict(exit_code=124,stdout=(e.stdout or b'').decode(),stderr=(e.stderr or b'').decode())
d.update(binary=str(p),sha256=h,binary_unchanged=hashlib.sha256(p.read_bytes()).hexdigest()==h,seconds=time.monotonic()-start,max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,address_limit_bytes=3*1024**3,timeout_seconds=45,cpu=3)
(root/'.work/finite-pattern-reading-native.json').write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d,indent=2))
raise SystemExit(d['exit_code'])
