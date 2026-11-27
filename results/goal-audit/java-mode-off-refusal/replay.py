from pathlib import Path
import subprocess,os,resource,json,hashlib
out=Path('/mnt/data2/leechuck/km-work/java-random-diagnostic');source=out/'current-frozen-debug/0.capture.ofn'
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2');env.pop('KM_CLASSIFICATION_CHECK',None);env.pop('KM_FINITE_COVER_CHECK',None)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{5})
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
rows=[]
for label,binary in [('current-frozen-debug',Path('/mnt/data2/leechuck/km-work/strict-java-native-snapshot/km')),('preexisting-optimized-baseline',out/'km-baseline-optimized')]:
 cmd=[str(binary),'classify','--lines','--lenient','--unknown-datatypes=free','--format','functional',str(source)];before=sha(binary)
 with (out/(label+'-exact-replay.log')).open('w') as f:p=subprocess.run(cmd,env=env,preexec_fn=limits,stdout=f,stderr=subprocess.STDOUT,timeout=90)
 rows.append({'label':label,'command':cmd,'exit':p.returncode,'source_sha256':sha(source),'binary_sha256_before':before,'binary_sha256_after':sha(binary)})
 print(label,p.returncode,flush=True)
 (out/'replay-status.json').write_text(json.dumps(rows,indent=2)+'\n')
