from pathlib import Path
import subprocess,os,shutil,hashlib,json,time
root=Path.cwd();out=Path('/mnt/data2/leechuck/km-work/java-random-diagnostic');out.mkdir(exist_ok=True)
classes=Path('/mnt/data2/leechuck/km-work/strict-reasoner-java-classes');cp=str(classes)+':'+(classes/'classpath.txt').read_text()
p=subprocess.run(['javac','-proc:none','--release','11','-cp',cp,'-d',str(out),str(root/'.work/java-random-diagnostic/RandomCaseProbe.java')]);assert p.returncode==0
cp=str(out)+':'+cp
source=Path('/mnt/data2/leechuck/km-work/goal-five-gates-current/target/release/km');dest=out/'km-baseline-optimized'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
h=sha(source)
if not dest.exists():shutil.copyfile(source,dest);dest.chmod(0o555)
assert h==sha(dest)==sha(source)
records=[]
for label,binary in [('current-frozen-debug',Path('/mnt/data2/leechuck/km-work/strict-java-native-snapshot/km')),('preexisting-optimized-baseline',dest)]:
 d=out/label;d.mkdir(exist_ok=True);wrapper=d/'km-wrapper.py'
 wrapper.write_text('#!/usr/bin/env python3\nimport os,sys,pathlib,shutil,resource\nroot=pathlib.Path(__file__).parent\nresource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))\nos.sched_setaffinity(0,{5})\nos.environ.update(LEAN_NUM_THREADS="1",LEAN_STACK_SIZE_KB="65536",MALLOC_ARENA_MAX="2")\nfor arg in sys.argv[1:]:\n p=pathlib.Path(arg)\n if arg.endswith(".ofn") and p.is_file():shutil.copyfile(p,root/(str(len(list(root.glob("request-*.ofn"))))+".capture.ofn"))\nos.execv('+repr(str(binary))+',[str('+repr(str(binary))+')]+sys.argv[1:])\n')
 wrapper.chmod(0o555)
 env=dict(os.environ);env.pop('KM_CLASSIFICATION_CHECK',None);env.pop('KM_FINITE_COVER_CHECK',None)
 cmd=['java','-Xmx1g','-Djava.io.tmpdir='+str(out),'-Dkm.bin='+str(wrapper),'-cp',cp,'org.bioontology.kobayashimarust.protege.RandomCaseProbe','2',str(d)]
 start=time.time();before=sha(binary)
 with (d/'probe.log').open('w') as f:p=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=180)
 records.append({'label':label,'binary':str(binary),'sha256_before':before,'sha256_after':sha(binary),'command':cmd,'exit':p.returncode,'seconds':time.time()-start})
 print(label,p.returncode,flush=True)
 (out/'status.json').write_text(json.dumps(records,indent=2)+'\n')
