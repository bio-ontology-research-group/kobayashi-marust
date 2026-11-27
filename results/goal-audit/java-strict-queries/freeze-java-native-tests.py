from pathlib import Path
import os,subprocess,hashlib,json,shutil
out=Path('/mnt/data2/leechuck/km-work/strict-reasoner-java-classes');cp=str(out)+':'+(out/'classpath.txt').read_text()
snapshot=Path('/mnt/data2/leechuck/km-work/strict-java-native-snapshot');snapshot.mkdir(exist_ok=True)
paths={'km':Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-rust-target/debug/km'),'km-owl-general-query-publication':Path('/mnt/data2/leechuck/km-work/nominal-fact-integrated-native/bin/km-owl-general-query-publication'),'km-owl-general-publication':Path('/mnt/data2/leechuck/km-work/nominal-fact-integrated-native/bin/km-owl-general-publication')}
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
records=[]
for name,source in paths.items():
 dest=snapshot/name
 assert not dest.exists(),str(dest)
 before=sha(source);shutil.copyfile(source,dest);dest.chmod(0o555)
 assert before==sha(source)==sha(dest),'Source changed during copy'
 records.append({'path':str(dest),'sha256_before':before,'copied_from':str(source)})
wrapper=snapshot/'km-bounded';wrapper.write_text('#!/bin/bash\nulimit -v 3145728\nexport LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536 MALLOC_ARENA_MAX=2\nexec taskset -c 5 '+str(snapshot/'km')+' "$@"\n');wrapper.chmod(0o555)
env=dict(os.environ,KM_CLASSIFICATION_CHECK='1',KM_QUERY_CHECKER=str(snapshot/'km-owl-general-query-publication'),KM_CLASSIFICATION_CHECKER=str(snapshot/'km-owl-general-publication'),KM_QUERY_CHECK_BUDGET_S='60',KM_CLASSIFICATION_CHECK_BUDGET_S='60',KM_TIMEOUT_SECONDS='90')
cmd=['java','-Xmx1g','-Djava.io.tmpdir='+str(out),'-Dkm.bin='+str(wrapper),'-Dkm.checked.query.native=true','-cp',cp,'org.junit.runner.JUnitCore','org.bioontology.kobayashimarust.protege.StrictReasonerNativeTest','org.bioontology.kobayashimarust.protege.CheckedQueryNativeTest']
with open('.work/strict-java-native-frozen-tests.log','w') as f:p=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600)
for record in records:
 record['sha256_after']=sha(Path(record['path']));assert record['sha256_after']==record['sha256_before']
Path('.work/strict-java-native-frozen-hashes.json').write_text(json.dumps({'exit':p.returncode,'binaries':records,'command':cmd,'environment':{k:env[k] for k in ['KM_CLASSIFICATION_CHECK','KM_QUERY_CHECKER','KM_CLASSIFICATION_CHECKER','KM_QUERY_CHECK_BUDGET_S','KM_CLASSIFICATION_CHECK_BUDGET_S','KM_TIMEOUT_SECONDS']},'wrapper':{'path':str(wrapper),'sha256':sha(wrapper)}},indent=2)+'\n')
print('Frozen native suite',p.returncode)
raise SystemExit(p.returncode)
