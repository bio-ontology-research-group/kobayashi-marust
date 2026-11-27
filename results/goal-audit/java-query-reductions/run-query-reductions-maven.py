from pathlib import Path
import shutil,subprocess,os,json,hashlib,time
root=Path.cwd();base=Path('/mnt/data2/leechuck/km-work/java-query-reductions-maven');base.mkdir(exist_ok=True)
for name in ['examples','engine']:
 dest=base/name
 if not dest.exists():dest.symlink_to(root/name,target_is_directory=True)
mvn='/mnt/data2/leechuck/km-work/tools/apache-maven-3.10.2/bin/mvn'
snapshot=Path('/mnt/data2/leechuck/km-work/strict-java-native-snapshot');records=[]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
binaries={str(snapshot/n):sha(snapshot/n) for n in ['km','km-bounded','km-owl-general-publication','km-owl-general-query-publication']}
env=dict(os.environ,KM_CLASSIFICATION_CHECK='1',KM_QUERY_CHECKER=str(snapshot/'km-owl-general-query-publication'),KM_CLASSIFICATION_CHECKER=str(snapshot/'km-owl-general-publication'),KM_QUERY_CHECK_BUDGET_S='60',KM_CLASSIFICATION_CHECK_BUDGET_S='60',KM_TIMEOUT_SECONDS='90')
env.pop('KM_FINITE_COVER_CHECK',None);env['MAVEN_OPTS']='-Xmx1g -Djava.io.tmpdir='+str(base)
sources={str(p.relative_to(root/'protege')):sha(p) for p in (root/'protege').rglob('*') if p.is_file()}
for profile in ['protege5','protege6']:
 dest=base/profile
 assert not dest.exists()
 shutil.copytree(root/'protege',dest)
 common=[mvn,'-B','-o','-Dkm.bin='+str(snapshot/'km-bounded'),'-Djava.io.tmpdir='+str(base),'-DargLine=-Xmx1g -Djava.io.tmpdir='+str(base)]
 if profile=='protege6':common+=['-Pprotege6']
 for label,extra,childenv in [
  ('strict',['-Dkm.checked.query.native=true','-Dkm.strict.boundary=true','-Dtest=StrictReasonerBoundaryTest,StrictReasonerNativeTest,StrictQueryReductionNativeTest,CheckedQueryTest,CheckedQueryNativeTest,CandidateProcessOwnershipTest,RetainedFunctionalSyntaxTest'],env),
  ('finite-only',['-Dkm.finite.cover.boundary=true','-Dtest=FiniteCoverJavaBoundaryTest'],dict(env,KM_FINITE_COVER_CHECK='1',KM_CLASSIFICATION_CHECK='0')),
  ('both-flags',['-Dkm.finite.cover.boundary=true','-Dtest=FiniteCoverJavaBoundaryTest'],dict(env,KM_FINITE_COVER_CHECK='1'))]:
  cmd=common+extra+['verify'];begin=time.time()
  with (root/'.work'/('query-reductions-maven-'+profile+'-'+label+'.log')).open('w') as log:
   p=subprocess.run(cmd,cwd=dest,env=childenv,stdout=log,stderr=subprocess.STDOUT,timeout=900)
  records.append({'profile':profile,'suite':label,'command':cmd,'cwd':str(dest),'exit':p.returncode,'seconds':time.time()-begin})
  after={p:sha(Path(p)) for p in binaries};assert after==binaries
  (root/'.work/query-reductions-maven-status.json').write_text(json.dumps({'sources':sources,'runs':records,'binary_hashes_before':binaries,'binary_hashes_after':after},indent=2)+'\n')
  print(profile,label,p.returncode,flush=True)
