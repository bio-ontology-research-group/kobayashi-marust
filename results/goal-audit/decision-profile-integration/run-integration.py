import datetime,hashlib,json,os,subprocess
from pathlib import Path
repo=Path('/mnt/data1/leechuck/km-work/wt/goal-finite-enumeration');lean=repo/'lean'
work=repo/'.work/decision-profile-integration';work.mkdir(exist_ok=True)
build=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build')
roots=['ContextCalculus','KMOWLGeneralQueryPublication','AuditProjectAxioms']
def sources():
 todo=list(roots);seen={}
 while todo:
  name=todo.pop();rel='lean/'+name.replace('.','/')+'.lean';p=repo/rel
  if rel in seen or not p.is_file():continue
  raw=p.read_bytes();seen[rel]=hashlib.sha256(raw).hexdigest()
  for line in raw.decode().splitlines():
   if line.startswith('import '):todo.extend(line.split('--',1)[0].split()[1:])
 for rel in ['lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain','lean/run-routing-certification-gate.sh']:
  seen[rel]=hashlib.sha256((repo/rel).read_bytes()).hexdigest()
 return seen
state=dict(source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip(),started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sources=sources(),status='running')
status=work/'build-status.json';status.write_text(json.dumps(state,indent=2)+'\n')
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2',TMPDIR=str(repo/'.work/tmp'))
prefix=['bwrap','--ro-bind','/','/','--bind',str(repo),str(repo),'--bind',str(build),str(build),'--dev-bind','/dev','/dev','--proc','/proc','--bind','/mnt/data2/leechuck/km-work/goal-mathlib-native-overlay/Computability','/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages/mathlib/.lake/build/ir/Mathlib/Computability','--bind','/mnt/data2/leechuck/km-work/goal-mathlib-native-overlay/List','/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages/mathlib/.lake/build/ir/Mathlib/Data/List','--chdir',str(lean),'taskset','-c','2','lake','build']
state['stages']=[]
def stage(name,command,cwd=None,timeout=None):
 row=dict(name=name,status='running',started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());state['stages'].append(row);status.write_text(json.dumps(state,indent=2)+'\n')
 with (work/(name+'.log')).open('w') as log:
  try:r=subprocess.run(command,cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=timeout);code=r.returncode
  except subprocess.TimeoutExpired:code=124
 row.update(status='passed' if code==0 else 'failed',exit_code=code,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());status.write_text(json.dumps(state,indent=2)+'\n');print(name,row['status'],flush=True)
 return code
code=stage('root-and-query-native-build',prefix+['ContextCalculus','km-owl-general-query-publication'])
if code == 0:
 code=stage('project-axiom-audit',prefix[:-1]+['env','lean','-j1','-s65536','AuditProjectAxioms.lean'])
state.update(exit_code=code,status='passed' if code==0 else 'failed',sources_unchanged=sources()==state['sources'],finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
status.write_text(json.dumps(state,indent=2)+'\n');print({k:v for k,v in state.items() if k!='sources'},flush=True)
raise SystemExit(code if state['sources_unchanged'] else 1)
