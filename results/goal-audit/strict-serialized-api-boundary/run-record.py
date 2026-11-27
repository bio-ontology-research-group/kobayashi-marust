import os,subprocess,json,time
from pathlib import Path
root=Path.cwd();work=root/'.work/strict-serialized-api';target=Path('/mnt/data2/leechuck/km-work/goal-finite-enumeration-rust-target')
env=dict(os.environ,TMPDIR=str(work/'tmp'),CARGO_TARGET_DIR=str(target),CARGO_BUILD_JOBS='1',CARGO_PROFILE_TEST_DEBUG='0',CARGO_PROFILE_DEV_DEBUG='0',CARGO_INCREMENTAL='0',MALLOC_ARENA_MAX='2')
steps=[('final-unit',['cargo','test','--manifest-path','engine/Cargo.toml','--lib','strict_serialized_publication','--','--test-threads=1']),('context',['cargo','test','--manifest-path','engine/Cargo.toml','--lib','strict_worker_tests','--','--test-threads=1']),('model-preservation',['cargo','test','--manifest-path','engine/Cargo.toml','--lib','model_export_all_routes_and_inconsistent','--','--test-threads=1']),('session-preservation',['cargo','test','--manifest-path','engine/Cargo.toml','--lib','jsonl_session_publishes_a_transaction_receipt','--','--test-threads=1']),('prior-api',['cargo','test','--manifest-path','engine/Cargo.toml','--lib','strict_publication_api','--','--test-threads=1']),('build',['cargo','build','--manifest-path','engine/Cargo.toml','--bin','km','--bin','elc','--bin','kobayashi-marust','--bin','tableau_cli']),('native',['python3','engine/tests/strict_worker_boundary.py','--km',str(target/'debug/km'),'--checker','/mnt/data2/leechuck/km-work/value-length-lean-native/bin/km-owl-general-publication','--workdir',str(work/'native'),'--cpu','7'])]
records=[]
for name,cmd in steps:
 (work/'status.json').write_text(json.dumps(dict(active=name,results=records),indent=2)+'\n')
 started=time.monotonic()
 with (work/(name+'.log')).open('w') as out:r=subprocess.run(['taskset','-c','7',*cmd],env=env,stdout=out,stderr=subprocess.STDOUT)
 records.append(dict(name=name,exit=r.returncode,seconds=time.monotonic()-started))
 if r.returncode:break
(work/'status.json').write_text(json.dumps(dict(active=None,results=records),indent=2)+'\n')
raise SystemExit(records[-1]['exit'])
