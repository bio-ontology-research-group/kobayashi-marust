import os, resource, subprocess, sys, time
B='/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/bin'
env={k:v for k,v in os.environ.items() if not k.startswith('KM_')}
env.update(KM_HT_DDB='1',KM_HT_NATIVE_FULL='1',KM_CACHE_CONFORMANCE='1',KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE='1',KM_FAST_IRI_GRAMMAR='1',KM_JSON_GRAPH_EDGES='1')
for o in sys.argv[1:]:
    f=f'/ibex/project/c2014/hohndor/km/corpus/pool_sample/files/{o}.owl'
    for rep in (1,2,3):
        for k in ('km-1.9.0','km-1.9.0-fix'):
            pid=os.fork()
            if pid==0:
                fd=os.open('/dev/null',os.O_WRONLY); os.dup2(fd,1); os.dup2(fd,2)
                os.execve(f'{B}/{k}/km',[f'{B}/{k}/km','classify',f],env)
            t=time.time(); _,st,ru=os.wait4(pid,0)
            print(o,k,rep,'%.0f MiB'%(ru.ru_maxrss/1024),'%.2f s'%(time.time()-t),st,flush=True)
