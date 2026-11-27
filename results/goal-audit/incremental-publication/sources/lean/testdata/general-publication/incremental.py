#!/usr/bin/env python3
"""Original-source checking before retained full results and row deltas."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import selectors
import subprocess
import sys
import time

P='urn:checked:'
def source(body): return 'Prefix(:=<'+P+'>) Ontology('+body+')\n'
DECL='Declaration(Class(:A)) Declaration(Class(:B))'
BASE=source(DECL+' SubClassOf(:A :B)')
EMPTY=source(DECL)
REVERSE=source(DECL+' SubClassOf(:B :A)')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--km',type=Path,required=True)
    ap.add_argument('--checker',type=Path,required=True)
    ap.add_argument('--workdir',type=Path,required=True)
    ap.add_argument('--cpu',type=int,default=min(os.sched_getaffinity(0)))
    a=ap.parse_args();km=a.km.resolve();checker=a.checker.resolve();work=a.workdir.resolve()
    work.mkdir(parents=True,exist_ok=True);(work/'tmp').mkdir(exist_ok=True)
    hashes={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [km,checker]}
    env={k:v for k,v in os.environ.items() if not k.startswith('KM_')}
    env.update(KM_CLASSIFICATION_CHECK='1',KM_CLASSIFICATION_CHECK_BUDGET_S='30',
               TMPDIR=str(work/'tmp'),LEAN_NUM_THREADS='1',LEAN_STACK_SIZE_KB='65536',MALLOC_ARENA_MAX='2')
    records=[]
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3));os.sched_setaffinity(0,{a.cpu})
    class Client:
        def __init__(self,label,overrides=None):
            self.wrapper=work/(label+'-checker.py');self.trace=work/(label+'-trace.jsonl')
            self.trace.write_text('');self.mode('good')
            self.log=(work/(label+'.stderr')).open('w')
            self.p=subprocess.Popen([str(km),'incremental-source'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                stderr=self.log,text=True,env={**env,'KM_CLASSIFICATION_CHECKER':str(self.wrapper),**(overrides or {})},preexec_fn=limits)
            self.pairs=set();self.unsat=set();self.last=None
        def mode(self,mode):
            body='import os,sys,json\n'
            if mode=='good':
                body+=f'with open({str(self.trace)!r},"a") as f: f.write(json.dumps(open(sys.argv[1]).read())+"\\n")\n'
            elif mode=='reject':body+='raise SystemExit(3)\n'
            elif mode=='wrong-format':body+='print(\'{"format":"owl-finite-cover-publication-v1","accepted":true}\')\nraise SystemExit(0)\n'
            elif mode=='forged':body+='p=json.load(open(sys.argv[2])); p["rows"][0]["supers"]=[]; json.dump(p,open(sys.argv[2],"w"))\n'
            elif mode=='timeout':body+='import time\ntime.sleep(10)\n'
            body+=f'os.execv({str(checker)!r},[{str(checker)!r},*sys.argv[1:]])\n'
            self.wrapper.write_text('#!'+sys.executable+'\n'+body);self.wrapper.chmod(0o755)
        def request(self,op,text=None,base=None,extra=None):
            cmd={'op':op}
            if text is not None:cmd['functional_syntax']=text
            if base is not None:cmd['base_revision']=base
            cmd.update(extra or {});self.p.stdin.write(json.dumps(cmd)+'\n');self.p.stdin.flush()
            with selectors.DefaultSelector() as sel:
                sel.register(self.p.stdout,selectors.EVENT_READ)
                assert sel.select(45),'session response timeout'
            line=self.p.stdout.readline();assert line,'session closed before response'
            r=json.loads(line);records[-1].setdefault('responses',[]).append({'request':cmd,'response':r})
            return r
        def ok(self,r,pairs=(),unsat=(),consistent=True):
            assert r['status']=='ok',r
            result=r['result'];assert result['consistent']==consistent and result['dropped']==0,result
            if result.get('delta'):
                assert result['base_revision']==self.last,(result,self.last)
                for row in result['rows']:
                    sub,supers=row['s'],row['o']
                    self.pairs={p for p in self.pairs if p[0]!=sub}
                    self.pairs.update((sub,sup) for sup in supers)
            else:self.pairs=set(map(tuple,result['subsumptions']))
            self.unsat=set(result['unsatisfiable']);self.last=r['revision']
            assert self.pairs==set(pairs) and self.unsat==set(unsat),(result,pairs,unsat)
        def error(self,r):assert r['status']=='error' and 'result' not in r,r
        def close(self):
            if self.p.poll() is None:
                self.p.stdin.close()
                try:self.p.wait(timeout=5)
                except subprocess.TimeoutExpired:self.p.kill();self.p.wait()
            self.log.close()
    def case(name,fn,overrides=None):
        row={'name':name};records.append(row);start=time.monotonic();c=None
        try:c=Client(name,overrides);fn(c);row['ok']=True
        except (AssertionError,KeyError,ValueError,OSError,subprocess.TimeoutExpired) as e:row.update(ok=False,error=str(e))
        finally:
            if c:c.close()
        row['seconds']=round(time.monotonic()-start,3)
        (work/'results.json').write_text(json.dumps({'binary_sha256':hashes,'tests':records},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    def healthy(c):
        c.ok(c.request('init',BASE),[(P+'A',P+'B')])
        c.ok(c.request('replace',BASE,base=c.last),[(P+'A',P+'B')])
        c.ok(c.request('replace',EMPTY,base=c.last))
        c.ok(c.request('replace',REVERSE,base=c.last),[(P+'B',P+'A')])
        c.ok(c.request('classify'),[(P+'B',P+'A')])
        c.ok(c.request('stats'),[(P+'B',P+'A')])
        assert json.loads(c.trace.read_text().splitlines()[-1])==REVERSE
    case('healthy-full-delta-add-delete',healthy)
    for trigger in ['replace','classify','stats']:
        for mode in ['reject','wrong-format','forged']:
            def rejected(c,trigger=trigger,mode=mode):
                c.ok(c.request('init',BASE),[(P+'A',P+'B')]);c.mode(mode)
                c.error(c.request(trigger,BASE if trigger=='replace' else None,base=c.last if trigger=='replace' else None))
                c.error(c.request('classify'));c.error(c.request('stats'))
                c.mode('good');c.ok(c.request('init',BASE),[(P+'A',P+'B')])
            case(trigger+'-'+mode+'-invalidates-session',rejected)
    for mode in ['reject','wrong-format','forged']:
        def initial(c,mode=mode):c.mode(mode);c.error(c.request('init',BASE));c.error(c.request('classify'))
        case('init-'+mode,initial)
    def literal(c):
        text=source('Declaration(Class(<owl:Nothing>)) SubClassOf(<owl:Nothing> owl:Nothing)')
        c.ok(c.request('init',text),unsat=['owl:Nothing']);c.ok(c.request('replace',text,base=c.last),unsat=['owl:Nothing'])
    case('literal-builtin-looking-iri',literal)
    def inconsistent(c):
        text=source(DECL+' SubClassOf(owl:Thing owl:Nothing)')
        c.ok(c.request('init',text),unsat=[P+'A',P+'B'],consistent=False)
        c.ok(c.request('replace',text,base=c.last),unsat=[P+'A',P+'B'],consistent=False)
    case('inconsistent-complete-signature',inconsistent)
    def missing(c):
        c.ok(c.request('init',BASE),[(P+'A',P+'B')]);c.wrapper.unlink()
        c.error(c.request('replace',BASE,base=c.last));c.error(c.request('classify'))
    case('checker-missing-after-init',missing)
    def timeout(c):
        c.ok(c.request('init',BASE),[(P+'A',P+'B')]);c.mode('timeout')
        c.error(c.request('replace',BASE,base=c.last));c.error(c.request('classify'))
    case('checker-timeout-after-init',timeout,{'KM_CLASSIFICATION_CHECK_BUDGET_S':'1'})
    def unsupported(c):
        c.ok(c.request('init',BASE),[(P+'A',P+'B')])
        c.error(c.request('replace',source(DECL+' HasKey(:A () (:d))'),base=c.last))
    case('unsupported-original-source',unsupported)
    def lenient(c):c.error(c.request('init',BASE,extra={'lenient':True}));c.error(c.request('classify'))
    case('lenient-refused',lenient)
    def off(c):
        c.mode('reject');c.ok(c.request('init',BASE),[(':A',':B')])
        r=c.request('replace',BASE,base=c.last);c.ok(r,[(':A',':B')]);assert r['receipt']['meaningful_incremental_update']
    case('mode-off-retained-reuse',off,{'KM_CLASSIFICATION_CHECK':'0'})
    for name,cmd,overrides in [('normalized-refused',['incremental'],{}),('legacy-refused',['incremental-source'],{'KM_SOURCE_SESSION':'legacy'})]:
        row={'name':name};records.append(row)
        p=subprocess.run([str(km),*cmd],input='',capture_output=True,text=True,env={**env,**overrides},preexec_fn=limits,timeout=10)
        row.update(ok=p.returncode==3 and not p.stdout.strip(),exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    unchanged=all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==h for p,h in hashes.items())
    (work/'results.json').write_text(json.dumps({'binary_sha256':hashes,'binaries_unchanged':unchanged,'tests':records},indent=2)+'\n')
    print(f'{sum(r["ok"] for r in records)}/{len(records)} incremental publication cases passed')
    return 0 if unchanged and all(r['ok'] for r in records) else 1

if __name__=='__main__':raise SystemExit(main())
