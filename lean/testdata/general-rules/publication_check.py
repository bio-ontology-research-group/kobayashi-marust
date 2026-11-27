#!/usr/bin/env python3
"""Native original-source rules/key classification publication controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

LEAN=Path(__file__).resolve().parents[2]
FORMAT='km-finite-cover-classification-v1'

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path,default=LEAN/'.lake/build/bin/km-owl-general-rule-publication')
    ap.add_argument('--workdir',type=Path,default=LEAN.parent/'.work/general-rule-publication-native')
    ap.add_argument('--cpu',type=int,default=min(os.sched_getaffinity(0)))
    ap.add_argument('--acceptance-format',default='owl-general-rule-publication-v1',
        choices=['owl-general-rule-publication-v1','owl-general-publication-v1'])
    a=ap.parse_args(); binary=a.binary.resolve(strict=True); work=a.workdir.resolve();work.mkdir(parents=True,exist_ok=True)
    sha=hashlib.sha256(binary.read_bytes()).hexdigest()
    env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_STACK_SIZE_KB='65536')
    tests=[]
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
        os.sched_setaffinity(0,{a.cpu})
    def run(name,body='',rows=(),consistent=True,code=0,wire=None,raw=None,
            missing_source=False,missing_candidate=False,usage=False,prefix=''):
        source=work/(name+'.ofn');candidate=work/(name+'.json')
        if not missing_source:
            source.write_text('Prefix(:=<urn:rules:>)\n'+prefix+'Ontology(\n'+body+'\n)\n')
        if not missing_candidate:
            obj=wire if wire is not None else {'format':FORMAT,'consistent':consistent,
                'rows':[{'iri':iri,'supers':supers} for iri,supers in rows]}
            candidate.write_text(raw if raw is not None else json.dumps(obj))
        cmd=[str(binary)] if usage else [str(binary),str(source),str(candidate)]
        row={'name':name,'command':cmd,'expected_exit':code};start=time.monotonic()
        try:
            p=subprocess.run(cmd,capture_output=True,text=True,env=env,preexec_fn=limits,timeout=45)
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
            assert p.returncode==code,f'exit {p.returncode} != {code}: {p.stderr[:250]}'
            if code==0:
                assert json.loads(p.stdout)=={'format':a.acceptance_format,'accepted':True}
            else:assert not p.stdout.strip(),'refusal printed acceptance: '+p.stdout
            row['ok']=True
        except (subprocess.TimeoutExpired,AssertionError,ValueError) as e:row.update(ok=False,error=str(e))
        row['seconds']=round(time.monotonic()-start,3);tests.append(row)
        (work/'results.json').write_text(json.dumps({'binary':str(binary),'binary_sha256':sha,
            'address_space_bytes':3*1024**3,'timeout_seconds':45,'tests':tests},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    A,B,C='urn:rules:A','urn:rules:B','urn:rules:C'
    rule='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))'
    clash='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(owl:Nothing Variable(<urn:x>))))'
    literal='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(<owl:Nothing> Variable(<urn:x>))))'
    run('empty')
    run('ordinary-declaration','Declaration(Class(:A))',[(A,[])])
    run('rule-only-class',rule,[(B,[])])
    run('omitted-rule-only-class',rule,code=1)
    run('false-rule-unsatisfiable',rule,[(B,None)],code=1)
    run('foreign-rule-class',rule,[(B,[]),(A,[])],code=1)
    run('duplicate-rule-class',rule,[(B,[]),(B,[])],code=1)
    run('abbreviated-candidate-name',rule,[(':B',[])],code=1)
    run('wrong-full-source-namespace',rule,[('urn:other:B',[])],code=1)
    run('source-plus-rule-signature','Declaration(Class(:A)) '+rule,[(A,[]),(B,[])])
    run('forged-rule-global-inclusion','Declaration(Class(:A)) '+rule,[(A,[B]),(B,[])],code=1)
    run('named-domain-rule', 'Declaration(NamedIndividual(:a)) '+rule,[(B,[])])
    run('named-domain-false-unsat','Declaration(NamedIndividual(:a)) '+rule,[(B,None)],code=1)
    run('anonymous-only-domain','ClassAssertion(owl:Thing _:x) '+clash)
    run('builtin-only-empty-domain',clash)
    run('builtin-only-named-domain','Declaration(NamedIndividual(:a)) '+clash,consistent=False)
    run('builtin-only-false-consistency','Declaration(NamedIndividual(:a)) '+clash,code=1)
    run('literal-short-builtin-class',literal,[('owl:Nothing',[])])
    run('literal-short-false-unsat',literal,[('owl:Nothing',None)],code=1)
    run('literal-short-full-builtin-forgery',literal,[('http://www.w3.org/2002/07/owl#Nothing',[])],code=1)
    run('builtin-alias-empty-domain',clash.replace('owl:','o:'),
        prefix='Prefix(o:=<http://www.w3.org/2002/07/owl#>)\n')
    run('builtin-declarations','Declaration(Class(owl:Thing)) Declaration(Class(owl:Nothing))')
    run('nested-rule-class-signature','DLSafeRule(Body(ClassAtom(ObjectIntersectionOf(:A :B) Variable(<urn:x>))) Head(ClassAtom(:C Variable(<urn:x>))))',[(A,[]),(B,[]),(C,[])])
    run('ordinary-inclusion-plus-rule','SubClassOf(:A :B) '+rule,[(A,[B]),(B,[])])
    run('omitted-ordinary-inclusion','SubClassOf(:A :B) '+rule,[(A,[]),(B,[])],code=1)
    run('object-key-empty-domain','HasKey(:A () ())',[(A,[])])
    run('object-key-missing-class','HasKey(:A () ())',code=1)
    run('object-key-false-unsat','HasKey(:A () ())',[(A,None)],code=1)
    run('data-key-refused','HasKey(:A () (:d))',[(A,[])],code=3)
    run('unresolved-import-refused','Import(<urn:missing>)',code=3)
    run('malformed-rule','DLSafeRule(Body() Wrong())',code=3)
    run('malformed-json',raw='{',code=3)
    run('wrong-format',wire={'format':'other','consistent':True,'rows':[]},code=3)
    run('wrong-boolean-type',wire={'format':FORMAT,'consistent':'true','rows':[]},code=3)
    run('missing-source',missing_source=True,code=2)
    run('missing-candidate',missing_candidate=True,code=2)
    run('usage',usage=True,code=2)
    passed=sum(t['ok'] for t in tests);print(f'{passed}/{len(tests)} passed; evidence {work/"results.json"}')
    return 0 if passed==len(tests) else 1
if __name__=='__main__':raise SystemExit(main())
