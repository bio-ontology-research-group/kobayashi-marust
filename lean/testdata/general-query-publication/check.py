#!/usr/bin/env python3
"""Bounded exact source/query/Boolean publication controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time
LEAN=Path(__file__).resolve().parents[2]
FORMAT='km-typed-query-answer-v1'
def document(body):return 'Prefix(:=<urn:q:>)\nOntology(\n'+body+'\n)\n'
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path,default=LEAN/'.lake/build/bin/km-owl-general-query-publication')
    ap.add_argument('--workdir',type=Path,default=LEAN.parent/'.work/general-query-publication-native')
    ap.add_argument('--cpu',type=int,default=min(os.sched_getaffinity(0)))
    a=ap.parse_args();binary=a.binary.resolve(strict=True);work=a.workdir.resolve();work.mkdir(parents=True,exist_ok=True)
    sha=hashlib.sha256(binary.read_bytes()).hexdigest();tests=[]
    env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_STACK_SIZE_KB='65536')
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{a.cpu})
    def run(name,source='',query='ClassAssertion(owl:Thing :a)',answer=True,code=0,
            source_binding=None,query_binding=None,mutate=None,raw=None,missing=None,invalid=None,usage=False):
        source_text=document(source);query_text=document(query)
        payload={'format':FORMAT,'source':source_text if source_binding is None else source_binding,
                 'query':query_text if query_binding is None else query_binding,'answer':answer}
        if mutate:mutate(payload)
        wire=raw(payload) if raw else json.dumps(payload)
        paths=[work/(name+'.source.ofn'),work/(name+'.query.ofn'),work/(name+'.json')]
        for kind,path,text in zip(['source','query','candidate'],paths,[source_text,query_text,wire]):
            if missing==kind:path.unlink(missing_ok=True)
            else:path.write_bytes(b'\xff' if invalid==kind else text.encode('utf-8'))
        cmd=[str(binary)] if usage else [str(binary),*(str(p) for p in paths)]
        row={'name':name,'command':cmd,'expected_exit':code};start=time.monotonic()
        try:
            p=subprocess.run(cmd,capture_output=True,text=True,env=env,preexec_fn=limits,timeout=45)
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
            assert p.returncode==code,f'exit {p.returncode} != {code}: {p.stderr[:250]}'
            if code==0:
                assert json.loads(p.stdout)=={'format':'owl-typed-query-publication-v1','accepted':True,
                    'source':source_text,'query':query_text,'answer':answer}
            else:assert not p.stdout.strip(),'refusal printed acceptance: '+p.stdout
            row['ok']=True
        except (subprocess.TimeoutExpired,AssertionError,ValueError) as e:row.update(ok=False,error=str(e))
        row['seconds']=round(time.monotonic()-start,3);tests.append(row)
        (work/'results.json').write_text(json.dumps({'binary':str(binary),'binary_sha256':sha,
            'address_space_bytes':3*1024**3,'timeout_seconds':45,'tests':tests},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    run('sub-true','SubClassOf(:A :B)','SubClassOf(:A :B)')
    run('sub-false','','SubClassOf(:A :B)',False)
    run('forged-sub-true','','SubClassOf(:A :B)',True,1)
    run('forged-sub-false','SubClassOf(:A :B)','SubClassOf(:A :B)',False,1)
    run('type-true','ClassAssertion(:A :a)','ClassAssertion(:A :a)')
    run('type-false','','ClassAssertion(:A :a)',False)
    run('compound-class','ClassAssertion(:A :a) ClassAssertion(:B :a)','ClassAssertion(ObjectIntersectionOf(:A :B) :a)')
    run('builtin-top')
    run('builtin-bottom','','ClassAssertion(owl:Nothing :a)',False)
    run('literal-short-nothing','ClassAssertion(<owl:Nothing> :a)','ClassAssertion(<owl:Nothing> :a)')
    run('literal-not-builtin','ClassAssertion(<owl:Nothing> :a)','ClassAssertion(owl:Nothing :a)',False)
    run('anonymous-identity','ClassAssertion(:A _:x)','ClassAssertion(:A _:x)')
    run('named-anon-looking-distinct','ClassAssertion(:A _:x)','ClassAssertion(:A <_:x>)',False)
    run('same-true','','SameIndividual(:a :a)')
    run('same-false','','SameIndividual(:a :b)',False)
    run('different-true','DifferentIndividuals(:a :b)','DifferentIndividuals(:a :b)')
    run('different-false','','DifferentIndividuals(:a :b)',False)
    run('role-true','ObjectPropertyAssertion(:r :a :b)','ObjectPropertyAssertion(:r :a :b)')
    run('role-inverse','ObjectPropertyAssertion(:r :a :b)','ObjectPropertyAssertion(ObjectInverseOf(:r) :b :a)')
    run('role-false','','ObjectPropertyAssertion(:r :a :b)',False)
    run('negative-role-true','NegativeObjectPropertyAssertion(:r :a :b)','NegativeObjectPropertyAssertion(:r :a :b)')
    run('negative-role-false','','NegativeObjectPropertyAssertion(:r :a :b)',False)
    rule='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))'
    run('empty-rule-domain',rule,'ClassAssertion(:B :fresh)',False)
    run('named-rule-domain','Declaration(NamedIndividual(:o)) '+rule,'ClassAssertion(:B :o)')
    run('fresh-outside-rule-domain','Declaration(NamedIndividual(:o)) '+rule,'ClassAssertion(:B :fresh)',False)
    taut='Declaration(NamedIndividual(:o)) DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(owl:Thing Variable(<urn:x>))))'
    helper='%'*(len('urn:q:o')+1)
    capture=f'ObjectPropertyAssertion(<%> <{helper}> :o)'
    run('helper-role-capture-avoided',taut,capture,False)
    run('forged-helper-role-edge',taut,capture,True,1)
    key='HasKey(owl:Thing () ()) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))'
    run('object-key-equality',key,'SameIndividual(:a :b)')
    run('fresh-outside-key-domain',key,'SameIndividual(:a :fresh)',False)
    run('forged-source-binding',source_binding=document('Declaration(Class(:Other))'),code=1)
    run('forged-query-binding',query_binding=document('ClassAssertion(owl:Thing :b)'),code=1)
    run('source-whitespace-binding',source_binding=document('')+'\n',code=1)
    run('query-whitespace-binding',query_binding=document('ClassAssertion(owl:Thing :a)')+'\n',code=1)
    run('two-query-axioms',query='ClassAssertion(owl:Thing :a) ClassAssertion(owl:Thing :b)',code=3)
    run('empty-query',query='',code=3)
    run('unsupported-builtin-sub',query='SubClassOf(owl:Nothing :A)',code=3)
    run('unsupported-compound-sub',query='SubClassOf(ObjectIntersectionOf(:A :B) :A)',code=3)
    run('unsupported-query-family',query='TransitiveObjectProperty(:r)',code=3)
    run('unsupported-three-individual-query',query='SameIndividual(:a :b :c)',code=3)
    run('data-key-refusal',source='HasKey(:A () (:d))',code=3)
    run('unresolved-import',source='Import(<urn:missing>)',code=3)
    run('malformed-source',source='not OFN',code=3)
    run('malformed-query',query='not OFN',code=3)
    run('duplicate-answer',raw=lambda p:json.dumps(p)[:-1]+',"answer":true}',code=3)
    run('escaped-duplicate-answer',raw=lambda p:json.dumps(p)[:-1]+',"\\u0061nswer":true}',code=3)
    run('duplicate-source',raw=lambda p:json.dumps(p)[:-1]+',"source":'+json.dumps(p['source'])+'}',code=3)
    run('unknown-field',mutate=lambda p:p.update(extra=1),code=3)
    run('missing-field',mutate=lambda p:p.pop('query'),code=3)
    run('wrong-boolean-type',mutate=lambda p:p.update(answer='true'),code=3)
    run('wrong-source-type',mutate=lambda p:p.update(source=0),code=3)
    run('wrong-format',mutate=lambda p:p.update(format='other'),code=3)
    run('malformed-json',raw=lambda _: '{',code=3)
    for kind in ['source','query','candidate']:
        run('missing-'+kind,missing=kind,code=2)
        run('invalid-utf8-'+kind,invalid=kind,code=2)
    run('usage',usage=True,code=2)
    passed=sum(t['ok'] for t in tests);print(f'{passed}/{len(tests)} passed; evidence {work/"results.json"}')
    return 0 if passed==len(tests) else 1
if __name__=='__main__':raise SystemExit(main())
