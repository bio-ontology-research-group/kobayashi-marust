#!/usr/bin/env python3
"""Bounded exact requested-list/answer-list publication controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time
LEAN=Path(__file__).resolve().parents[2]
def document(body):return 'Prefix(:=<urn:q:>)\nOntology(\n'+body+'\n)\n'
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary',type=Path,default=LEAN/'.lake/build/bin/km-owl-general-query-batch-publication')
    ap.add_argument('--workdir',type=Path,default=LEAN.parent/'.work/general-query-batch-publication-native')
    ap.add_argument('--cpu',type=int,default=min(os.sched_getaffinity(0)))
    a=ap.parse_args();binary=a.binary.resolve(strict=True);work=a.workdir.resolve();work.mkdir(parents=True,exist_ok=True)
    sha=hashlib.sha256(binary.read_bytes()).hexdigest();tests=[]
    env=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',LEAN_STACK_SIZE_KB='65536')
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));os.sched_setaffinity(0,{a.cpu})
    def run(name,queries=None,answers=None,source='',code=0,request_change=None,candidate_change=None,
            raw_request=None,raw_candidate=None,missing=None,invalid=None,usage=False):
        source_text=document(source)
        queries=[document(q) for q in (['ClassAssertion(owl:Thing :a)'] if queries is None else queries)]
        answers=[True] if answers is None else answers
        request={'format':'km-typed-query-batch-request-v1','source':source_text,'queries':queries[:]}
        candidate={'format':'km-typed-query-batch-answer-v1','source':source_text,'queries':queries[:],'answers':answers[:]}
        if request_change:request_change(request)
        if candidate_change:candidate_change(candidate)
        texts=[source_text,raw_request(request) if raw_request else json.dumps(request),
               raw_candidate(candidate) if raw_candidate else json.dumps(candidate)]
        paths=[work/(name+'.source.ofn'),work/(name+'.request.json'),work/(name+'.candidate.json')]
        for kind,path,text in zip(['source','request','candidate'],paths,texts):
            if missing==kind:path.unlink(missing_ok=True)
            else:path.write_bytes(b'\xff' if invalid==kind else text.encode('utf-8'))
        cmd=[str(binary)] if usage else [str(binary),*(str(p) for p in paths)]
        row={'name':name,'command':cmd,'expected_exit':code};start=time.monotonic()
        try:
            p=subprocess.run(cmd,capture_output=True,text=True,env=env,preexec_fn=limits,timeout=45)
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
            assert p.returncode==code,f'exit {p.returncode} != {code}: {p.stderr[:250]}'
            if code==0:
                assert json.loads(p.stdout)=={'format':'owl-typed-query-batch-publication-v1','accepted':True,
                    'source':source_text,'queries':request['queries'],'answers':candidate['answers']}
            else:assert not p.stdout.strip(),'refusal printed acceptance: '+p.stdout
            row['ok']=True
        except (subprocess.TimeoutExpired,AssertionError,ValueError) as e:row.update(ok=False,error=str(e))
        row['seconds']=round(time.monotonic()-start,3);tests.append(row)
        (work/'results.json').write_text(json.dumps({'binary':str(binary),'binary_sha256':sha,
            'address_space_bytes':3*1024**3,'timeout_seconds':45,'tests':tests},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    top='ClassAssertion(owl:Thing :a)';bottom='ClassAssertion(owl:Nothing :a)';other='ClassAssertion(owl:Thing :b)'
    run('empty',[],[])
    run('empty-unsupported-zero-claims',[],[],source='HasKey(:A () (:d))')
    run('empty-malformed-source',[],[],source='not OFN',code=3)
    run('empty-unresolved-import',[],[],source='Import(<urn:missing>)',code=3)
    run('mixed',[top,bottom],[True,False])
    run('all-true',[top,other],[True,True])
    run('all-false',[bottom,'ClassAssertion(:A :a)'],[False,False])
    run('six-families',['SubClassOf(:A :A)',top,'SameIndividual(:a :a)','DifferentIndividuals(:a :a)',
        'ObjectPropertyAssertion(:r :a :a)','NegativeObjectPropertyAssertion(:r :a :a)'],[True,True,True,False,False,False])
    run('wrong-first-bit',[top,bottom],[False,False],code=1)
    run('wrong-last-bit',[top,bottom],[True,True],code=1)
    run('missing-answer',[top,bottom],[True],code=1)
    run('extra-answer',[top,bottom],[True,False,False],code=1)
    run('empty-extra-answer',[],[False],code=1)
    run('nonempty-no-answers',[top],[],code=1)
    run('request-duplicates-preserved',[top,top],[True,True])
    run('request-duplicate-wrong-bit',[top,top],[True,False],code=1)
    run('candidate-order-substitution',[top,other],[True,True],candidate_change=lambda p:p['queries'].reverse(),code=1)
    run('candidate-duplicate-substitution',[top,other],[True,True],candidate_change=lambda p:p['queries'].__setitem__(1,p['queries'][0]),code=1)
    run('candidate-dropped-query',[top,other],[True,True],candidate_change=lambda p:p['queries'].pop(),code=1)
    run('candidate-extra-query',[top],[True],candidate_change=lambda p:p['queries'].append(p['queries'][0]),code=1)
    run('candidate-query-substitution',[top],[True],candidate_change=lambda p:p.update(queries=[document(other)]),code=1)
    run('request-source-substitution',request_change=lambda p:p.update(source=p['source']+'\n'),code=1)
    run('candidate-source-substitution',candidate_change=lambda p:p.update(source=p['source']+'\n'),code=1)
    run('query-whitespace-substitution',candidate_change=lambda p:p.update(queries=[p['queries'][0]+'\n']),code=1)
    run('unsupported-last-query',[top,'SubClassOf(owl:Nothing :A)'],[True,True],code=3)
    run('malformed-last-query',[top,'bad query'],[True,True],code=3)
    run('unsupported-source',source='HasKey(:A () (:d))',code=3)
    rule='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))'
    run('original-empty-rule-domain',[top,'ClassAssertion(:B :fresh)'],[True,False],source=rule)
    run('original-named-rule-domain',['ClassAssertion(:B :a)','ClassAssertion(:B :fresh)'],[True,False],
        source='Declaration(NamedIndividual(:a)) '+rule)
    run('typed-individuals',['ClassAssertion(:A _:x)','ClassAssertion(:A <_:x>)'],[True,False],source='ClassAssertion(:A _:x)')
    run('literal-builtin-distinction',['ClassAssertion(<owl:Nothing> :a)',bottom],[True,False],source='ClassAssertion(<owl:Nothing> :a)')
    run('object-key-domain',['SameIndividual(:a :b)','SameIndividual(:a :fresh)'],[True,False],
        source='HasKey(owl:Thing () ()) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))')
    run('request-duplicate-key',raw_request=lambda p:json.dumps(p)[:-1]+',"queries":[]}',code=3)
    run('candidate-duplicate-key',raw_candidate=lambda p:json.dumps(p)[:-1]+',"answers":[true]}',code=3)
    run('candidate-escaped-duplicate-key',raw_candidate=lambda p:json.dumps(p)[:-1]+',"\\u0061nswers":[true]}',code=3)
    run('request-unknown-key',request_change=lambda p:p.update(extra=0),code=3)
    run('candidate-unknown-key',candidate_change=lambda p:p.update(extra=0),code=3)
    run('request-missing-key',request_change=lambda p:p.pop('queries'),code=3)
    run('candidate-missing-key',candidate_change=lambda p:p.pop('answers'),code=3)
    run('request-wrong-format',request_change=lambda p:p.update(format='other'),code=3)
    run('candidate-wrong-format',candidate_change=lambda p:p.update(format='other'),code=3)
    run('request-wrong-list-type',request_change=lambda p:p.update(queries='not a list'),code=3)
    run('request-wrong-element-type',request_change=lambda p:p.update(queries=[0]),code=3)
    run('candidate-wrong-answer-type',candidate_change=lambda p:p.update(answers=['true']),code=3)
    run('request-malformed-json',raw_request=lambda _:'{',code=3)
    run('candidate-malformed-json',raw_candidate=lambda _:'{',code=3)
    for kind in ['source','request','candidate']:
        run('missing-'+kind,missing=kind,code=2)
        run('invalid-utf8-'+kind,invalid=kind,code=2)
    run('usage',usage=True,code=2)
    passed=sum(t['ok'] for t in tests);print(f'{passed}/{len(tests)} passed; evidence {work/"results.json"}')
    return 0 if passed==len(tests) else 1
if __name__=='__main__':raise SystemExit(main())
