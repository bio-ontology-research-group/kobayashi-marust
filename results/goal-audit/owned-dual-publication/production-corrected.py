#!/usr/bin/env python3
"""Exercise mandatory general classification checking, including failed checks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

P = 'urn:checked:'
BODY = 'Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B)'

def document(body, prefix=P):
    return f'Prefix(:=<{prefix}>)\nOntology({body})\n'

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--km', type=Path, required=True)
    ap.add_argument('--checker', type=Path, required=True)
    ap.add_argument('--workdir', type=Path, required=True)
    ap.add_argument('--cpu', type=int, default=min(os.sched_getaffinity(0)))
    a = ap.parse_args()
    km, checker, work = a.km.resolve(), a.checker.resolve(), a.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work/'tmp').mkdir(exist_ok=True)
    env = {k:v for k,v in os.environ.items() if not k.startswith('KM_')}
    env.update(KM_CLASSIFICATION_CHECK='1', KM_CLASSIFICATION_CHECKER=str(checker),
               KM_CLASSIFICATION_CHECK_BUDGET_S='30', TMPDIR=str(work/'tmp'),
               LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    records = []
    hashes = {name:hashlib.sha256(path.read_bytes()).hexdigest() for name,path in [('km',km),('checker',checker)]}
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (6*1024**3,6*1024**3))
        os.sched_setaffinity(0,{a.cpu})
    def script(name, body):
        p=work/(name+'.py');p.write_text(f'#!{sys.executable}\n'+body+'\n');p.chmod(0o755)
        return str(p)
    def run(name, body=BODY, options=(), overrides=None, expected=None, code=0, path=None):
        source=path or work/(name+'.ofn')
        if path is None: source.write_text(document(body))
        cmd=[str(km),'classify',*options,str(source)]
        row={'name':name,'command':cmd,'expected_exit':code}
        start=time.monotonic()
        try:
            p=subprocess.run(cmd,capture_output=True,text=True,env={**env,**(overrides or {})},preexec_fn=limits,timeout=45)
            row.update(exit_code=p.returncode,stdout=p.stdout,stderr=p.stderr)
            assert p.returncode==code, f'exit{p.returncode}, expected{code}: {p.stderr[-500:]}'
            if code:
                assert not p.stdout.strip(), 'failed check published output'
            else:
                got=json.loads(p.stdout)
                got['subsumptions'].sort();got['unsatisfiable'].sort()
                wanted=expected or dict(consistent=True,subsumptions=[[P+'A',P+'B']],unsatisfiable=[],dropped=0)
                assert got==wanted, (got,wanted)
                if (overrides or {}).get('KM_CLASSIFICATION_CHECK')!='0':
                    assert 'KM_CLASSIFICATION_CHECK accepted original-source classification' in p.stderr
            row['ok']=True
        except (subprocess.TimeoutExpired,AssertionError,ValueError) as e:
            row.update(ok=False,error=str(e))
        row['seconds']=round(time.monotonic()-start,3);records.append(row)
        (work/'results.json').write_text(json.dumps({'binary_sha256':hashes,'tests':records},indent=2)+'\n')
        print(('PASS ' if row['ok'] else 'FAIL ')+name,flush=True)
    run('ordinary-inclusion-without-cover')
    run('full-iri-output',options=['--iris','full'])
    run('empty',body='',expected=dict(consistent=True,subsumptions=[],unsatisfiable=[],dropped=0))
    run('unsatisfiable-class',body='Declaration(Class(:A)) SubClassOf(:A owl:Nothing)',
        expected=dict(consistent=True,subsumptions=[],unsatisfiable=[P+'A'],dropped=0))
    run('inconsistent',body='Declaration(Class(:A)) SubClassOf(owl:Thing owl:Nothing)',
        expected=dict(consistent=False,subsumptions=[],unsatisfiable=[P+'A'],dropped=0))
    run('ordinary-builtin-looking-name',body='Declaration(Class(<owl:Nothing>)) SubClassOf(<owl:Nothing> owl:Nothing)',options=['--iris','full'],
        expected=dict(consistent=True,subsumptions=[],unsatisfiable=['owl:Nothing'],dropped=0))
    # Grounding must keep the original named domain and rule-only class names.
    rule='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>))))'
    clash='DLSafeRule(Body(ClassAtom(owl:Thing Variable(<urn:x>))) Head(ClassAtom(owl:Nothing Variable(<urn:x>))))'
    empty_result=dict(consistent=True,subsumptions=[],unsatisfiable=[],dropped=0)
    run('declared-rule-class-empty-domain',body='Declaration(Class(:B)) '+rule,expected=empty_result)
    run('declared-rule-class-named-domain',body='Declaration(Class(:B)) Declaration(NamedIndividual(:a)) '+rule,expected=empty_result)
    run('rule-empty-domain-not-inconsistent',body=clash,expected=empty_result)
    run('rule-named-domain-inconsistent',body='Declaration(NamedIndividual(:a)) '+clash,
        expected=dict(consistent=False,subsumptions=[],unsatisfiable=[],dropped=0))
    run('ordinary-inclusion-plus-rule',body=BODY+' '+rule)
    run('object-key-empty-domain',body='Declaration(Class(:A)) Declaration(ObjectProperty(:r)) HasKey(:A (:r) ())',expected=empty_result)
    run('data-key-refused',body='Declaration(Class(:A)) Declaration(DataProperty(:d)) HasKey(:A () (:d))',code=3)
    run('mode-off',overrides={'KM_CLASSIFICATION_CHECK':'0','KM_CLASSIFICATION_CHECKER':str(work/'missing')},
        expected=dict(consistent=True,subsumptions=[[':A',':B']],unsatisfiable=[],dropped=0))
    run('missing-checker',overrides={'KM_CLASSIFICATION_CHECKER':str(work/'missing')},code=3)
    run('invalid-budget',overrides={'KM_CLASSIFICATION_CHECK_BUDGET_S':'bad'},code=3)
    run('conflicting-check-modes',overrides={'KM_FINITE_COVER_CHECK':'1'},code=3)
    run('lenient-refusal',overrides={'KM_LENIENT':'1'},code=3)
    for name,body in [
        ('malformed','print("not json")'),('declined','raise SystemExit(3)'),('rejected','raise SystemExit(1)'),
        ('wrong-format','print(\'{"format":"owl-finite-cover-publication-v1","accepted":true}\')'),
        ('negative','print(\'{"format":"owl-general-publication-v1","accepted":false}\')'),
        ('extra-field','print(\'{"format":"owl-general-publication-v1","accepted":true,"extra":1}\')')]:
        run('checker-'+name,overrides={'KM_CLASSIFICATION_CHECKER':script(name,body)},code=3)
    run('checker-timeout',overrides={'KM_CLASSIFICATION_CHECKER':script('timeout','import time\ntime.sleep(10)'),
        'KM_CLASSIFICATION_CHECK_BUDGET_S':'0.02'},code=124)
    for name,mutation in [('missing-row',"p['rows'].pop()"),('missing-inclusion',"p['rows'][0]['supers']=[]"),
                          ('false-inclusion',"p['rows'][1]['supers']=[p['rows'][0]['iri']]"),
                          ('false-unsatisfiable',"p['rows'][0]['supers']=None")]:
        body="import json,os,sys\nsrc,path=sys.argv[1:]\np=json.load(open(path))\n"+mutation+f"\njson.dump(p,open(path,'w'))\nos.execv({str(checker)!r},[{str(checker)!r},src,path])"
        run('candidate-'+name,overrides={'KM_CLASSIFICATION_CHECKER':script(name,body)},code=3)
    # Checkers see the original bytes, while the candidate producer sees expanded IRIs.
    body=f"import os,sys\nassert open(sys.argv[1]).read()=={document(BODY)!r}\nos.execv({str(checker)!r},[{str(checker)!r},*sys.argv[1:]])"
    run('original-source-bytes',overrides={'KM_CLASSIFICATION_CHECKER':script('original',body)})
    source=work/'mutable-original.ofn';source.write_text(document(BODY))
    body=f"import os,sys\nopen({str(source)!r},'w').write('Ontology(SubClassOf(owl:Thing owl:Nothing))')\nos.execv({str(checker)!r},[{str(checker)!r},*sys.argv[1:]])"
    run('user-path-changed-after-snapshot',path=source,overrides={'KM_CLASSIFICATION_CHECKER':script('mutate-user',body)})
    for option in ['--realize','--properties','--top','--data-properties','--values','--different']:
        run('refuses-'+option[2:],options=[option],code=3)
    run('refuses-model-export',options=['--export-model',str(work/'model.json')],code=3)
    print(f'{sum(r["ok"] for r in records)}/{len(records)} production checks passed')
    return 0 if all(r['ok'] for r in records) else 1

if __name__=='__main__':raise SystemExit(main())
