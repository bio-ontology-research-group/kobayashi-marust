#!/usr/bin/env python3
"""Check output preservation and fail-closed behavior across producer routes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

P = 'urn:checked:'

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
    hashes = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in (km, checker)}
    env = {k:v for k,v in os.environ.items() if not k.startswith('KM_')}
    env.update(KM_CLASSIFICATION_CHECK='1', KM_CLASSIFICATION_CHECKER=str(checker),
               KM_CLASSIFICATION_CHECK_BUDGET_S='30', TMPDIR=str(work/'tmp'),
               LEAN_NUM_THREADS='1', LEAN_STACK_SIZE_KB='65536', MALLOC_ARENA_MAX='2')
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (6*1024**3, 6*1024**3))
        os.sched_setaffinity(0, {a.cpu})
    def expected(consistent=True, pairs=(), unsat=()):
        return dict(consistent=consistent, subsumptions=sorted(map(list,pairs)),
                    unsatisfiable=sorted(unsat), dropped=0)
    fixtures = [
        ('transitive', 'Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) SubClassOf(:A :B) SubClassOf(:B :C)',
         expected(pairs=[(P+'A',P+'B'),(P+'A',P+'C'),(P+'B',P+'C')])),
        ('unsatisfiable', 'Declaration(Class(:A)) SubClassOf(:A owl:Nothing)', expected(unsat=[P+'A'])),
        ('inconsistent', 'Declaration(Class(:A)) SubClassOf(owl:Thing owl:Nothing)', expected(False,unsat=[P+'A'])),
        ('literal-iri', 'Declaration(Class(<owl:Nothing>)) SubClassOf(<owl:Nothing> owl:Nothing)', expected(unsat=['owl:Nothing'])),
    ]
    rows=[]
    def save():
        (work/'results.json').write_text(json.dumps(dict(binary_sha256=hashes,tests=rows),indent=2)+'\n')
    # 'ht' (ht_general) is switched off (docs/OWN-HT-OFF.md); ht_bridge is the Konclude port.
    for route in ['auto','elc','cb','ht_bridge']:
        for style in ['json','lines','graph']:
            for name, body, wanted in fixtures + [('failed-check', fixtures[0][1], None)]:
                source=work/(name+'.ofn')
                source.write_text('Prefix(:=<'+P+'>) Ontology('+body+')\n')
                options={'json':[], 'lines':['--lines'], 'graph':['--json-edges']}[style]
                cmd=[str(km),'classify','--route',route,'--iris','full',*options,str(source)]
                overrides = {'KM_CLASSIFICATION_CHECKER':str(work/'missing-checker')} if wanted is None else {}
                row=dict(name=name,route=route,style=style,command=cmd)
                start=time.monotonic()
                try:
                    r=subprocess.run(cmd,capture_output=True,text=True,env={**env,**overrides},preexec_fn=limits,timeout=45)
                    row.update(exit_code=r.returncode,stdout=r.stdout,stderr=r.stderr)
                    if wanted is None:
                        assert r.returncode==3 and not r.stdout.strip(), 'failed check published output or wrong exit'
                    else:
                        assert r.returncode==0, r.stderr
                        assert 'KM_CLASSIFICATION_CHECK accepted original-source classification' in r.stderr
                        if style=='lines':
                            lines=r.stdout.splitlines()
                            headers=[f'CONSISTENT {int(wanted["consistent"])}','DROPPED 0']
                            answers=['SUB\t'+a+'\t'+b for a,b in wanted['subsumptions']]
                            answers+=['UNSAT\t'+a for a in wanted['unsatisfiable']]
                            assert lines[:2]==headers and sorted(lines[2:])==sorted(answers), (lines,headers+answers)
                        else:
                            got=json.loads(r.stdout)
                            if style=='graph': assert got.pop('subsumptions_are_graph_edges') is True
                            got['subsumptions'].sort(); got['unsatisfiable'].sort()
                            assert got==wanted,(got,wanted)
                    row['ok']=True
                except (AssertionError,KeyError,ValueError,subprocess.TimeoutExpired) as e:
                    row.update(ok=False,error=str(e))
                row['seconds']=round(time.monotonic()-start,4)
                rows.append(row);save()
                print(('PASS ' if row['ok'] else 'FAIL ')+route+'/'+style+'/'+name,flush=True)
    unchanged=all(hashlib.sha256(Path(p).read_bytes()).hexdigest()==h for p,h in hashes.items())
    print(f'{sum(r["ok"] for r in rows)}/{len(rows)} passed; binaries unchanged={unchanged}')
    return 0 if unchanged and all(r['ok'] for r in rows) else 1

if __name__=='__main__': raise SystemExit(main())
