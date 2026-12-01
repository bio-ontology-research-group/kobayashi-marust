import json
for n in [l.strip() for l in open('diag.txt') if l.strip()]:
    try:
        a=json.load(open(f'diag/{n}.ref.json')); b=json.load(open(f'diag/{n}.cand.json'))
    except Exception as e:
        print(n,'NOREAD',e); continue
    sa=set(map(tuple,a.get('subsumptions',[]))); sb=set(map(tuple,b.get('subsumptions',[])))
    ua=set(a.get('unsatisfiable',[])); ub=set(b.get('unsatisfiable',[]))
    only_ref=sa-sb; only_cand=sb-sa
    ref_unsat_subj=sum(1 for s,_ in only_ref if s in ua)
    other={k:(a.get(k),b.get(k)) for k in set(a)|set(b) if k not in ('subsumptions','unsatisfiable') and a.get(k)!=b.get(k)}
    print(n,'consistent',a.get('consistent'),b.get('consistent'),'unsat',len(ua),len(ub),'unsat_ref_only',len(ua-ub),'unsat_cand_only',len(ub-ua),
          'sub_ref_only',len(only_ref),'of_which_unsat_subject',ref_unsat_subj,'sub_cand_only',len(only_cand),'otherkeys',other)
    for s,o in sorted(only_ref)[:3]:
        if s not in ua: print('   REF-ONLY satisfiable-subject',s,o)
    for s,o in sorted(only_cand)[:3]: print('   CAND-ONLY',s,o)
