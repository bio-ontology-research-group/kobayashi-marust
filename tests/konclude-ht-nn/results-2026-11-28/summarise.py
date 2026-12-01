import json,collections,sys
tag=sys.argv[1]
tot=collections.Counter(); diffs=[]
for i in (1,2,3):
    try: f=open(f'/home/leechuck/tmp/konclude-fix/res-{tag}-{i}.jsonl')
    except FileNotFoundError: continue
    for l in f:
        r=json.loads(l)
        k='agree' if r['verdict']=='agree' else 'DIFF' if r['verdict']=='DIFF' else None
        if k is None:
            e=r.get('km_err','')
            km='km-ok' if r['km']=='ok' else 'km-timeout' if r['km']=='timeout' else ('km-encoder-defer' if 'defer: encoder' in e else 'km-budget') if r['km']=='exit3' else 'km-'+r['km']
            h='h-ok' if r['hermit']=='ok' else 'h-fail'
            k=km+'/'+h
        tot[k]+=1
        if k=='DIFF' or k.startswith('km-exit'): diffs.append(f"{k} {i}/{r['file']}")
print(tag, sum(tot.values()), dict(sorted(tot.items())))
print('DIFF:', diffs)
