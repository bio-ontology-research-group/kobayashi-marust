import sys,json,glob,re
out=sys.argv[1]
for b in sys.argv[2:]:
    t=open(f'{out}/{b}/chk').read()
    for a,x in re.findall(r'unseparated: (\S+) not published below (\S+)',t):
        sa=':'+a.split('#')[1]; sx=':'+x.split('#')[1]
        hits=[]
        for i,f in enumerate(sorted(glob.glob(f'{out}/{b}/fix-*.jsonl'))):
            for l in open(f):
                d=json.loads(l)
                if d.get('kind')=='element' and sa in d['classes'] and sx not in d['classes']:
                    hits.append(i); break
        print(b, sa, sx, 'separated in structures', hits)
