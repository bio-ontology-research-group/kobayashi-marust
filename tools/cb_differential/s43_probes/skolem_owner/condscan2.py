import re,sys
exec(open('condscan.py').read().split("tot=0")[0])
tot=0;bad=[]
for fn in sys.argv[1:]:
    lines=open(fn,errors='ignore').read().split('\n')
    cl=[];units=set();cur=False
    for l in lines:
        if l.startswith('== ctx'): cur=l.startswith('== ctx 0 '); continue
        if not cur: continue
        l=l.strip(); cl.append(l)
        m=re.match(r'^T -> (\S+)=(\S+)$',l)
        if m and tm.match(m.group(1)) and tm.match(m.group(2)): units.add((m.group(1),m.group(2)))
    par={}
    def f(x):
        par.setdefault(x,x)
        while par[x]!=x: x=par[x]
        return x
    for a,b in units:
        ra,rb=f(a),f(b)
        if ra!=rb:
            if key(ra)<key(rb): par[rb]=ra
            else: par[ra]=rb
    def norm(atom): return re.sub(r'f\d+\(o\d+\)|o\d+', lambda m: f(m.group(0)), atom)
    unitfacts=set(norm(l[5:]) for l in cl if l.startswith('T -> ') and '|' not in l and '=' not in l)
    for l in set(cl):
        for m in pe.finditer(l):
            L,k,o,R,j,p=m.groups()
            if o!=p and f('o'+o)=='o'+o and f('o'+p)=='o'+o and f(R)==R and f('f%s(o%s)'%(j,o))!=f(R):
                tot+=1
                body,_,head=l.partition('-> ')
                others=[x.strip() for x in head.split('|') if x.strip()!=m.group(0)]
                if body.strip()!='T' or not any(norm(x) in unitfacts for x in others): bad.append((fn,l[:160]))
print('candidates',tot,'not discharged by a unit fact',len(bad))
for b in bad[:10]: print(*b)
