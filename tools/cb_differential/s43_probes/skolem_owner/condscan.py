import re,sys
exec(open('ufscan.py').read().split("for fn in sys.argv[1:]:")[0])
pe=re.compile(r'(f(\d+)\(o(\d+)\))=(f(\d+)\(o(\d+)\))')
tot=0;files=set()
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
    for l in set(cl):
        for m in pe.finditer(l):
            L,k,o,R,j,p=m.groups()
            if o!=p and f('o'+o)=='o'+o and f('o'+p)=='o'+o and f(R)==R and f('f%s(o%s)'%(j,o))!=f(R):
                tot+=1;files.add(fn)
                if tot<=8: print(fn,'|',l[:160])
print('total',tot,'files',len(files))
