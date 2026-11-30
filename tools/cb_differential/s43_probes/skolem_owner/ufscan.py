import re,sys
# final ctx-0 block per dump: last "== ctx 0" block; unit equations; union-find; KM order: individuals < Skolem; Skolem f-major then owner
tm=re.compile(r'^(o(\d+)|f(\d+)\(o(\d+)\))$')
def key(t):
    m=tm.match(t)
    if m.group(2): return (0,0,int(m.group(2)))
    return (1,int(m.group(3)),int(m.group(4)))
for fn in sys.argv[1:]:
    lines=open(fn,errors='ignore').read().split('\n')
    blocks=[];cur=None
    for l in lines:
        if l.startswith('== ctx'):
            cur=[] if l.startswith('== ctx 0 ') else None
            if cur is not None: blocks.append(cur)
        elif cur is not None: cur.append(l.strip())
    if not blocks: continue
    units=set()
    for b in blocks:
        for l in b:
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
    def nf(t): return f(t)
    for t in list(par):
        k=key(t)
        if k[0]==1:
            own='o%d'%k[2]
            if nf(own)==own:  # rep-owned
                r=nf(t)
                kr=key(r)
                if kr[0]==1 and nf('o%d'%kr[2])==('o%d'%kr[2]) and kr[2]!=k[2]:
                    print(fn,'REP-OTHER',t,'->',r)
                elif kr[0]==1 and nf('o%d'%kr[2])!=('o%d'%kr[2]):
                    print(fn,'NONREP-OWNER',t,'->',r, 'owner nf', nf('o%d'%kr[2]))
