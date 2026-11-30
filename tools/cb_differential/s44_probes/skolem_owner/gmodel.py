# Python port of GroundEqN.model_n on the last ctx-0 block of a KM dump:
# ground clauses only, KM term ids (individuals < Skolem, Skolem function-major),
# term-major literal order (equations < inequations < atoms at the same maximal term),
# Bachmair-Ganzinger construction in clause order.  Reports nf of every Skolem term
# whose owner is a representative, and any clause left false.
import re,sys,os
OWNER=os.environ.get('OWNER')=='1'  # owner-major Skolem ids (engine after s44)
TM=r'(?:f\d+\(o\d+\)|o\d+)'
tmre=re.compile(r'^(o(\d+)|f(\d+)\(o(\d+)\))$')
def tk(t):
    m=tmre.match(t)
    if m.group(2): return (0,0,int(m.group(2)))
    if OWNER: return (1,int(m.group(4)),int(m.group(3)))
    return (1,int(m.group(3)),int(m.group(4)))
def owner(t):
    m=tmre.match(t); return t if m.group(2) else 'o'+m.group(4)
def parse_lit(s):
    s=s.strip()
    m=re.match(r'^(%s)(!?=)(%s)$'%(TM,TM),s)
    if m:
        a,op,b=m.groups()
        if tk(a)<tk(b): a,b=b,a
        return ('E' if op=='=' else 'N',a,b)
    m=re.match(r'^(\w+)\((%s)\)$'%TM,s)
    if m: return ('C',m.group(1),m.group(2))
    m=re.match(r'^(\w+)\((%s),(%s)\)$'%(TM,TM),s)
    if m: return ('R',m.group(1),m.group(2),m.group(3))
    return None
def lkey(l):
    if l[0] in 'EN': return (tk(l[1]),0 if l[0]=='E' else 1,tk(l[2]),'')
    if l[0]=='C':
        m=re.match(r'^Q_(\d+)$',l[1])   # internal definers above named concepts (KM_SEQ_ORDER)
        return (tk(l[2]),2,(1,int(m.group(1)),0) if m else (0,0,0),l[1])
    a,b=tk(l[2]),tk(l[3]); return (max(a,b),3,min(a,b),l[1]+('>' if a>=b else '<'))
def load(fn):
    blocks=[];cur=None
    for line in open(fn,errors='ignore'):
        line=line.rstrip('\n')
        if line.startswith('== ctx'):
            cur=[] if line.startswith('== ctx 0 ') else None
            if cur is not None: blocks.append(cur)
        elif cur is not None: cur.append(line.strip())
    cls=[]
    for l in blocks[-1]:
        if '->' not in l: continue
        body,_,head=l.partition('->')
        body=body.strip(); head=head.strip()
        bl=[] if body=='T' else [x.strip() for x in body.split(' ^ ')] if ' ^ ' in body else [x.strip() for x in re.split(r'\s*(?:\^|,|&)\s*(?![^()]*\))',body)]
        hl=[] if head=='F' else [x.strip() for x in head.split('|')]
        B=[parse_lit(x) for x in bl]; H=[parse_lit(x) for x in hl]
        if any(x is None for x in B+H): continue   # non-ground
        cls.append((tuple(B),tuple(H),l))
    return cls
class M:
    def __init__(s): s.R={}; s.P=set()
    def nf(s,t):
        while t in s.R: t=s.R[t]
        return t
    def atrue(s,l):
        if l[0]=='C': return (l[1],s.nf(l[2])) in s.P
        if l[0]=='R': return (l[1],s.nf(l[2]),s.nf(l[3])) in s.P
        if l[0]=='E': return s.nf(l[1])==s.nf(l[2])
        if l[0]=='N': return s.nf(l[1])!=s.nf(l[2])
    def ctrue(s,c):
        B,H,_=c
        return any(not s.atrue(b) for b in B) or any(s.atrue(h) for h in H)
def build(cls):
    m=M(); prod={}
    order=sorted(cls,key=lambda c: sorted([lkey(x) for x in c[0]+c[1]],reverse=True))
    for c in order:
        B,H,raw=c
        if not H or m.ctrue(c): continue
        mx=max(H,key=lkey)
        if any(lkey(x)>lkey(mx) for x in B): continue   # body above head: not productive
        rest=[h for h in H if h!=mx]
        if mx[0]=='E':
            s,t=mx[1],mx[2]
            if s in m.R: continue
            m.R[s]=t
            if any(m.atrue(h) for h in rest) or any(not m.atrue(b) for b in B): del m.R[s]; continue
            prod[('E',s)]=raw
        elif mx[0] in 'CR':
            args=mx[2:]
            if any(a in m.R for a in args): continue
            key=(mx[1],)+tuple(args)
            m.P.add(key)
            if any(m.atrue(h) for h in rest): m.P.discard(key); continue
            prod[key]=raw
    return m,prod
for fn in sys.argv[1:]:
    cls=load(fn); m,prod=build(cls)
    false=[c[2] for c in cls if not m.ctrue(c)]
    terms=set()
    for B,H,_ in cls:
        for l in B+H:
            for t in l[1:]:
                if tmre.match(t): terms.add(t)
    rep=lambda o: m.nf(o)==o
    print('==',fn,'clauses',len(cls),'false',len(false),'rules',len(m.R))
    for f in false[:5]: print('  FALSE',f)
    for o in sorted(t for t in terms if t.startswith('o')):
        if m.nf(o)!=o: print('  merge',o,'->',m.nf(o),'by',prod.get(('E',o)))
    for t in sorted(terms,key=tk):
        if t.startswith('f') and rep(owner(t)):
            n=m.nf(t)
            if n!=t:
                flag='' if owner(n)==owner(t) else ('  OTHER-REP' if rep(owner(n)) else '  NONREP-OWNER')
                print('  ',t,'->',n,flag,'by',prod.get(('E',t)))
