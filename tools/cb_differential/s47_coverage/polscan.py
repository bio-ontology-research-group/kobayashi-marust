import json,sys,re
# per file: complex class assertion?, nominal polarity (pos/neg), data forcing
TOK=re.compile(r'<[^>]*>|"(?:[^"\\]|\\.)*"(?:\^\^\S+?(?=[\s)])|@\S+?(?=[\s)]))?|[()]|[^\s()]+')
def parse(line):
    st=[[]]
    for t in TOK.findall(line):
        if t=='(':
            continue
        if t==')':
            if len(st)>1:
                n=st.pop(); st[-1].append(n)
            continue
        st[-1].append([t]) if False else None
        st[-1].append(t)
    return st[0]
# simpler: build tree where a name followed by '(' opens a node
def tree(line):
    toks=TOK.findall(line); root=[]; st=[root]; prev=None
    i=0
    while i<len(toks):
        t=toks[i]
        if t=='(':
            # previous token becomes head
            head=st[-1].pop() if st[-1] and isinstance(st[-1][-1],str) else ''
            node=[head]; st[-1].append(node); st.append(node)
        elif t==')':
            if len(st)>1: st.pop()
        else: st[-1].append(t)
        i+=1
    return root
NOM=('ObjectOneOf','ObjectHasValue')
DPOS_BAD=('DataSomeValuesFrom','DataHasValue')  # forcing at positive polarity
def walk(n,pol,res):
    if not isinstance(n,list): return
    h=n[0]; args=n[1:]
    if h in NOM:
        if pol>=0: res['nom+']=True
        if pol<=0: res['nom-']=True
    if h=='ObjectHasValue': return
    if h.startswith('Data') and h not in ('DataProperty','DataIntersectionOf','DataUnionOf','DataComplementOf','DataOneOf','DatatypeRestriction'):
        forcing = (pol>0 and h in ('DataSomeValuesFrom','DataHasValue','DataMinCardinality','DataExactCardinality')) or \
                  (pol<0 and h in ('DataAllValuesFrom','DataMaxCardinality','DataExactCardinality')) or pol==0
        if h in ('DataMinCardinality',) and args and args[0]=='0': forcing=False
        if forcing: res['dforce']=True
        res['drestr']=True
        return
    if h=='ObjectComplementOf':
        for a in args: walk(a,-pol,res)
    elif h=='ObjectMaxCardinality':
        for a in args: walk(a,-pol,res)
    elif h=='ObjectExactCardinality':
        for a in args: walk(a,0,res)
    else:
        for a in args: walk(a,pol,res)
def axiom(n,res):
    h=n[0]; a=[x for x in n[1:] if not (isinstance(x,list) and x[0]=='Annotation')]
    if h=='SubClassOf' and len(a)>=2: walk(a[0],-1,res); walk(a[1],1,res)
    elif h in ('EquivalentClasses','DisjointUnion'):
        for x in a: walk(x,0,res)
    elif h=='DisjointClasses':
        for x in a: walk(x,-1,res)
    elif h=='ClassAssertion' and a:
        if isinstance(a[0],list): res['complexCA']=True
        walk(a[0],1,res)
    elif h in ('ObjectPropertyDomain','ObjectPropertyRange') and len(a)>=2: walk(a[1],1,res)
    elif h in ('DataPropertyAssertion',): res['dforce']=True
    elif h in ('DataPropertyDomain',) and len(a)>=2: walk(a[1],1,res)
def walkpol0(n,res): pass
def scan(path):
    res={}
    with open(path,errors='replace') as f:
        for line in f:
            if not ('ObjectOneOf' in line or 'ObjectHasValue' in line or line.startswith('ClassAssertion(') or 'Data' in line): continue
            if line.startswith(('Declaration','AnnotationAssertion','Prefix')): continue
            for n in tree(line):
                if isinstance(n,list): axiom(n,res)
    # pol 0 counts as both
    return res
if __name__=='__main__':
    out=open(sys.argv[2],'a')
    for l in open(sys.argv[1]):
        o,p=l.split()
        try: r=scan(p); r['ontology']=o
        except Exception as e: r={'ontology':o,'error':str(e)}
        out.write(json.dumps(r)+'\n'); out.flush()
