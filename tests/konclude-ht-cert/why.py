import sys,re,collections
c=collections.Counter(); per=collections.Counter()
for b in sys.argv[1:]:
    t=open(f'OUT/{b}/chk').read()
    kinds=set()
    for m in re.finditer(r'fails (.*)', t):
        s=m.group(1).replace('ContextCalculus.OWL.','')
        s=re.sub(r'"http://example.org/nn#(\w+)"',r'\1',s)
        s=re.sub(r'\s+',' ',s)
        if s.startswith('Axiom.subClassOf'):
            # classify by the outer constructor of lhs and rhs
            parts=re.findall(r'\(ClassExpr\.(\w+)|ClassExpr\.(\w+)',s)
            kinds.add('sub:'+s[17:60])
        else:
            kinds.add(s.split(' ')[0])
    for k in kinds: c[k]+=1
    good=re.search(r'\((\d+) of (\d+)',t)
    per['all dropped' if good and good.group(1)=='0' else 'some kept']+=1
for k,v in c.most_common(40): print(v,k)
print(per)
