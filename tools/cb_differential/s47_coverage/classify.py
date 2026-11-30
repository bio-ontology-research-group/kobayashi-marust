import json,sys,collections
DATA=('DataSomeValuesFrom','DataAllValuesFrom','DataHasValue','DataMinCardinality','DataMaxCardinality','DataExactCardinality','DataPropertyAssertion','NegativeDataPropertyAssertion','DataPropertyDomain','DataPropertyRange','FunctionalDataProperty','SubDataPropertyOf','EquivalentDataProperties','DisjointDataProperties','DataOneOf','DatatypeRestriction','DatatypeDefinition')
def feats(c,extra=None):
    g=lambda k:c.get(k,0)>0
    f={}
    f['rules']=g('DLSafeRule')
    f['keys']=g('HasKey')
    f['data']=any(g(k) for k in DATA)
    f['roleconstr']=g('AsymmetricObjectProperty') or g('DisjointObjectProperties')
    f['self']=g('ObjectHasSelf') or g('ReflexiveObjectProperty') or g('IrreflexiveObjectProperty')
    f['X']=any(g(k) for k in ('ObjectMinCardinality','ObjectMaxCardinality','ObjectExactCardinality','FunctionalObjectProperty','InverseFunctionalObjectProperty'))
    f['atmost']=any(g(k) for k in ('ObjectMaxCardinality','ObjectExactCardinality','FunctionalObjectProperty','InverseFunctionalObjectProperty'))
    f['rbox']=any(g(k) for k in ('SubObjectPropertyOf','EquivalentObjectProperties','InverseObjectProperties','TransitiveObjectProperty','SymmetricObjectProperty','ObjectPropertyChain'))
    f['ca']=g('ClassAssertion'); f['ra']=g('ObjectPropertyAssertion')
    f['negs']=g('NegativeObjectPropertyAssertion'); f['diffs']=g('DifferentIndividuals'); f['sames']=g('SameIndividual')
    f['nom']=g('ObjectOneOf') or g('ObjectHasValue')
    if extra: f.update(extra)
    return f
def verdict(f):
    if f['rules'] or f['keys']: return ('rules/keys','open: outside the Lean source (rules route; unary rules go to the nominal CB route)')
    if f['data']: return ('data','open: data properties outside the Lean source (value singletons only)')
    if f['roleconstr']: return ('asym/disjoint roles','open: outside the Lean source')
    ind=f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames'] or f['nom']
    if f['self']:
        if not ind: return ('Self, TBox','covered (.self / selfq), residual: selfq language')
        if f['X'] or f['nom'] or f['negs'] or f['diffs'] or f['sames']: return ('Self with X or nominals/identity','declined')
        return ('Self with ABox','covered (selfA/selfR; complex class assertions open)')
    if not ind: return ('TBox','covered (.tbox)')
    if f['X']:
        if f['nom'] or f['negs'] or f['diffs'] or f['sames']: return ('X with nominals/identity/negs','declined (GapRoute)')
        if f['atmost'] and f['rbox']: return ('at-most with RBox and ABox','declined (GapRoute)')
        if f['atmost']: return ('at-most with ABox','covered (.eq, H5)')
        return ('at-least with ABox','covered (atl/atlS/atlSC)')
    if f['nom']:
        return ('nominals, no X','depends on polarity / ABox')
    return ('ABox, no X, no nominals','covered (.skip/.ground) if class assertions atomic')
if __name__=='__main__':
    cnt=collections.Counter(); ex=collections.defaultdict(list)
    for l in open(sys.argv[1]):
        r=json.loads(l)
        if r.get('admission','checks_passed')!='checks_passed': continue
        v=verdict(feats(r['counts']))
        cnt[v]+=1; ex[v].append(r['ontology'])
    for v,n in sorted(cnt.items(),key=lambda x:-x[1]): print(n,v)
    json.dump({v[0]:ex[v] for v in ex},open(sys.argv[2],'w'))
