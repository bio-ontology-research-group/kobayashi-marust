"""Per-input status of the 1,708 admitted ORE inputs (section 0 of CB-ALGORITHM-PROOF.md).
Output: status_after.json {ontology: [status, group, blocking-features]}"""
import json,collections,sys
sys.path.insert(0,'/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47')
from classify import feats
S47='/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s47/'
pol={}
for l in open(S47+'pol.jsonl'):
    r=json.loads(l); pol[r['ontology']]=r
EXACT_EQ={'ore_ont_14379','ore_ont_10109'}
def classify(o,c):
    g=lambda x:c.get(x,0)>0
    f=feats(c); p=pol.get(o,{})
    if f['rules'] or f['keys']: return ('open','rules/keys')
    if f['roleconstr']: return ('open','asym/disjoint roles')
    data=f['data']; forced=data and p.get('dforce',False)
    ind=f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames'] or f['nom'] or g('DataPropertyAssertion') or g('NegativeDataPropertyAssertion')
    Xd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataMinCardinality') or g('DataExactCardinality')
    atmostd=g('FunctionalDataProperty') or g('DataMaxCardinality') or g('DataExactCardinality')
    X=f['X'] or Xd
    atmost=f['atmost'] or atmostd
    rbox=f['rbox'] or g('SubDataPropertyOf') or g('EquivalentDataProperties')
    cx=p.get('complexCA',False) or g('DataPropertyAssertion')
    if o in EXACT_EQ: return ('open','data: exact cardinality in equivalence')
    if not ind:
        if forced: return ('open','data forced, TBox only'+(' (Self)' if f['self'] else ''))
        return ('covered','self-tbox' if f['self'] else 'tbox')
    if f['self']:
        if X or f['nom'] or f['negs'] or f['diffs'] or f['sames']: return ('declined','Self with X/nominals/identity')
        if forced: return ('open','data forced, Self with ABox')
        if cx: return ('open','Self with ABox, complex CA')
        return ('covered','selfA')
    if X:
        if f['nom'] or f['negs']: return ('declined','X with nominals/negs')
        if f['sames']: return ('covered','eqSm')
        if f['diffs']: return ('covered','eqD')
        if atmost and rbox: return ('covered','eqS')
        return ('covered','eq' if atmost else 'atl')
    if f['nom']: return ('covered','posA/ground')
    return ('covered','gc' if cx else 'ground')
res={}; cnt=collections.Counter(); gc=collections.Counter()
for l in open('/mnt/data1/leechuck/km-work/v170/scratch/census/scan.jsonl'):
    r=json.loads(l)
    if r['admission']!='checks_passed': continue
    s=classify(r['ontology'],r['counts']); res[r['ontology']]=s
    cnt[s[0]]+=1; gc[s]+=1
print(cnt, sum(cnt.values()))
for k,n in sorted(gc.items()): print(n,k)
json.dump(res,open('status_after.json','w'),indent=0)
