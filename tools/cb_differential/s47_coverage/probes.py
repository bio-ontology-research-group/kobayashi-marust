import re,glob,json,collections,sys
sys.path.insert(0,'.')
from classify import feats,verdict
import polscan
fs=sorted(glob.glob('/mnt/data1/leechuck/km-work/wt/cb-algorithm/tools/cb_differential/*_probes/**/*.ofn',recursive=True))
cnt=collections.Counter(); ex=collections.defaultdict(list)
for p in fs:
    t=open(p,errors='replace').read()
    c=collections.Counter(re.findall(r'([A-Za-z]+)\(',t))
    f=feats(c); v=verdict(f)
    r=polscan.scan(p)
    v2=v[0]
    if v2.startswith('ABox, no X') and r.get('complexCA'): v2+=' [complex CA]'
    if v2.startswith('nominals'): v2+=' [%s%s, %s]'%('+' if r.get('nom+') else '','-' if r.get('nom-') else '', 'ABox' if (f['ca'] or f['ra'] or f['negs'] or f['diffs'] or f['sames']) else 'no ABox')
    if v2=='data': v2+=' [forcing]' if r.get('dforce') else ' [inert]'
    cnt[v2]+=1; ex[v2].append(p.split('cb_differential/')[1])
print(len(fs))
for k,n in cnt.most_common(): print(n,k, ex[k][:4])
json.dump(ex,open('probe_cats.json','w'),indent=0)
