import csv, collections, statistics, sys
f, hand = sys.argv[1], sys.argv[2]=='ore'
VOTERS=["konclude","hermit","openllet","jfact","factpp","sequoia","oxidowl","rustdl"]
HAND={"ore_ont_3545","ore_ont_14551","ore_ont_9429","ore_ont_9540","ore_ont_3794","ore_ont_1123"} if hand else set()
ans=collections.defaultdict(dict); onts=set(); rs=set()
for r in csv.DictReader(open(f),delimiter='\t'):
    onts.add(r['ontology']); rs.add(r['reasoner'])
    if r['cls_status']=='solved': ans[r['ontology']][r['reasoner']]=(r['cls_answer'],float(r['cls_wall_s']),float(r['cls_peak_mib'] or 0))
ref={}
for o in onts:
    v=collections.Counter(ans[o][x][0] for x in VOTERS if x in ans[o]); top=v.most_common(2)
    if top and top[0][1]>=2 and (len(top)==1 or top[0][1]>top[1][1]): ref[o]=top[0][0]
    elif o in HAND and 'km-head' in ans[o]: ref[o]=ans[o]['km-head'][0]
print(len(onts),'inputs',len(ref),'with reference')
cs={}
for rz in sorted(rs):
    c=w=u=0; t=[]; m=[]; d={}
    for o in onts:
        if rz not in ans[o]: continue
        a,s,mm=ans[o][rz]
        if o not in ref: u+=1
        elif a==ref[o]: c+=1; t.append(s); m.append(mm); d[o]=(s,mm)
        else: w+=1
    cs[rz]=d
    print(f"{rz:28s} correct {c:5d} wrong {w:4d} unconf {u:3d} total {sum(t):9.0f} median {statistics.median(t) if t else 0:.2f} medmem {statistics.median(m) if m else 0:.1f}")
for a,b in [('km-2.0.1','konclude-head'),('km-2.0.1','hermit'),('km-2.0.1','konclude'),('km-owlapi-2.0.1','hermit'),('km-owlapi-2.0.1','km-owlapi-1.9.0'),('km-2.0.1','km-1.9.0'),('km-2.0.1','rustdl'),('km-2.0.1','oxidowl')]:
    if a in cs and b in cs:
        k=set(cs[a])&set(cs[b])
        if not k: continue
        print(a,b,len(k),'common;',f"{sum(cs[a][o][0] for o in k):.0f} vs {sum(cs[b][o][0] for o in k):.0f} s; median mem {statistics.median(cs[a][o][1] for o in k):.1f} vs {statistics.median(cs[b][o][1] for o in k):.1f} MiB; median t {statistics.median(cs[a][o][0] for o in k):.2f} vs {statistics.median(cs[b][o][0] for o in k):.2f}")
