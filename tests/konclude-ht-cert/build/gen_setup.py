#!/usr/bin/env python3
"""gen_setup.py MODULE OUT.json -- lake-style setup file for compiling MODULE with lean directly
(lake build cannot fork under the overcommit limit; LeanSearchClient taken from a private build)."""
import sys, os, re, json
W='/mnt/data1/leechuck/km-work/wt/konclude-refine/lean'
P='/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages'
roots={'ContextCalculus':(W, W+'/.lake/build/lib/lean'),
 'Mathlib':(P+'/mathlib',P+'/mathlib/.lake/build/lib/lean'),
 'Aesop':(P+'/aesop',P+'/aesop/.lake/build/lib/lean'),
 'Batteries':(P+'/batteries',P+'/batteries/.lake/build/lib/lean'),
 'Qq':(P+'/Qq',P+'/Qq/.lake/build/lib/lean'),
 'Plausible':('/mnt/data1/leechuck/km-work/plausible-build','/mnt/data1/leechuck/km-work/plausible-build/.lake/build/lib/lean'),  # shared copy re-cloned without build 2026-11-29
 'ImportGraph':(P+'/importGraph',P+'/importGraph/.lake/build/lib/lean'),
 'ProofWidgets':(P+'/proofwidgets',P+'/proofwidgets/.lake/build/lib/lean'),
 'LeanSearchClient':('/mnt/data1/leechuck/km-work/lsc-build','/mnt/data1/leechuck/km-work/lsc-build/.lake/build/lib/lean'),
 'Cli':(P+'/Cli',P+'/Cli/.lake/build/lib/lean')}
rx=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',re.M)
def src(m):
    r=roots.get(m.split('.')[0])
    if r is None and '.' not in m and os.path.exists(os.path.join(W, m+'.lean')): r=roots['ContextCalculus']
    return None if r is None else os.path.join(r[0], m.replace('.','/')+'.lean')
seen={}; stack=[sys.argv[1]]; top=sys.argv[1]
while stack:
    m=stack.pop()
    if m in seen: continue
    s=src(m)
    if s is None or not os.path.exists(s): seen[m]=None; continue
    txt=open(s,encoding='utf-8').read()
    # only the header (imports come before the first non-import declaration)
    seen[m]=rx.findall(txt.split('\nnamespace')[0].split('\n/-!')[0] if False else txt[:20000])
    stack.extend(seen[m])
arts={}
for m,v in seen.items():
    if m==top or v is None: continue
    base=os.path.join(roots.get(m.split('.')[0], roots['ContextCalculus'])[1], m.replace('.','/'))
    l=[base+e for e in ('.olean','.ir','.olean.server','.olean.private') if os.path.exists(base+e)]
    if not l: sys.exit('missing olean for '+m)
    arts[m]=l
json.dump({'plugins':[],'package':'ContextCalculus','options':{},'name':top,'isModule':False,'importArts':arts,'dynlibs':[]},open(sys.argv[2],'w'))
print(len(arts),'imports')
