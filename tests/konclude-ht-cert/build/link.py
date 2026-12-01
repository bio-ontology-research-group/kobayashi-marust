#!/usr/bin/env python3
"""link.py ROOT OUTBIN -- compile missing .c.o.export objects and link a Lean executable without lake"""
import sys, os, subprocess, json
sys.argv_saved=sys.argv
root, out = sys.argv[1], sys.argv[2]
G=os.path.expanduser('~/tmp/konclude-refine/gen_setup.py')
setup=os.path.expanduser('~/tmp/konclude-refine/link-setup.json')
subprocess.run(['python3', G, root, setup], check=True)
arts=json.load(open(setup))['importArts']
T=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2')
W='/mnt/data1/leechuck/km-work/wt/konclude-refine/lean'
flags=['-I',T+'/include','-fstack-clash-protection','-fdata-sections','-ffunction-sections','-fPIC','-fvisibility=hidden','-Wno-unused-command-line-argument','--sysroot',T,'-nostdinc','-isystem',T+'/include/clang','-O3','-DNDEBUG','-DLEAN_EXPORTING']
def obj_for(olean):
    # .../lib/lean/X.olean -> .../ir/X.c(.o.export)
    base=olean[:-len('.olean')]
    ir=base.replace('/lib/lean/','/ir/')
    return ir+'.c', ir+'.c.o.export'
objs=[]
mods=list(arts.items())+[(root,[W+'/.lake/build/lib/lean/'+root.replace('.','/')+'.olean'])]
for m,l in mods:
    c,o=obj_for(l[0])
    if not os.path.exists(c):
        sys.exit('no C file for '+m+': '+c)
    if '/goal-lean-completeness-cache/' in o and not os.path.exists(o):
        o='/mnt/data1/leechuck/km-work/lsc-build/objs/'+o.split('/goal-lean-completeness-cache/')[1]
        os.makedirs(os.path.dirname(o), exist_ok=True)
    if not os.path.exists(o) or os.path.getmtime(o) < os.path.getmtime(c):
        print('cc', m, flush=True)
        subprocess.run([T+'/bin/clang','-c','-o',o,c]+flags, check=True)
    objs.append(o)
old=open(W+'/.lake/build/bin/km-ht-model-cert-check.rsp').read().split()
tail=[x for x in old if not x.strip('"').endswith('.o.export')]
rsp=os.path.expanduser('~/tmp/konclude-refine/link.rsp')
open(rsp,'w').write(' '.join('"%s"'%o for o in objs)+' '+' '.join(tail))
subprocess.run([T+'/bin/clang','-o',out,'@'+rsp], check=True)
print('linked', out, len(objs), 'objects')
