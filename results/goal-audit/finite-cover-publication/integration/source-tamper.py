#!/home/leechuck/.local/bin/python3
import os, sys
src, path = sys.argv[1:]
s=open(src).read()
s=s.rsplit(')',1)[0]+' SubClassOf(owl:Thing owl:Nothing))'
open(src,'w').write(s)
os.execv('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build/bin/km-owl-finite-cover-publication', ['/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build/bin/km-owl-finite-cover-publication', src, path])
