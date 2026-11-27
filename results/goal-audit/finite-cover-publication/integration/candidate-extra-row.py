#!/home/leechuck/.local/bin/python3
import json, os, sys
src, path = sys.argv[1:]
p=json.load(open(path))
p['rows'].append({'iri':'urn:Foreign','supers':[]})
json.dump(p,open(path,'w'))
os.execv('/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build/bin/km-owl-finite-cover-publication', ['/mnt/data2/leechuck/km-work/goal-finite-enumeration-lake/build/bin/km-owl-finite-cover-publication', src, path])
