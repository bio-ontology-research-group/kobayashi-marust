import json,sys,hashlib
try:
    d=json.load(open(sys.argv[1]))
except Exception as e:
    print('noanswer'); sys.exit()
def norm(v):
    if isinstance(v,list): return sorted(json.dumps(x,sort_keys=True) for x in v)
    return v
s=json.dumps({k:norm(v) for k,v in d.items()},sort_keys=True)
print(hashlib.sha256(s.encode()).hexdigest()[:16], d.get('consistent'), d.get('dropped'))
