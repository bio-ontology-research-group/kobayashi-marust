import os
pool=[l.strip() for l in open('pool.txt') if l.strip()]
def rd(n,k):
    try:
        rc,t,m=open(f'out/{n}.{k}.rc').read().split()[:3]; h=open(f'out/{n}.{k}.hash').read().split()[0]; return int(rc),float(t),int(m),h
    except Exception: return None
miss=both=0; lost=[];gain=[];hd=[];tf=[];mf=[]; tr=tn=0; mr=mn=0; rs=cs=0
for n in pool:
    a,b=rd(n,'ref'),rd(n,'cand')
    if a is None or b is None: miss+=1; continue
    rs+=a[0]==0; cs+=b[0]==0
    if a[0]==0 and b[0]!=0: lost.append((n,b[0],a[1]))
    if a[0]!=0 and b[0]==0: gain.append((n,a[0],b[1]))
    if a[0]==0 and b[0]==0:
        both+=1; tr+=a[1]; tn+=b[1]; mr=max(mr,a[2]); mn=max(mn,b[2])
        if a[3]!=b[3]: hd.append(n)
        if b[1]>1.5*a[1] and b[1]>a[1]+2: tf.append((n,a[1],b[1]))
        if b[2]>1.5*a[2] and b[2]>a[2]+200000: mf.append((n,a[2],b[2]))
print('missing',miss,'ref solved',rs,'cand solved',cs,'both',both,'time ref %.0f cand %.0f'%(tr,tn),'peak MB',mr//1024,mn//1024)
for k,v in (('lost',lost),('gain',gain),('hashdiff',hd),('timeflag',tf),('memflag',mf)): print(k,len(v),v[:30])
