import numpy as np,json,time
from research import *
rng=np.random.default_rng(20261110)
out={}; t=time.time()
for n in range(2,9):
    best=(-1,None); bestr=(-1,None); cnt=0
    for j in range(300):
        typ=j%6
        if typ==0:
            a=rng.random((2,n)); q=a.min(axis=0);p=a.max(axis=0)
        elif typ==1:
            a=rng.beta(.2,.2,(2,n)); q=a.min(axis=0);p=a.max(axis=0)
        elif typ==2:
            r=rng.beta(.3,.3,n); q=r.copy();p=q.copy()
        elif typ==3:
            r=rng.uniform(.5,1,n);r[0]=1.;q=r.copy();p=r.copy()
        elif typ==4:
            r=rng.uniform(0,1,n); d=10**rng.uniform(-6,-1)*rng.random(n)*np.minimum(r,1-r);q=r-d/2;p=r+d/2
        else:
            r=np.full(n,rng.uniform(.2,.99));r[0]=1;d=10**rng.uniform(-5,-.1)*rng.random(n)*r;q=r-d;p=r
        val,dat=pivotal(q,p,retall=True)
        rv,rdat=pivotal(q,p,True,True)
        cnt+=1
        if val>best[0]: best=(val,dict(q=q.tolist(),p=p.tolist(),lam=dat['lam'].tolist(),rank=dat['rank']))
        if rv>bestr[0]: bestr=(rv,dict(q=q.tolist(),p=p.tolist(),mixture=rdat['mixture'],lam=rdat['lam'].tolist(),rank=rdat['rank']))
        if val>.125001 or rv>.125001:
            print('VIOLATION',n,j,val,rv,'q',q,'p',p,flush=True)
            break
    out[n]=dict(full=best,restricted=bestr,count=cnt)
    print(n,out[n],'elapsed',time.time()-t,flush=True)
    with open('/mnt/data/kontorovich_research/scan_results.json','w') as f:json.dump(out,f,indent=2)
