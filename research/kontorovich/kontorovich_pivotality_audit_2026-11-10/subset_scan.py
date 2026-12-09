"""Compute the exact finite family of subset-count tests (floating arithmetic)."""
import numpy as np,json,time
from scipy.special import comb
from numpy.polynomial.legendre import leggauss

def subset_distribution(p):
    n=len(p);out=np.zeros((1<<n,n+1));out[0,0]=1
    for j,t in enumerate(p):
        k=1<<j;block=out[:k,:j+1]
        out[k:2*k,:j+1]+=(1-t)*block
        out[k:2*k,1:j+2]+=t*block
    return out

def best_subset_test(p,q):
    dif=subset_distribution(p)-subset_distribution(q)
    tails=np.cumsum(dif[:,::-1],axis=1)[:,::-1]
    tails[:,0]=0
    flat=np.argmax(tails);mask,k=np.unravel_index(flat,tails.shape)
    return float(tails[mask,k]),int(mask),int(k)

def pmf_product(p):
    out=np.array([1.])
    for t in p:out=np.r_[out*(1-t),out*t]
    return out

def homogeneous(p,q):
    n=len(p);a=np.mean(p);b=np.mean(q);k=np.arange(n+1)
    if a-b>=1e-6:
        diff=comb(n,k)*(a**k*(1-a)**(n-k)-b**k*(1-b)**(n-k))
        return float(np.max(np.cumsum(diff[::-1])[::-1][1:]))
    z,w=leggauss((n+1)//2);t=b+(a-b)*(z+1)/2;k=np.arange(n)
    atoms=comb(n-1,k)*t[:,None]**k*(1-t[:,None])**(n-1-k)
    return float(np.sum(p-q)*np.max(w@atoms/2))

if __name__=='__main__':
    rng=np.random.default_rng(11102026);out={};start=time.time()
    for n in list(range(2,15))+[16]:
        ntests=100 if n<=14 else 50
        record=dict(tests=ntests,min_W_over_H=1.,max_additive_defect=0.)
        for j in range(ntests):
            mode=j%5
            if mode==0:
                pq=rng.random((2,n));q=pq.min(axis=0);p=pq.max(axis=0)
            elif mode==1:
                pq=rng.beta(.25,.25,(2,n));q=pq.min(axis=0);p=pq.max(axis=0)
            elif mode==2:
                r=np.full(n,1-1/(2*(n-1)));r[0]=1
                v=np.r_[1-(n-1)*(1-r[1]),np.repeat(r[1]*(1-r[1]),n-1)]
                eps=10**rng.uniform(-5,-.7);p=r;q=p-eps*v
            elif mode==3:
                r=rng.beta(.3,.3,n);d=10**rng.uniform(-5,-1)*rng.random(n)*np.minimum(r,1-r)
                q=r-d/2;p=r+d/2
            else:
                r=np.full(n,rng.uniform(.05,.95));d=10**rng.uniform(-4,-.5)*rng.random(n)*min(r[0],1-r[0]);q=r-d/2;p=r+d/2
            W,mask,k=best_subset_test(p,q);H=homogeneous(p,q);D=max(p-q)
            if H>1e-12:
                record['min_W_over_H']=min(record['min_W_over_H'],W/H)
                record['max_additive_defect']=max(record['max_additive_defect'],(H-W)/D)
            if W+1e-10<8*H/9 or H-W>D/8+1e-10:
                record['violation']=dict(p=p.tolist(),q=q.tolist(),W=W,H=H,D=D)
                break
        out[n]=record;print(n,record,'elapsed',time.time()-start,flush=True)
    with open('/mnt/data/kontorovich_research/subset_scan_results.json','w') as f:json.dump(out,f,indent=2)
