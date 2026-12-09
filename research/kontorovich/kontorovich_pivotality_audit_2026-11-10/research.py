"""Finite-gap tests of the proposed pivotality lemma. All numerics are diagnostics."""
import numpy as np
from functools import lru_cache
from scipy.optimize import linprog
from scipy.special import comb
from numpy.polynomial.legendre import leggauss

@lru_cache(None)
def setup(n):
    bits=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(float)
    z,w=leggauss((n+1)//2)
    z=(z+1)/2; w=w/2
    masks=bits[1:]
    counts=bits@masks.T
    tests=[]; labels=[]
    for j,mask in enumerate(masks):
        size=int(mask.sum())
        for k in range(1,size+1):
            tests.append(counts[:,j]>=k)
            labels.append((j+1,k))
    return bits,z,w,np.array(tests,dtype=float).T,labels

def prod(r):
    bits,*_=setup(len(r))
    return np.prod(np.where(bits,r,1-r),axis=1)

def beta_rank(q,p):
    n=len(q); a=np.mean(p); b=np.mean(q)
    if a-b>1e-6:
        pm=comb(n,np.arange(n+1))*a**np.arange(n+1)*(1-a)**(n-np.arange(n+1))
        qm=comb(n,np.arange(n+1))*b**np.arange(n+1)*(1-b)**(n-np.arange(n+1))
        tails=np.cumsum((pm-qm)[::-1])[::-1][1:]
        R=int(np.argmax(tails))+1
        return float(tails[R-1]/(n*(a-b))),R,float(tails[R-1])
    # Exact-degree Gaussian integration avoids cancellation near the diagonal.
    _,z,w,_,_=setup(n)
    rr=b+z*(a-b)
    beta=np.array([comb(n-1,k)*np.dot(w,rr**k*(1-rr)**(n-1-k)) for k in range(n)])
    R=int(np.argmax(beta))+1
    return float(beta[R-1]),R,float(beta[R-1]*np.sum(p-q))

def matrix(q,p):
    n=len(q); bits,z,w,_,_=setup(n)
    params=q[None,:]+z[:,None]*(p-q)[None,:]
    atom_factors=np.where(bits[None,:,:],params[:,None,:],1-params[:,None,:])
    B=np.empty((n,1<<n))
    for i in range(n):
        B[i]=(2*bits[:,i]-1)*np.dot(w,np.prod(np.delete(atom_factors,i,axis=2),axis=2))
    return B

def pivotal(q,p,restricted=False,retall=False):
    q=np.asarray(q,float); p=np.asarray(p,float); n=len(q)
    beta,R,H=beta_rank(q,p)
    B=matrix(q,p)
    if not restricted:
        # z_i >= beta - B_i f
        sol=linprog(np.r_[np.zeros(1<<n),np.ones(n)],
            A_ub=np.c_[-B,-np.eye(n)],b_ub=-beta*np.ones(n),
            bounds=[(0,1)]*(1<<n)+[(0,None)]*n,method='highs')
        assert sol.success,sol.message
        if retall:
            f=sol.x[:1<<n]
            return sol.fun,dict(beta=beta,rank=R,H=H,f=f,influences=B@f,
                lam=-sol.ineqlin.marginals,B=B)
        return sol.fun
    # LP for mixing all deterministic subset thresholds.
    tests=setup(n)[3]; A=B@tests; m=A.shape[1]
    sol=linprog(np.r_[np.zeros(m),np.ones(n)],
        A_ub=np.c_[-A,-np.eye(n)],b_ub=-beta*np.ones(n),
        A_eq=np.array([np.r_[np.ones(m),np.zeros(n)]]),b_eq=[1],
        bounds=[(0,None)]*(m+n),method='highs')
    assert sol.success,sol.message
    if retall:
        return sol.fun,dict(beta=beta,rank=R,H=H,
            influences=A@sol.x[:m],lam=-sol.ineqlin.marginals,
            mixture=[(setup(n)[4][j],x) for j,x in enumerate(sol.x[:m]) if x>1e-8],B=B)
    return sol.fun

if __name__=='__main__':
    for n in range(2,9):
        q=np.r_[1.,np.repeat(.5,n-1)]; p=q.copy()
        print(n,pivotal(q,p),pivotal(q,p,True),flush=True)
    for eps in [.1,.001,1e-7]:
        q=np.array([1-2*eps,.5]); p=np.array([1.,.5+eps])
        print('sharp',eps,pivotal(q,p,retall=True),flush=True)
