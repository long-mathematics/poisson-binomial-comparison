import sys,time,json
import numpy as np
from scipy.optimize import differential_evolution, minimize
from research import *

n=int(sys.argv[1]) if len(sys.argv)>1 else 3
kind=sys.argv[2] if len(sys.argv)>2 else 'piv'
finite=len(sys.argv)>3 and sys.argv[3]=='finite'
t=time.time(); evaluations=0

def unpack(x):
    if finite:
        q=x[:n]; p=q+(1-q)*x[n:]
    else:
        q=x[:n];p=q
    return q,p

def objective(x):
    global evaluations
    evaluations+=1
    q,p=unpack(x)
    if kind=='piv':
        return -pivotal(q,p,True)
    elif kind=='ratio':
        beta,R,H=beta_rank(q,p); B=matrix(q,p); A=B@setup(n)[3]
        if finite:
            d=p-q
            return (np.max(d@A)/H) if H>1e-12 else 1.0
        # min over nonnegative directions, normalized sum=1
        m=A.shape[1]
        sol=linprog(np.r_[np.zeros(n),1.], A_ub=np.c_[A.T,-np.ones(m)],b_ub=np.zeros(m),
            A_eq=[np.r_[np.ones(n),0.]],b_eq=[1],bounds=[(0,None)]*(n+1),method='highs')
        return sol.fun/beta
    elif kind=='add':
        beta,R,H=beta_rank(q,p); B=matrix(q,p);A=B@setup(n)[3]
        d=p-q
        return -(H-np.max(d@A))/np.max(d) if np.max(d)>1e-12 else 0.

res=differential_evolution(objective,[(0,1)]*(2*n if finite else n),seed=512+n,
    maxiter=130,popsize=10,tol=1e-9,polish=True)
q,p=unpack(res.x)
value,detail=pivotal(q,p,True,True)
result=dict(n=n,kind=kind,finite=finite,value=res.fun,parameters=res.x.tolist(),q=q.tolist(),p=p.tolist(),
    pivotal=value,lam=detail['lam'].tolist(),mixture=detail['mixture'],rank=detail['rank'],beta=detail['beta'],
    elapsed=time.time()-t,evaluations=evaluations,success=res.success)
print(json.dumps(result,indent=2),flush=True)
with open(f'/mnt/data/kontorovich_research/opt_{n}_{kind}_{finite}.json','w') as f:json.dump(result,f,indent=2)
