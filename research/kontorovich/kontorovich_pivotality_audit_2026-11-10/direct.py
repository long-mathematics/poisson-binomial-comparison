import numpy as np,json,time,sys,os
from scipy.optimize import differential_evolution
from research import *
n=int(sys.argv[1]);kind=sys.argv[2] if len(sys.argv)>2 else 'fullpiv'
finite=len(sys.argv)<4 or sys.argv[3]!='tangent'; start=time.time()

# This is a direct optimization of the dual, not a proof and not a certified global maximum.
def obj(x):
    q=x[:n]
    p=q+(1-q)*x[n:2*n] if finite else q
    if kind.endswith('piv'):
        lam=x[2*n:] if finite else x[n:]
        beta,R,H=beta_rank(q,p);B=matrix(q,p)
        if kind=='fullpiv':support=.5*np.abs(lam@B).sum()
        else:support=np.max((lam@B)@setup(n)[3])
        return -(beta*np.sum(lam)-support)
    beta,R,H=beta_rank(q,p)
    d=p-q
    if H<1e-8:return 1.
    V=.5*np.abs(prod(p)-prod(q)).sum()
    W=np.max((prod(p)-prod(q))@setup(n)[3])
    if kind=='ratio':return V/H
    if kind=='wratio':return W/H
    if kind=='add':return -(H-V)/max(d)
    if kind=='wadd':return -(H-W)/max(d)

pop=int(os.environ.get('POP','8'));its=int(os.environ.get('ITS','150'));seed=int(os.environ.get('SEED','11'))
params=(3*n if finite else 2*n) if kind.endswith('piv') else 2*n
res=differential_evolution(obj,[(0,1)]*params,seed=seed,popsize=pop,maxiter=its,tol=1e-8,polish=True)
x=res.x;q=x[:n];p=q+(1-q)*x[n:2*n] if finite else q
val,dat=pivotal(q,p,False,True)
rval,rdat=pivotal(q,p,True,True)
beta,R,H=beta_rank(q,p);V=.5*np.abs(prod(p)-prod(q)).sum();W=np.max((prod(p)-prod(q))@setup(n)[3])
result=dict(n=n,kind=kind,finite=finite,value=res.fun,parameters=x.tolist(),q=q.tolist(),p=p.tolist(),
 fullpiv=val,subsetpiv=rval,rank=R,H=H,V=V,W=W,lam=dat['lam'].tolist(),mixture=rdat['mixture'],
 elapsed=time.time()-start,evaluations=res.nfev,seed=seed)
print(json.dumps(result,indent=2),flush=True)
with open(f'/mnt/data/kontorovich_research/direct_{n}_{kind}_{finite}_{seed}.json','w') as f:json.dump(result,f,indent=2)
