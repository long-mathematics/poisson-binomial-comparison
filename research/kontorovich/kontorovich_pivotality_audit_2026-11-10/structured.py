import numpy as np
from scipy.special import comb,betaincc
from scipy.optimize import linprog,minimize_scalar

def atoms(l,t,finite=True):
    k=np.arange(l+1)
    if finite:
        if t==1:return np.eye(1,l+1,l).ravel()
        return betaincc(k+1,l-k+1,t)/((l+1)*(1-t))
    return comb(l,k)*t**k*(1-t)**(l-k)

def value(n,m,t,restricted=False,finite=True):
    l=n-m;a=(m+l*t)/n
    if finite:
        beta=-np.expm1(n*np.log1p(-l*(1-t)/n))/(l*(1-t)) if t<1 else 1.
    else:
        k=np.arange(n); beta=np.max(comb(n-1,k)*a**k*(1-a)**(n-1-k))
    if restricted:
        coeff=[]
        for b in range(l+1):
            A=atoms(b,t,finite)
            C=np.r_[0,atoms(b-1,t,finite)] if b else np.zeros(1)
            coeff.extend(zip(m*A,b*C))
        sol=linprog([-beta*m,-beta*l,1],A_ub=np.c_[np.array(coeff),-np.ones(len(coeff))],b_ub=np.zeros(len(coeff)),bounds=[(0,1),(0,1),(0,None)],method='highs')
        return -sol.fun,sol.x
    A=atoms(l,t,finite)
    pk=atoms(l,t,False)
    if finite:
        C=-pk/(1-t);C[-1]+=1/(1-t)
    else:
        C=pk*(np.arange(l+1)-l*t)/(t*(1-t))
    rats=-m*A[C<0]/C[C<0]
    candidates=[(0,0),(1,0),(0,1),(1,1)]+[(min(1,1/r),min(1,r)) for r in rats if r>0]
    vals=[beta*(m*a+l*b)-np.maximum(m*a*A+b*C,0).sum() for a,b in candidates]
    j=np.argmax(vals)
    return vals[j],candidates[j]

if __name__=='__main__':
    import sys,json,time
    finite=len(sys.argv)<2 or sys.argv[1]!='tangent'
    restricted=len(sys.argv)>2 and sys.argv[2]=='restricted'
    out={};start=time.time()
    for n in range(2, int(__import__("os").environ.get("NMAX","30"))+1):
        best=(-1,None)
        for m in range(1,n):
            # Multistart one-dimensional search avoids a false assumption of unimodality.
            grid=np.linspace(.0001,.9999,15)
            vals=[value(n,m,t,restricted,finite)[0] for t in grid]
            for j in np.argsort(vals)[-2:]:
                a=grid[max(j-1,0)];b=grid[min(j+1,len(grid)-1)]
                res=minimize_scalar(lambda t:-value(n,m,t,restricted,finite)[0],bounds=(a,b),method='bounded',options={'xatol':1e-10})
                if -res.fun>best[0]:best=(-res.fun,dict(m=m,t=res.x,lam=value(n,m,res.x,restricted,finite)[1]))
        out[n]=best
        print(n,best,'seconds',time.time()-start,flush=True)
        if best[0]>.12500001:break
    name=f'/mnt/data/kontorovich_research/structured_{finite}_{restricted}.json'
    with open(name,'w') as f:json.dump(out,f,indent=2,default=lambda a:a.tolist())
