import numpy as np,sys,json,time
from scipy.special import comb
from scipy.optimize import differential_evolution
from functools import lru_cache
from numpy.polynomial.legendre import leggauss
@lru_cache(None)
def basis(n):
 k=np.arange(n+1);return k,comb(n,k)
@lru_cache(None)
def quadrature(n):
 z,w=leggauss((n+1)//2);return (z+1)/2,w/2

def pmfs(n,p):
 k,c=basis(n);return c[None,:]*p[:,None]**k*(1-p[:,None])**(n-k)
def dpmfs(n,p):
 a=pmfs(n-1,p);return n*(np.pad(a,((0,0),(1,0)))-np.pad(a,((0,0),(0,1))))
def beta_value(n,a,b):
 z,w=quadrature(n);r=b+(a-b)*z
 # Gaussian integrates each homogeneous derivative exactly
 A=pmfs(n-1,r); vals=w@A
 return max(vals)
def oneboundary(A,B,beta,m,l):
 # Optimize dual on lambda_A=1, 0<=lambda_B<=1.
 w=np.abs(B);nz=w>1e-14
 if not np.any(nz):t=1.
 else:
  roots=-A[nz]/B[nz];ww=w[nz];idx=np.argsort(roots);roots=roots[idx];ww=ww[idx]
  level=.5*ww.sum()+beta*l
  if level>=ww.sum():t=1.
  else:t=np.clip(roots[np.searchsorted(np.cumsum(ww),level)],0,1)
 val=beta*(m+l*t)-.5*np.abs(A+t*B).sum()
 return val,(1.,t)
def evaluate(n,m,x,ret=False):
 l=n-m;qA,qB,sA,sB=x;pA=qA+(1-qA)*sA;pB=qB+(1-qB)*sB
 z,w=quadrature(n);rA=qA+z*(pA-qA);rB=qB+z*(pB-qB)
 beta=beta_value(n,(m*pA+l*pB)/n,(m*qA+l*qB)/n)
 A=np.einsum('t,ti,tj->ij',w,dpmfs(m,rA),pmfs(l,rB)).ravel()
 B=np.einsum('t,ti,tj->ij',w,pmfs(m,rA),dpmfs(l,rB)).ravel()
 v1,l1=oneboundary(A,B,beta,m,l);v2,l2=oneboundary(B,A,beta,l,m)
 val=max(0,v1,v2);lam=l1 if v1>=v2 else tuple(reversed(l2))
 if ret:return dict(n=n,m=m,q=[qA,qB],p=[pA,pB],beta=beta,value=val,lam=lam)
 return -val
if __name__=='__main__':
 n=int(sys.argv[1]);start=time.time();best=(-1,None)
 for m in range(1,n//2+1):
  res=differential_evolution(lambda x:evaluate(n,m,x),[(0,1)]*4,seed=3+n+m,popsize=8,maxiter=100,tol=1e-8,polish=True)
  val=-res.fun;data=evaluate(n,m,res.x,True)
  if val>best[0]:best=val,data
  print(m,data,'elapsed',time.time()-start,flush=True)
  if val>.1250001:break
 with open(f'/mnt/data/kontorovich_research/twogroup_{n}.json','w') as f:json.dump(best,f,indent=2)
