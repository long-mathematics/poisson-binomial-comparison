import numpy as np,itertools as it
from scipy.optimize import differential_evolution
from math import factorial
def score(x,n,lin=False):
 # four active, n >=4
 a,b=x.reshape(2,4,-1)
 p=b/(a+b)
 D=np.zeros(a.shape[1]);H=D.copy()
 for v,k,w in pots[n]:
  prob=np.prod(p**v*(1-p)**k,axis=0)
  if lin:diff=abs((a*v-b*k).sum(axis=0))
  else:diff=abs(np.prod((1+a)**v*(1-b)**k,axis=0)-np.prod((1-a)**v*(1+b)**k,axis=0))/2
  if np.all(v+k==1):D+=prob*diff
  H+=w*prob*diff
 return -H/D
def combos(n,l):
 if l==1:
  yield (n,);return
 for i in range(n+1):
  for j in combos(n-i,l-1):yield (i,)+j
pots={}
if __name__=='__main__':
 for n in [4,5,6]:
  pots[n]=[]
  for co in combos(n,9):
   m=co[-1]
   if n==4 and m:continue
   v=np.array(co[:4])[:,None];k=np.array(co[4:8])[:,None]
   pots[n].append((v,k,factorial(n)*(n-4)**m/np.prod([factorial(z) for z in co])/n**n))
  for lin in [True,False]:
   for seed in range(2):
    def fun(x):return score(np.exp(x),n,lin)
    res=differential_evolution(fun,[(-13.,0.)]*8,popsize=7,maxiter=54,polish=False,vectorized=True,updating='deferred',seed=seed)
    print(n,lin,res.fun,np.exp(res.x),flush=True)
