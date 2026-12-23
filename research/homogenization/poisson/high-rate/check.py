# Independent check by enumeration (floating point, not part of the proof): D, Psi, H_lab for Poisson lists, n=2,3.
import numpy as np, itertools, math
from scipy.stats import poisson, skellam
from scipy.optimize import minimize
rng=np.random.default_rng(4)
def outer(v):
    a=v[0]
    for b in v[1:]:a=np.multiply.outer(a,b)
    return a
def phi(l,m):
    if not len(l):return 0.
    k=[np.arange(max(0,int(min(a,b)-9*np.sqrt(min(a,b)))),int(max(a,b)+9*np.sqrt(max(a,b))+12)) for a,b in zip(l,m)]
    return .5*abs(outer([poisson.pmf(j,a) for j,a in zip(k,l)])-outer([poisson.pmf(j,b) for j,b in zip(k,m)])).sum()
def psi(l,m):
    k=[np.arange(-c,c+1) for c in [int(abs(a-b)/2+9*np.sqrt((a+b)/2)+9) for a,b in zip(l,m)]]
    return .5*abs(outer([skellam.pmf(j,a/2,b/2) for j,a,b in zip(k,l,m)])-outer([skellam.pmf(j,b/2,a/2) for j,a,b in zip(k,l,m)])).sum()
def test(l,m):
    n=len(l);D=phi(l,m);H=E=0;worst=0
    for w in itertools.combinations_with_replacement(range(n),n):
        c=np.bincount(w,minlength=n);p=math.factorial(n)/n**n/np.prod([math.factorial(int(q)) for q in c]);i=c>0
        a=phi(c[i]*l[i],c[i]*m[i]);b=psi(c[i]*l[i],c[i]*m[i]);H+=p*a;E+=p*b;worst=max(worst,a/b)
    P=psi(l,m);R=np.sqrt(l*m).min()
    assert E<=P+1e-9 and P<=D+1e-9 and worst<=1+.26/R and H<=(1+.26/R)*D
    return H/D,worst,R
def lists(z,n):
    g=2.5+z[:n]**2;h=z[n:];return g*np.exp(h),g*np.exp(-h)
bh=bw=0
for n,N in [(2,150),(3,25)]:
    for _ in range(N):
        z=np.concatenate([rng.random(n)*2.5*rng.random(),rng.normal(size=n)*10**rng.uniform(-2,-.2)])
        a,b,R=test(*lists(z,n));bh=max(bh,a);bw=max(bw,b)
f=lambda z:-test(*lists(z,2))[0] if 1e-3<abs(z[2:]).max()<1.2 and abs(z[:2]).max()<4 else 0
for _ in range(6):
    r=minimize(f,np.concatenate([rng.random(2),rng.normal(size=2)*.2]),method='Nelder-Mead',options=dict(maxfev=200));bh=max(bh,-r.fun)
print("all inequalities hold; largest H_lab/D %.5f, largest Phi/Psi %.5f (bound at R=5/2: 1.104)"%(bh,bw))
