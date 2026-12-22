# Independent spot checks (not part of the proof). Needs numpy, scipy.
import numpy as np, itertools, math
from scipy.special import ndtr
from scipy.stats import poisson
rng=np.random.default_rng(3);c=.908
def tv(a,b,y):               # erasure exponents a,b and Gaussian signal y, by direct quadrature
    if y<=0: return 1-math.exp(-max(a,b))
    k=math.sqrt(y);t=np.linspace(-k-10,k+10,8001);f=lambda m:np.exp(-(t-m)**2/2)/math.sqrt(2*math.pi)
    return 1-np.minimum(math.exp(-a)*f(k),math.exp(-b)*f(-k)).sum()*(t[1]-t[0])
worst=(9,)
for it in range(2500):
    n=rng.integers(3,6);z=rng.integers(2,n);nu=n-z
    s=10**rng.uniform(-1.7,.24);w=rng.dirichlet(np.ones(nu)*rng.choice([.2,1,5]))*s*s
    h=s*rng.uniform(0,5);B=rng.choice([0,0,.1,1])*rng.random();A=B+h
    D=tv(A,B,s*s);H=0
    for word in itertools.combinations_with_replacement(range(nu+1),n):   # 0 = an erasure draw
        cnt=np.bincount(word,minlength=nu+1);p=math.factorial(n)/n**n*z**int(cnt[0])
        for q in cnt:p/=math.factorial(int(q))
        H+=p*tv(A*cnt[0]/z,B*cnt[0]/z,float(cnt[1:]@w))
    m=(D-c*H)/s*math.exp(B)
    worst=min(worst,(D/H,n,z,s,h/s,B))
print("Gaussian model: smallest D/H",worst); assert worst[0]>c
# actual Poisson lists, two one-sided sources and one large-rate source, H by brute force
def P(l,K):return poisson.pmf(np.arange(K),l) if l>0 else np.eye(1,K)[0]
w2=9
for it in range(60):
    r=rng.uniform(15,40);e=rng.normal()*.5;L=[[0,rng.random()*.5],[0,rng.random()*.5],[r,(math.sqrt(r)+e)**2]]
    if rng.random()<.5:L[1]=L[1][::-1]
    K=130;a=[P(x[0],K) for x in L];b=[P(x[1],K) for x in L]
    A=L[0][0]+L[1][0];Bb=L[0][1]+L[1][1]
    D=1-np.minimum(math.exp(-A)*a[2],math.exp(-Bb)*b[2]).sum()
    p=sum(a)/3;q=sum(b)/3;H=.5*np.abs(np.einsum('i,j,k',p,p,p)-np.einsum('i,j,k',q,q,q)).sum()
    w2=min(w2,D/H)
print("Poisson lists: smallest D/H",w2);assert w2>c
# Large X: s <= A/9 must imply the elementary inequality of Section 5
v=np.linspace(1e-6,.9202,400001);f=-np.log1p(-v)*(.7245*np.exp(-v)+.00695)/(.092*v);print("large-X threshold",f.max());assert f.max()<8.9
