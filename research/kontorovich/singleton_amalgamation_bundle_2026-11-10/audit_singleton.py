#!/usr/bin/env python3
"""Diagnostics for the consolidated singleton draft, 10 November 2026.
These finite tests are not proofs. Dependencies: mpmath and sympy.
Run: python audit_singleton.py
"""
from fractions import Fraction as Q
from math import comb
import random
import time
import mpmath as mp
import sympy as sy
rng = random.Random(2026111011)

def frac():
    return Q(rng.randrange(1, 1000), 1000)

def kernel(k, d, j, z, c):
    return ((k+z+c)**(k-j-1)*(d+1-z-c)**(d+j+1)
            / ((k+z)**(k-1)*(d-z)**(d-1)))

def slope(k, d, j, z, c):
    L = (-j*(k+z)-(k-1)*c)/((k+z+c)*(k+z))
    L += (d-1)/(d-z)-(d+j+1)/(d+1-z-c)
    return kernel(k,d,j,z,c)*L

def overlap(n, p, q):
    return sum(min(Q(comb(n,i))*p**i*(1-p)**(n-i),
                   Q(comb(n,i))*q**i*(1-q)**(n-i)) for i in range(n+1))

def symbolic_checks():
    q,p,n,R,r,a,b=sy.symbols('q p n R r a b', positive=True)
    N=n+1
    L=(R-1)*n/(n*q+b)-(n-R+1)*n/(N-n*q-b)-(r-1)/q+(n-r)/(1-q)
    L0=-(R-1)*b/(q*(n*q+b))+(n*q-R-(n-R)*b)/((1-q)*(N-n*q-b))-(r-R)/(q*(1-q))
    H=(R-1)*n/(n*p+a)-(n-R+1)*n/(N-n*p-a)-(r-1)/p+(n-r)/(1-p)
    H0=(n*p-(R-2)*a)/(p*(n*p+a))+(n-R+1)*(1-a)/((1-p)*(N-n*p-a))+(R-1-r)/(p*(1-p))
    assert sy.factor(L-L0)==0 and sy.factor(H-H0)==0
    d,e,j=sy.symbols('d e j', positive=True)
    X=e*(e+1)/((j+2)*e-(d-1))-e+d
    Xp=-(j+1)/(j+2)-(d-1)*(d+j+1)/((j+2)*((j+2)*e-(d-1))**2)
    assert sy.factor(sy.diff(X,e)-Xp)==0
    z,k=sy.symbols('z k', positive=True)
    it=z/((k+z)*(d+1-z))-d*z/((d+1)*(k+z)*(d-z))+z*z/((d+1)*(d-z)*(d+1-z)*(k+z))
    assert sy.factor(it)==0
    print('Symbolic audit: both smooth-cell formulas, Claim J derivative, integral decomposition passed',flush=True)

def exact_cone(count=6000):
    for _ in range(count):
        k=rng.randint(1,14);d=rng.randint(1,14);j=rng.randrange(k)
        x=d*frac();y=k*frac();a=(x/d)**2*frac();b=a*frac()
        Fa=kernel(k,d,j,x,a);Fb=kernel(k,d,j,-y,b)
        da=slope(k,d,j,x,a)
        remainder=(x+y)*da-Fa+Fb
        bound=Q((j+1)*(j+2),2)*x*x*((d-x)/(k+x))**j
        assert remainder>=bound>0
        assert da>=slope(k,d,j,Q(0),Q(0))
        assert kernel(k,d,j,Q(0),a)<=kernel(k,d,j,Q(0),Q(0))
    print(f'Exact rational cone + quantitative remainder + anchor: {count} configurations passed',flush=True)

def exact_logmean_budget(count=10000):
    for _ in range(count):
        d=Q(rng.randrange(1,10001),100);h=frac();alpha=frac()
        e=d*(1+alpha*(1/h-1));delta=h*h*e
        D0=e*(e+1)-(e-delta)*(2*e-d+1)
        assert delta*e<=d*d
        assert D0<=(d+1)*h*e
    print(f'Exact rational logarithmic-mean budget: {count} configurations passed (real d>0)',flush=True)

def exact_singleton(count=8000):
    equalities=0
    for _ in range(count):
        n=rng.randint(1,12)
        p,q=sorted((Q(rng.randrange(21),20),Q(rng.randrange(21),20)),reverse=True)
        a,b=sorted((Q(rng.randrange(21),20),Q(rng.randrange(21),20)),reverse=True)
        U=(n*p+a)/(n+1);V=(n*q+b)/(n+1)
        S=overlap(n+1,U,V)-(1-a+b)*overlap(n,p,q)
        assert S>=0
        expected=((p==q and a==b) or (q==b==0 and p==a) or (p==a==1 and q==b))
        assert (S==0)==expected, (n,p,q,a,b,S,expected)
        equalities+=int(S==0)
    for n in range(1,13):
        for p in [Q(0),Q(1,7),Q(2,3),Q(1)]:
            assert overlap(n+1,p,Q(0))==(1-p)*overlap(n,p,Q(0))
            assert overlap(n+1,Q(1),p)==p*overlap(n,Q(1),p)
    print(f'Exact singleton and equality classification: {count} configurations passed; {equalities} equalities plus endpoint families',flush=True)

def tie_checks(count=1500):
    mp.mp.dps=90
    checked=0;lower=0;upper_only=0;newmin=mp.mpf('inf')
    for _ in range(count):
        n=rng.randint(2,rng.choice([12,100,2000]));k=rng.randint(1,n-1);d=n-k
        t=mp.power(10,rng.uniform(-5,1.6))/n
        p=-mp.expm1(-k*t)/(-mp.expm1(-n*t));q=mp.expm1(k*t)/mp.expm1(n*t)
        x=n*p-k;y=k-n*q;w=k+x;v=k-y;delta=d-x;e=d+y;S=x+y
        assert delta*e<=d*d
        D0=e*(e+1)-S*(d+1+2*y)
        assert t*D0<=(d+1)*S/k
        ell=lambda r,W:r*mp.log(W)+(n+1-r)*mp.log(n+1-W)
        cap=(x/d)**2
        assert ell(k,w+cap)<=ell(k,v)
        a=min(cap,y*t*w/(d+1))*mp.mpf(str(rng.uniform(0,0.2)));b=a*mp.mpf(str(rng.uniform(0,1)))
        U=(w+a)/(n+1);V=(v+b)/(n+1)
        cross=(n+1)*mp.log((1-V)/(1-U))/(mp.log(U/V)+mp.log((1-V)/(1-U)))
        R=int(mp.ceil(cross))
        if R<=k:
            R=rng.randint(R,k);j=k-R
            Fa=kernel(k,d,j,x,a);Fb=kernel(k,d,j,-y,b)
            left=Fa-Fb-S*slope(k,d,j,-y,b)
            right=S*slope(k,d,j,x,a)-Fa+Fb
            assert left>=0 and right>0
            bound=mp.mpf((j+1)*(j+2))/2*x*x*(delta/w)**j
            assert right>=bound
            newmin=min(newmin,right/(abs(Fa)+abs(Fb)))
            lower+=1;upper_only+=int(R>int(mp.ceil(cross)))
        checked+=1
    print(f'90-digit ties: {checked} harmonic/quadratic/log-mean checks; {lower} two-sided support checks, including {upper_only} inactive one-sided ranks',flush=True)
    print('Minimum sampled normalized XS-right slack:',mp.nstr(newmin,12),flush=True)


def reset_and_unordered(reset_count=3000, unordered_count=4000):
    for _ in range(reset_count):
        n=rng.randint(1,12);ell=rng.randint(1,8);N=n+1
        p,q=sorted((Q(rng.randrange(21),20),Q(rng.randrange(21),20)),reverse=True)
        a,b=sorted((Q(rng.randrange(21),20),Q(rng.randrange(21),20)),reverse=True)
        eta=a-b;U=(n*p+a)/N;V=(n*q+b)/N
        omega=overlap(ell,p,q)
        reserve=(1-eta/N)**ell*omega+((1-eta)/N)**ell*(1-omega)
        assert overlap(ell,U,V)>=reserve
    for _ in range(unordered_count):
        n=rng.randint(1,12)
        p,q,a,b=(Q(rng.randrange(21),20) for _ in range(4))
        S=overlap(n+1,(n*p+a)/(n+1),(n*q+b)/(n+1))-(1-abs(a-b))*overlap(n,p,q)
        expected=(p==q and a==b) or (p==a and q==b and (min(p,q)==0 or max(p,q)==1))
        assert S>=0 and ((S==0)==expected)
    print(f'Exact reset-reserve checks: {reset_count}; unordered singleton/equality checks: {unordered_count}; all passed',flush=True)

def direct_curvature(target=100):
    mp.mp.dps=90
    def tie(n,k,t):
        return -mp.expm1(-k*t)/(-mp.expm1(-n*t)), mp.expm1(k*t)/mp.expm1(n*t)
    def atom(n,r,p):
        return comb(n,r)*p**r*(1-p)**(n-r)
    def tail(n,r,p):
        return sum(atom(n,i,p) for i in range(r,n+1))
    done=0;maxerr=mp.mpf(0)
    while done<target:
        n=rng.randint(2,20);k=rng.randint(1,n-1);d=n-k
        t=mp.power(10,rng.uniform(-2,1))/n
        a=mp.mpf(str(rng.random()));b=a*mp.mpf(str(rng.random()))
        if rng.randrange(3)==0:b=mp.mpf(0)
        p,q=tie(n,k,t);U=(n*p+a)/(n+1);V=(n*q+b)/(n+1)
        cross=(n+1)*mp.log((1-V)/(1-U))/(mp.log(U/V)+mp.log((1-V)/(1-U)))
        R=int(mp.ceil(cross))
        if R==k+1 or abs(cross-round(cross))<mp.mpf('1e-8'):continue
        def A(s):
            ps,qs=tie(n,k,s)
            return tail(n,k+1,ps)-tail(n,k+1,qs)
        def D(s):
            ps,qs=tie(n,k,s)
            return tail(n+1,R,(n*ps+a)/(n+1))-tail(n+1,R,(n*qs+b)/(n+1))
        A1,A2=mp.diff(A,t),mp.diff(A,t,2)
        D1,D2=mp.diff(D,t),mp.diff(D,t,2)
        curv=(D2*A1-D1*A2)/A1**3
        C=atom(n,k,p)
        assert abs(A1/(k*d*C)-1)<mp.mpf('1e-65')
        if R>k+1:
            kk,pp,qq,aa,bb,RR=n-k,1-q,1-p,1-b,1-a,n+2-R
        else:
            kk,pp,qq,aa,bb,RR=k,p,q,a,b,R
        dd=n-kk;j=kk-RR;x=n*pp-kk;y=kk-n*qq;S=x+y
        K=mp.mpf(comb(n,RR-1))/comb(n,kk)*(mp.mpf(n)/(n+1))**n
        Phi=(y*kernel(kk,dd,j,x,aa)+x*kernel(kk,dd,j,-y,bb))/S
        err=abs(D1/C-K*Phi)/(abs(D1/C)+abs(K*Phi))
        assert err<mp.mpf('1e-65')
        maxerr=max(maxerr,err)
        budget=K*mp.mpf((j+1)*(j+2))/2/(kk*dd)**2/C*x*x*y*y*(kk+x)*(dd-x)/S**3*((dd-x)/(kk+x))**j
        assert curv>=budget>0
        done+=1
    print(f'Independent direct-tail curvature and quantitative curvature budget: {target} cases passed',flush=True)
    print('Maximum relative derivative-ratio error:',mp.nstr(maxerr,6),flush=True)

if __name__=='__main__':
    start=time.monotonic()
    symbolic_checks();exact_logmean_budget();exact_cone();exact_singleton();tie_checks();reset_and_unordered();direct_curvature()
    print('All consolidation checks passed. Diagnostics only.',flush=True)
    print(f'Elapsed seconds: {time.monotonic()-start:.2f}',flush=True)
