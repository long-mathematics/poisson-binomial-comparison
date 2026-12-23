"""Outward upper sums. Python 3, no dependencies."""
from fractions import Fraction as F
from math import factorial as fac,isqrt
def even(x,N,sign):
    return sum(sign**j*x**(2*j)/fac(2*j) for j in range(N+1))
def constants():
    x=F(143,100)
    # upper tail factor after first correction
    assert 1+x*x/20/(1-x*x/42)<F(113,100)
    assert 1+x*x/30/(1-x*x/56)<F(108,100)
    assert F(2,1)/F('3.14159')<F('.798')**2
    assert (F(1,4)-1/F('3.142')**2-F(1,12))/F('3.14159')**2<F('.0067')
    assert sum(F("11.5")**j/fac(j) for j in range(30))>50000
    # Gaussian tail and affinity at 2.2
    a=F(11,5)
    E=sum((a*a/2)**j/fac(j) for j in range(12))
    assert E>F(100,9)
    assert 1/(1-F('.798')/a/E)<F('1.04')
def check(m,dl,du):
    assert F('2.2')**2/m<F('1.43')**2
    # x = y/sqrt(m), 0..pi, add tail with weight K
    W=[F(j,32) for j in range(156)]
    d=[0]*155
    u=[0]*155
    R=10**12
    t=0
    N=512
    pref=F('.798')*(isqrt(m*R**2//1)+1)/R/N
    for k in range(1609):
        x=F(k,N)
        b=m*F(k+1,N)**2
        a=m*x*x
        c=even(x,8,-1)
        z=m*(1-c)
        assert z>=0
        att=1/sum(z**j/fac(j) for j in range(21))
        wt=pref*att*R
        t+=1+wt*(F(1,12)+F('.0067')*b/m)//m
        for i,(lo,hi) in enumerate(zip(W,W[1:])):
            A=b*(b+F('1.08')*hi)/(24*m)
            low=b/(24*m)*(1+F('.08')*hi/(a+hi))/(1+a*a/(48*m))
            cap=2/(a+lo) if a+lo else 1000
            high=min(cap,b*(b+F('1.28')*hi)/(72*m)*max(0,1-2/((b+hi)*(1+A))))
            d[i]+=1+wt*low//1
            u[i]+=1+wt*high//1
    D=max(F(v+t,R)/(1+w/3) for v,w in zip(d,W))
    U=max(F(v+t,R)/(1+w/3) for v,w in zip(u,W))+F(1,10**6)
    print(m,'errors in millionths, rounded up:',1+D*10**6//1,1+U*10**6//1,flush=True)
    assert D<F(dl) and U<F(du)
if __name__=='__main__':
    constants()
    check(F(3),'.048','.044')
    check(F('2.4'),'.062','.058')
