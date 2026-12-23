"""Exploration only. Direction (1,-b,-b) at (0,x,x), truncated at count 300."""
from math import exp,comb
def poisson(z):
    p=exp(-z)
    for k in range(301):
        yield k,p
        p*=z/(k+1)
def trial(x,b):
    def labelled(l):
        if not l:return 3.
        return sum(p*max(0,3-l+b*(k/x-l)) for k,p in poisson(l*x))
    D=labelled(2)
    Hlab=sum(comb(3,l)*2**l*labelled(l) for l in range(4))/27
    a=1+2*exp(-x)
    z=(1-2*b*exp(-x))/a
    Hp=a**3*max(0,3*z)
    for l in (1,2,3):
        for k,p in poisson(l*x):
            if k<l:continue
            prob=sum((-1)**i*comb(l,i)*((l-i)/l)**k for i in range(l+1))
            Hp+=comb(3,l)*2**l*a**(3-l)*prob*p*max(0,(3-l)*z+b*(k/x-l))
    print(x,b,'D/Hlab',D/Hlab,'D/H+',27*D/Hp)
for x,b in [(2,1),(1,1),(9.18,2.106),(9.18,9.18/(2*9.18-14))]:trial(x,b)
