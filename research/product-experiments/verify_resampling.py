"""Exact even-dimensional benchmark and biased-channel feasibility checks."""
from math import comb
from fractions import Fraction as F

def benchmark(n, gap):
    m = n//2
    integral = sum((-1)**j*comb(m-1,j)*gap**(2*j+1)/(n**(2*j)*(2*j+1)) for j in range(m))
    return F(comb(n,m),2**n)*integral
for n in (4,6,8):
    for delta in (F(1,4),F(1,2),F(3,4)):
        for rho in (F(1,4),F(1,2),F(3,4),F(1)):
            hi = (1 + rho*delta)/2
            lo = 1-hi
            dist = sum(comb(n,k)*abs(hi**k*lo**(n-k)-lo**k*hi**(n-k)) for k in range(n+1))/2
            assert dist == benchmark(n, n*delta*rho)
            for r in map(lambda i:F(i,8),range(9)):
                valid = 0 <= (lo-(1-rho)*r)/rho <= (hi-(1-rho)*r)/rho <= 1
                atom = min(r,1-r)
                assert valid == (rho >= (1-2*atom)/(2-delta-2*atom))
print('36 exact output distances and 324 bias-feasibility checks passed')
