"""Exact rational bounds for the one-variable estimate in the diffuse case."""
from math import factorial
from fractions import Fraction as F

def exp_upper(t):
    # Upper bound for exp(-t) at 0 <= t <= 4 by Taylor's theorem.
    assert 0 <= t <= 4
    s = F(1)
    for j in range(24, 0, -1):
        s = 1 - t*s/j
    return s

def exp_down(t):
    # Round the argument down so that the next Taylor calculation stays small.
    return F(t*10**9 // 1, 10**9)

def u(x):
    return 1 + x*(F(4,3) + F(4,5)*x + F(24,35)*x*x)**2

def d(x):
    return x/6 - x*x/24

def check():
    end = F(47,100)
    s = 1 - exp_upper(end)
    assert u(end) < F('2.63') and d(end) < F('.07')
    assert end-2*s*s < F('.19')
    assert (exp_upper(8*end)+exp_upper(8*exp_down(s)))/(1-exp_upper(8*end)) < F('.076')
    # (1+x+6x^2/5)^2 >= (exp(4x)-1)/(4x) at the endpoint
    lower = exp_upper(4*end) - (4*end)**24 / factorial(24)
    assert lower > 0
    assert lower * (1 + 4*end*(1+end+F(6,5)*end**2)**2) > 1
    # First interval uses 1-exp(-8x) >= 8x/(1+8x).
    assert F('.01') * u(F('.01')) * F('1.08')/2 < F('.076')
    best = 0
    for i in range(100,4700):
        lo, hi = F(i,10000), F(i+1,10000)
        a = exp_upper(8*lo)
        b = exp_upper(8*exp_down(1-exp_upper(lo)))
        bound = 4*hi**2*u(hi)*(F(1,2)-d(lo))*(a+b)/(1-a)
        assert bound < F('.076')
        best = max(best, bound)
    print('4600 intervals passed, largest rational upper bound rounded up to 8 places:',
          float(-(-best*10**8//1))/10**8)

if __name__ == '__main__':
    check()
