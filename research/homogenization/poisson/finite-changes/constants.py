"""Check the analytic allowances using rational operations only."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from collections import Counter

assert __debug__
q = F(227, 6750)
assert 27*q == F(".908")
words = Counter((w.count(1), w.count(2)) for w in product(range(3), repeat=3))
assert words == {(3,0):1, (0,3):1, (2,1):3, (1,2):3, (1,1):6,
                 (2,0):3, (0,2):3, (1,0):3, (0,1):3, (0,0):1}
assert F(6553,65536) < F(".1") and F("4.4") < F(288359,65536)
assert F(288360,65536) < F("4.401") and F(".70711")**2 > F(1,2)
assert sum((F("4.4")**2/8)**i/factorial(i) for i in range(10)) > 1/(1-27*q)
assert 3*(32+F("4.401")*F("5.66")/2)+F(10,2**34) < 135
assert F("5.66")**2 > 32
tail = F(11,4)**135 / 2**321
assert tail < F("1e-36")
assert 3*(1+F("4.401")/2) < 10
e = tail + F(2*331**2,2**52) + F(1,2**31) + F(10,2**34)
assert e < F("1.2e-9")
assert 4*e + F(1,2**31) < F("1e-8")
assert 4*331*e < F("2e-6")

r, R, c = F("2.236"), F("2.237"), F(".708")
assert r*r < 5 < R*R and 2*c*c > 1
for t, U, L in [(1,2,2), (2,4,5), (4,16,30), (F("4.401"),45,150)]:
    b = 1+t/(4*r)
    m = 5-t*R/2
    assert m > 0 and t/(8*r**3) < F(".05")
    def curvature(j, slope, rate):
        return (j*slope)**2*min(2,c/(j*rate)) + F(j,20)
    for j in (1,2):
        assert 2*curvature(j,b,m) < U
    assert curvature(3,1,m)+curvature(3,b,5) < U
    cross = t/r*(1+6*b/(5-t*t/F(4)))
    assert 2*curvature(1,b,m)+cross < L
    print("t <=", t, "upper", U, "lower", L)
print("All rational checks passed.")
