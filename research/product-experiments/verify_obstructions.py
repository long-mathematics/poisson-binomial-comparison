"""Finite rational checks for both archived 8/9 obstructions."""
from fractions import Fraction as F
from itertools import product

def pair(p, q):
    return [x*y for x,y in product(p,q)]
def tv(p, q):
    return sum(abs(x-y) for x,y in zip(p,q))/2
def average(p, q):
    return [(x+y)/F(2) for x,y in zip(p,q)]

for n in range(2,18):
    e = F(1,n)
    p, r = [e,1-e,0], [F(1),0,0]
    q, s = [0,F(1),0], [1-e,0,e]
    pp, qq = average(p,r), average(q,s)
    assert tv(pair(p,r), pair(q,s)) == e
    assert tv(pair(pp,pp), pair(qq,qq)) == e*(3-e)/2
p, r = [F(3,4),F(1,4)], [F(1,2)]*2
q = [F(1),F(0)]
pp, qq = average(p,r), average(q,r)
a,b = pair(p,r), pair(q,r)
assert max(sum(a[1:])-sum(b[1:]), a[3]-b[3]) == F(1,8)
assert tv(a,b) == F(1,4)
assert tv(pair(pp,pp),pair(qq,qq)) == F(11,64)
print("Both strengthenings fail in the recorded finite examples")
