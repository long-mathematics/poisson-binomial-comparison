"""Exact finite experiments for Bernoulli-product total variation."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def mass(p,x):
    return prod(t if bit else 1-t for t,bit in zip(p,x))


def tv(p,q):
    return sum(abs(mass(p,x)-mass(q,x)) for x in product((0,1),repeat=len(p)))/2


def verify_remainder(p,q):
    n=len(q); d=sum(p)-sum(q); r=[(a+b)/2 for a,b in zip(p,q)]
    bound=((1+d/n)**n-(1-d/n)**n)/2-d
    total=0
    for x in product((0,1),repeat=n):
        value=(mass(p,x)-mass(q,x))/2
        base=mass(r,x)
        first=sum(base*(a-b)/2*(1/t if bit else -1/(1-t))
                  for a,b,t,bit in zip(p,q,r,x))
        total+=abs(value-first)
    assert total<=bound


if __name__=="__main__":
    for j in range(1,32):
        e=Q(j,32);p=[Q(1),e];q=[1-e,Q(0)]
        labeled=sum(tv([p[i],p[j]],[q[i],q[j]]) for i,j in product(range(2),repeat=2))/4
        assert tv(p,q)==e and labeled==(3*e-e**2)/2
    pairs=[(Q(a,5),Q(b,5)) for a,b in ((2,1),(4,1),(4,2))]
    for n in range(1,6):
        for data in product(pairs,repeat=n):
            p,q=zip(*data)
            verify_remainder(p,q)
    p1,q1=Q('0.5524463386'),Q('0.3084610536')
    p=[p1]+[(Q(3,2)-p1)/2]*2
    q=[q1]+[(Q(9,10)-q1)/2]*2
    assert tv(p,q)<tv([Q(1,2)]*3,[Q(3,10)]*3)
    print("31 labeled comparisons, 363 remainder inequalities and one strict interior counterexample passed.")
