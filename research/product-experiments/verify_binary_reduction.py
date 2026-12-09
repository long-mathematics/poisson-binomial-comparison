"""Recovery check of Hahn compression and tied cells for finite product measures."""
from fractions import Fraction as F
from itertools import product

def total_variation(a, b):
    return sum(abs(x-y) for x,y in zip(a,b)) / 2

def product_law(rows):
    from math import prod
    return [prod(x) for x in product(*rows)]

def grouped(row):
    return (sum(row[:2]), sum(row[2:]))

p = [F(x, 12) for x in (4, 4, 1, 3)]
q = [F(x, 12) for x in (2, 2, 3, 5)]
assert all((x >= y) == (i < 2) for i, (x, y) in enumerate(zip(p, q)))
pp, qq = product_law([p,p]), product_law([q,q])
bits_p, bits_q = product_law([grouped(p)]*2), product_law([grouped(q)]*2)
loss = total_variation(pp, qq) - total_variation(bits_p, bits_q)
tied = F(0)
for i,j in product(range(2), repeat=2):
    if bits_p[2*i+j] == bits_q[2*i+j]:
        indices = [4*x+y for x,y in product(range(4),repeat=2) if (x//2,y//2) == (i,j)]
        tied += total_variation([pp[k] for k in indices],[qq[k] for k in indices])
assert loss >= tied > 0
print("Binary reduction and tied-cylinder contribution:", loss, tied)
