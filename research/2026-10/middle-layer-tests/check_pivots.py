"""Check the threshold feasibility interval and sparse primal/dual equalities."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, prod


def masses(profile):
    law = [F(1)]
    for p in profile:
        new = [F(0)] * (len(law) + 1)
        for j, q in enumerate(law):
            new[j] += q * (1 - p)
            new[j + 1] += q * p
        law = new
    return law


def check_threshold(r, k):
    n = len(r)
    p = F(k, n)
    bound = comb(n-1, k-1) * p**(k-1) * (1-p)**(n-k)
    low, high = F(0), F(1)
    for i in range(n):
        law = masses(r[:i] + r[i+1:])
        a, b = law[k-1:k+1]
        if a > b:
            low = max(low, (bound - b) / (a - b))
        elif a < b:
            high = min(high, (bound - b) / (a - b))
        else:
            assert a >= bound
    assert low <= high, (r, k, low, high)


def check_sparse(r):
    n, a, total = len(r), r[0], sum(r)
    d = 1-a-sum(p*(p-a) for p in r[1:])
    if d == 0:
        assert r[-1] == 1
        return
    target = prod(1-p for p in r) / d
    weights = [(1-a)*(1-total+a)/d] + [p*(1-p)/d for p in r[1:]]
    singleton = [F(1)] + [1-(1-p)*(p-a)/d for p in r[1:]]
    assert sum(weights) == 1 and all(0 <= x <= 1 for x in singleton)
    influences = [F(0)] * n
    positive_mass = F(0)
    for bits in product(range(2), repeat=n):
        value = F(0) if not any(bits) else singleton[bits.index(1)] if sum(bits)==1 else F(1)
        score = F(0)
        for i in range(n):
            coefficient = prod((p if bit else 1-p) for j,(bit,p) in enumerate(zip(bits,r)) if j!=i)
            signed = coefficient if bits[i] else -coefficient
            influences[i] += signed * value
            score += signed * weights[i]
        positive_mass += max(0, score)
    assert influences == [target]*n and positive_mass == target
    return target


integer = sparse = 0
grid = [F(i, 6) for i in range(7)]
for n in range(2, 7):
    for r in combinations_with_replacement(grid, n):
        s = sum(r)
        if s.denominator == 1 and 1 <= s < n:
            check_threshold(r, int(s))
            integer += 1
        if s <= 1:
            check_sparse(r)
            sparse += 1
assert check_sparse((F(1,5), F(7,20), F(7,20))) == F(338,695)
assert check_sparse((F(0), F(9,20), F(9,20))) == F(121,238)
print(f"{integer} integer-mean profiles, {sparse} sparse profiles and two fixed-mean witnesses")
