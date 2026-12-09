"""Independent exact replay of the four-coordinate example in RESEARCH_NOTE.md."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def binomial_tv(n, p, q):
    def mass(x, k):
        return comb(n, k) * x**k * (1-x)**(n-k)
    return sum(abs(mass(p, k)-mass(q, k)) for k in range(n+1)) / 2


p = [F(1, 2), F(2, 3), F(3, 5), F(3, 5)]
q = [F(0), F(1, 4), F(1, 4), F(1, 4)]
original = binomial_tv(4, sum(p)/4, sum(q)/4)
merged = []
for i, j in combinations(range(4), 2):
    or_loss = p[i]*p[j] - q[i]*q[j]
    and_loss = (1-q[i])*(1-q[j]) - (1-p[i])*(1-p[j])
    assert or_loss + and_loss == p[i] + p[j] - q[i] - q[j]
    for merge in (lambda a, b: a*b, lambda a, b: a+b-a*b):
        def mean(x):
            return (sum(x) - x[i] - x[j] + merge(x[i], x[j])) / 3
        merged.append(binomial_tv(3, mean(p), mean(q)))
assert len(merged) == 12 and max(merged) < original
print(f"Original distance {original}, maximum merged ratio {max(merged)/original}")


def tail_at_two(probabilities):
    masses = [F(1)]
    for probability in probabilities:
        updated = [F(0)]*(len(masses)+1)
        for k, mass in enumerate(masses):
            updated[k] += mass*(1-probability)
            updated[k+1] += mass*probability
        masses = updated
    return sum(masses[2:])


gap = tail_at_two(p) - tail_at_two(q)
assert original == F(239304917, 368640000)
assert max(merged)/original == F(18322135040, 19383698277)
assert gap == F(1577, 2400) and gap > original
print(f"Two-success tail gap {gap}")
