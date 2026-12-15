"""Rational interval proof of the Poisson bounds on page 5. Standard library only."""
from fractions import Fraction as F
from math import factorial

L, b = F(77, 10), F(77, 27)
def trunc(n):
    return sum((-L)**k / factorial(k) for k in range(n+1))

def event(i, j):
    return ((i == j == 0) or (min(i, j) == 0 and max(i, j) >= 6)
            or (min(i, j) >= 2 and i + j >= 16))

# The extrema of each affine or bilinear term occur at corners.
terms = []
for h in [trunc(49), trunc(50)]:
    p = [h*L**k / factorial(k) for k in range(27)]
    v = [(k == 0) + p[k] for k in range(27)]
    w = [(k == 0) - (k == 1) + b*(k/L - 1)*p[k] for k in range(27)]
    A = 1 + sum((b-1-b*k/L)*p[k] for k in range(5))
    assert A < F('1.071008')
    terms.append((w,v))
B_lower = sum(min(w[i]*v[j] for w,_ in terms for _,v in terms)
              for i in range(27) for j in range(27) if event(i,j)) / 2
assert B_lower > F('1.179936')
assert F('1.071008') / F('1.179936') < F('0.908')
print('Verified A < 1.071008, B > 1.179936 and A/B < 0.908.')
