"""Numerical illustrations for the Bernoulli projection note. Not part of the proofs. Requires NumPy and SciPy."""
import numpy as np
from itertools import product
from scipy.optimize import minimize_scalar
from scipy.stats import binom, poisson

C2 = .907678205

def rho(n):
    k = n - 1
    if n == 2:
        return 8 / 9
    g = lambda z: (1 - z/k)**k / ((1 - z*z/k) * (1 - z/n)**k)
    return minimize_scalar(g, bounds=(0, .6), method='bounded', options=dict(xatol=1e-12)).fun

def tv(ps, qs):
    a, b = ps[0], qs[0]
    for x, y in zip(ps[1:], qs[1:]):
        a, b = np.multiply.outer(a, x), np.multiply.outer(b, y)
    return np.abs(a - b).sum() / 2

def laws(rates, size):
    return [poisson.pmf(np.arange(size), r) for r in rates]

def distances(la, mu, size=26):
    P, Q = laws(la, size), laws(mu, size)
    n = len(la)
    return tv(P, Q), tv([sum(P)/n]*n, [sum(Q)/n]*n)

def coverage(la, mu):
    n = len(la); size = {3: 26, 4: 18, 5: 13}[n]
    p, q = sum(laws(la, size))/n, sum(laws(mu, size))/n
    H = tv([p]*n, [q]*n); r = rho(n)
    zero = r * abs(p[0]**n - q[0]**n) / H
    best = zero; i = np.arange(n)
    order = np.argsort(-(p / np.maximum(q, 1e-300)))
    for j in range(1, size):
        a, b = min(p[order[:j]].sum(), 1), min(q[order[:j]].sum(), 1)
        t = max(r*abs(a**n - b**n), r*abs((1-a)**n - (1-b)**n),
                (r if n == 3 else 8/9) * np.max(np.abs(binom.sf(i, n, a) - binom.sf(i, n, b))))
        best = max(best, t / H)
    return zero >= C2, best >= C2

def condition(la, mu):
    n = len(la); p, q = sum(laws(la, 40))/n, sum(laws(mu, 40))/n
    if p[0] < q[0]:
        p, q = q, p
    return bool((p[0]**(n-1)*p[1:] <= q[0]**(n-1)*q[1:]).all())

if __name__ == '__main__':
    print('rho_n', {n: round(float(rho(n)), 8) for n in (2, 3, 4, 5, 10)})
    assert rho(3) > .92495 > C2
    la, mu = (0, .1, .2), (1.1, .8, .1)
    assert condition(la, mu)
    D, H = distances(la, mu); print('example D/H %.4f' % (D/H)); assert D >= rho(3)*H
    grid = np.arange(0, 13) / 10; low = (9,)
    for v in product(grid, repeat=6):
        la, mu = v[:3], v[3:]
        if list(zip(la, mu)) != sorted(zip(la, mu)):
            continue
        s = [x - y for x, y in zip(la, mu)]
        if not (max(s) > 0 > min(s)) or sorted(la) == sorted(mu):
            continue
        if condition(la, mu):
            D, H = distances(la, mu, 12)
            low = min(low, (D/H, tuple(map(float, la)), tuple(map(float, mu))))
    print('smallest D/H on the grid', low)
    R = np.random.default_rng(0)
    for n in (3, 4, 5):
        for hi in (.5, 1, 2.5):
            c = np.zeros(2); m = 0
            while m < (1000 if n < 5 else 300):
                la = R.uniform(0, hi, n) * R.integers(0, 2, n)**R.integers(0, 2)
                mu = R.uniform(0, hi, n)
                if abs(np.sign(la - mu).sum()) == n:
                    continue
                c += coverage(la, mu); m += 1
            print('n=%d r=%.1f mixed lists: zero %.0f%% any %.0f%%' % ((n, hi) + tuple(100*c/m)), flush=True)
