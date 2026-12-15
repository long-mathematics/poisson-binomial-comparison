"""Supplementary checks for The sharp constant for homogenizing two Gaussian sources."""
from fractions import Fraction as Q
from math import comb, e, erf, exp, factorial, log, pi, sinh, sqrt, tanh

from scipy.integrate import quad
from scipy.special import betainc, gammainc, gammaln, i1e
from scipy.stats import ncx2


def coefficients(limit=200):
    # Direct polynomial expansion, independent of the parity argument.
    wallis = [Q(1, 2), Q(1)]  # W_j = integral of cos^j, with pi divided out for even j
    for j in range(2, limit + 2):
        wallis.append(wallis[j-2] * Q(j-1, j))
    c = []
    for n in range(limit + 1):
        central = comb(n, n//2)
        lhs = sum(Q(factorial(n)*comb(k+1, n-k), factorial(k)*factorial(k+1))
                  for k in range(n+1))
        rhs = sum(Q(comb(n, j)*(-1)**j*2**(n-j), 2*j+1) for j in range(n+1))
        assert lhs == sum(Q(comb(n, k), factorial(2*k+1-n))
                          for k in range(n//2, n+1))
        assert (lhs == rhs == 1) if n == 0 else (lhs < rhs)
        c.append(Q(2**n, central)*wallis[n+1])
        if n >= 2:
            assert c[n]/c[n-2] == (1 if n % 2 else Q(n*n, n*n-1))
        if n:
            # Only a rational lower bound on pi is needed.
            assert lhs/central < c[n]*(Q(31, 10) if n % 2 else 1)
    print(f"Series and Wallis recurrence verified through degree {limit}.")


def gaussian(s, b):
    r = tanh(s)
    h = s/r+b
    # Subtract the two disk probabilities using noncentral chi-square laws.
    f = (ncx2.cdf(2*h*(1+r), 2, 2*b*(1-r))
         - ncx2.cdf(2*h*(1-r), 2, 2*b*(1+r)))
    m = sqrt(2*b)
    def integrand(z):
        return erf(sinh(s)*abs(z+m)/sqrt(2))*exp(-z*z/2)/sqrt(2*pi)
    g = quad(integrand, -12, 12, points=[-m], epsabs=1e-13, epsrel=1e-13)[0]
    return f, g


def gaussian_derivatives(s, b):
    r = tanh(s)
    h, u = s/r+b, b*(1-r*r)
    z = 2*sqrt(u*h)
    return (2*r*sqrt(h/b)*exp(-h-b+z)*i1e(z),
            r*exp(-r*r*b)*erf(sqrt(u))/sqrt(pi*b))


def gamma_pair(alpha, s):
    k = 2*alpha
    v = s/tanh(s)
    f = gammainc(k, k*(v+s))-gammainc(k, k*(v-s))
    g = 1-2*betainc(alpha, alpha, 1/(1+exp(2*s)))
    return f, g


def derivative(function, x, h=1e-5):
    return tuple((a-b)/(2*h) for a,b in zip(function(x+h), function(x-h)))


def numerical_checks():
    err = 0
    for s in (0.1, 0.3, 0.7, 1.5):
        for b in (0.01, 0.5, 2., 5.):
            f, g = gaussian(s, b)
            assert 0 < f < pi/e*g
            df, dg = gaussian_derivatives(s, b)
            assert 0 < df < pi/e*dg
            df_num, dg_num = derivative(lambda x: gaussian(s, x), b)
            err = max(err, abs(df-df_num), abs(dg-dg_num))
    print(f"Maximum absolute error in Gaussian derivatives on 16 cases: {err:.3g}")
    assert err < 1e-8
    err = 0
    last = 2
    for alpha in (0.05, 0.25, 0.5, 1, 1.5, 2, 5, 10):
        r = 2*pi*exp(2*alpha*(log(alpha)-1)-2*gammaln(alpha+0.5))
        assert 1 < r < last
        last = r
        for s in (0.04, 0.15, 0.4, 0.7):
            f, g = gamma_pair(alpha, s)
            assert 0 < f < r*g
            df, dg = derivative(lambda x: gamma_pair(alpha, x), s)
            v = s/tanh(s)
            err = max(err, abs(df/dg-r*(v*exp(1-v))**(2*alpha)))
            if alpha == 0.5:
                f0, g0 = gaussian(s, 0)
                assert max(abs(f-f0), abs(g-g0)) < 1e-11
    print(f"Maximum absolute error in gamma derivative ratio on 32 cases: {err:.3g}")
    assert err < 1e-7
    print(f"Two-source Gaussian constant: {2*e/(e+pi):.13f}")


if __name__ == '__main__':
    coefficients()
    numerical_checks()
