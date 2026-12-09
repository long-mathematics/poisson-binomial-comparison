"""Reproducible checks for the quadratic-cone proof of XS-right.

These diagnostics are NOT the proof; see xs_right_quadratic_proof_2026-11-10.md.
Uses exact Fractions for the tie-free theorem and mpmath for source ties.
Run: python xs_right_quadratic_checks_2026-11-10.py
"""
from fractions import Fraction as Q
from random import Random
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import argparse
from mpmath import mp


def F(k, d, R, z, c):
    return ((k+z+c)**(R-1) * (d+1-z-c)**(k+d-R+1)
            / ((k+z)**(k-1) * (d-z)**(d-1)))


def L(k, d, R, z, c):
    return ((R-1)/(k+z+c) - (k+d-R+1)/(d+1-z-c)
            - (k-1)/(k+z) + (d-1)/(d-z))


def exact_cone_checks(samples=1000):
    rng = Random(202611101)
    for _ in range(samples):
        k, d = rng.randint(1, 12), rng.randint(1, 12)
        R = rng.randint(1, k)
        s = Q(rng.randint(0, 19), 20)
        a = s*s
        x = d*(s + (1-s)*Q(rng.randint(0, 19), 20))
        if x == 0:
            x = Q(d, 100)
        y = k*Q(rng.randint(1, 19), 20)
        b = a*Q(rng.randint(0, 20), 20)
        fa, fb = F(k,d,R,x,a), F(k,d,R,-y,b)
        dfa = fa*L(k,d,R,x,a)
        f00 = F(k,d,R,Q(0),Q(0))
        df00 = f00*L(k,d,R,Q(0),Q(0))
        assert a <= (x/d)**2
        assert F(k,d,R,Q(0),a) <= f00
        assert dfa >= df00
        assert fa - fb <= (x+y)*dfa
    print(f'EXACT: {samples} rational quadratic-cone configurations passed.', flush=True)


def mp_checks(samples=1000):
    mp.dps = 90
    rng = Random(202611102)
    max_harmonic = mp.mpf(0)
    max_target_log_ratio = -mp.inf
    min_right = mp.inf
    checked = 0
    for _ in range(samples):
        k, d = rng.randint(1, 160), rng.randint(1, 160)
        n, N = k+d, k+d+1
        t = mp.power(10, mp.mpf(str(rng.uniform(-5, 1.6))))/n
        q = mp.expm1(k*t)/mp.expm1(n*t)
        p = mp.exp(d*t)*q
        w, v = n*p, n*q
        x, y = w-k, k-v
        delta, e = d-x, d+y
        sigma = x/d
        aquad = sigma*sigma
        uquad = w+aquad
        lb = lambda R, z: R*mp.log(z)+(N-R)*mp.log(N-z)
        target_log_ratio = lb(k,uquad)-lb(k,v)
        assert y <= d*x/(d-x)
        assert target_log_ratio <= 0
        max_harmonic = max(max_harmonic, y/(d*x/(d-x)))
        max_target_log_ratio = max(max_target_log_ratio, target_log_ratio)
        # Direct check of the derivative used to prove the quadratic cap.
        B = w*(d+sigma)*(d+2*sigma)/(d*uquad*(d+1+sigma))
        assert e/(e+1) <= B
        # Some tests deliberately lie outside target activity: the cone result
        # is stronger and must still hold there.
        a = aquad*mp.mpf(str(rng.random()))
        b = a*mp.mpf(str(rng.random()))
        R = rng.randint(1,k)
        fa,fb=F(k,d,R,x,a),F(k,d,R,-y,b)
        dfa=fa*L(k,d,R,x,a)
        slack=fb-fa+(x+y)*dfa
        assert slack >= 0
        normalized=slack/(abs(fa)+abs(fb)+abs((x+y)*dfa))
        min_right=min(min_right, normalized)
        checked += 1
    print(f'MP90: {checked} source ties and tie-free cone inequalities passed.', flush=True)
    print('  max harmonic-bound ratio:',mp.nstr(max_harmonic,12),flush=True)
    print('  max target log ratio at quadratic cap:',mp.nstr(max_target_log_ratio,12),flush=True)
    print('  min normalized XS-right slack:',mp.nstr(min_right,12),flush=True)


def source_audit():
    path=Path(__file__).with_name('xs_checks_2026-11-10.py')
    if not path.exists():
        print('Original-script audit skipped: xs_checks_2026-11-10.py is not alongside this file.',flush=True)
        return
    spec=spec_from_file_location('original_xs_checks',path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    module.random.seed(20261110)
    module.part_a()
    module.part_b(samples=100)
    module.part_c(samples=300)
    module.part_d(samples=300)  # also runs its fixed 20,000 H** tests
    module.part_e()
    module.part_f(samples=500)
    module.part_g(target=30)
    print('Reduced audit of all seven original-script parts passed.',flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--exact',type=int,default=1000)
    parser.add_argument('--ties',type=int,default=1000)
    parser.add_argument('--audit-original',action='store_true')
    args=parser.parse_args()
    exact_cone_checks(args.exact)
    mp_checks(args.ties)
    if args.audit_original:
        source_audit()
    print('All requested checks passed.',flush=True)
