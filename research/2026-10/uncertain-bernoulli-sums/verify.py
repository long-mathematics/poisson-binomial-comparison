"""Build endpoint mixtures over complete binary vectors with rational weights."""
from collections import defaultdict
from fractions import Fraction as Q


def verify_mixture(n, gap):
    difference = defaultdict(Q)
    for k in range(1, n+1):
        before = (1,)*(k-1) + (0,)*(n-k+1)
        after = (1,)*k + (0,)*(n-k)
        difference[before] += (1-gap)/n
        difference[after] += gap/n
        difference[before] -= Q(1,n)
    for threshold in range(1,n+1):
        tail = sum(mass for state,mass in difference.items() if sum(state)>=threshold)
        assert tail == gap/n
    assert sum(abs(mass) for mass in difference.values())/2 == gap/n


if __name__ == "__main__":
    gaps = sorted({Q(a,b) for b in range(1,10) for a in range(b+1)})
    for n in range(1,11):
        for gap in gaps:
            verify_mixture(n,gap)
    checks = 0
    for low in range(1,6):
        for high in range(low,7):
            alpha, beta = low**2, high**2
            for moment in (high**3,2*high**3,3*high**3):
                # Compare the ratio of harmonic coefficients after canceling pi.
                ratio = Q(moment+2*alpha*high,12*moment)
                assert ratio <= Q(1,4)
                checks += 1
    print(f"{10*len(gaps)} exact mixtures and {checks} coefficient ratios passed.")
