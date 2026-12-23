"""Exact check of continuity, coverage and every score rectangle."""
from bisect import bisect_right
from pathlib import Path
import sys

Z = 2**22
U = 2**36
D = 6750 * U
F = 4 * Z**2

def check(path):
    if not __debug__:
        raise RuntimeError("assertions required")
    start, end, steps = {"early": (6553, 9000, 400),
                         "late": (9000, 288359, 160)}[path.name]
    count = 0
    least = None
    current = start
    with path.open() as table, Path(str(path) + ".phi").open() as proposal:
        for row, witness in zip(table, proposal, strict=True):
            lo, hi, *values = map(int, row.split())
            assert lo == current < hi == min(end, lo + lo // steps)
            current = hi
            z, A, B = values[:65], values[65:130], values[130:]
            assert z == [min(2*65536, 3*lo)*i for i in range(64)] + [2*Z]
            phi = list(map(int, witness.split()))
            assert len(phi) == len(B) == 65 and phi[0] == 0
            for i, v in enumerate(z):
                for j in range(i+1):
                    w = z[j]
                    for sign in (-1, 1):
                        t = F + sign*v*w
                        a = F * abs(v + sign*w)
                        assert 0 <= a <= 2*Z*t
                        lhs = (2*Z**2*(A[i]+A[j]) + 227*U*v*w
                               + 4*Z*sign*(v*phi[j]+w*phi[i]))
                        if t:
                            k = min(63, bisect_right(z, a//t)-1)
                            assert 0 <= k and t*z[k] <= a <= t*z[k+1]
                            den = z[k+1] - z[k]
                            rhs = B[k]*(t*z[k+1]-a) + B[k+1]*(a-t*z[k])
                        else:
                            den, rhs = 1, 0
                        slack = lhs*den - rhs
                        assert slack > 0, (lo, i, j, sign)
                        count += 1
                        if least is None or slack*least[1] < least[0]*den:
                            least = (slack, den, lo, i, j, sign)
    assert current == end
    print(path.name, count, "vertices, minimum slack in millionths >=",
          least[0]*10**6//(least[1]*F*D), "at", least[2:])

if __name__ == "__main__":
    check(Path(sys.argv[1]))
