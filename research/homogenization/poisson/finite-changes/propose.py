"""Find candidate corrections. All acceptance decisions are in verify.py."""
import sys
import numpy as np


def propose(row):
    s = row[0] / 65536
    z, A, B = row[2:].reshape(3, -1)
    v, w = z[:, None], z[None, :]

    def perspective(sign):
        a = 1 + sign*v*w/4
        arg = abs(v + sign*w) / np.where(a == 0, 1, a)
        return a * np.interp(arg, z, B)

    common = (A[:, None] + A)/2 + .908/27*v*w/4
    same = common - perspective(1)
    opposite = common - perspective(-1)
    product = (v*w)[1:, 1:]

    def feasible(target):
        if min(same[0].min(), opposite[0].min()) < target:
            return None
        lower = (target - same[1:, 1:])/product
        upper = (opposite[1:, 1:] - target)/product
        lo, hi = lower.diagonal()/2, upper.diagonal()/2
        for _ in range(150):
            if np.any(lo > hi):
                return None
            updated = np.maximum(lo, np.max(lower - hi, axis=1))
            hi = np.minimum(hi, np.min(upper - lo, axis=1))
            if (updated - lo).max() < 1e-11:
                x = (updated + hi)/2
                if ((x[:, None] + x - lower).min() >= -1e-10 and
                        (upper - x[:, None] - x).min() >= -1e-10):
                    return np.r_[0, x*z[1:]]
            lo = updated
        return None

    a, b = -.1*s, .03*s
    for _ in range(12):
        c = (a+b)/2
        if feasible(c) is not None:
            a = c
        else:
            b = c
    return a/s, feasible(a)


if __name__ == "__main__":
    data = np.loadtxt(sys.argv[1], ndmin=2)
    with open(sys.argv[1]+".phi", "w") as f:
        for i, row in enumerate(data):
            row[2:67] /= 2**22
            row[67:] /= 6750*2**36
            estimate, y = propose(row)
            print(i, row[0]/65536, estimate)
            assert y is not None
            print(*(round(t*6750*2**36) for t in y), file=f)
