#!/usr/bin/env python3
"""Standard-library exact-rational audit of the proved statements in the note.

No numerical optimization or tolerance is used. This does NOT prove H89.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import json
from pathlib import Path


def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def power(a, k):
    out = [F(1)]
    for _ in range(k):
        out = mul(out, a)
    return out


def integrate(a, density=(F(1),)):
    return sum(x / (i + 1) for i, x in enumerate(mul(a, density)))


def cube(n):
    return list(product((0, 1), repeat=n))


def integrated_matrix(q, p, density=(F(1),)):
    n = len(q)
    rows = []
    for i in range(n):
        row = []
        for x in cube(n):
            poly = [F(2*x[i]-1)]
            for j in range(n):
                if j == i:
                    continue
                factor = [q[j], p[j]-q[j]] if x[j] else [1-q[j], q[j]-p[j]]
                poly = mul(poly, factor)
            row.append(integrate(poly, density))
        rows.append(row)
    return rows


def reference_beta(q, p, rank, density=(F(1),)):
    n = len(q)
    b = sum(q) / n
    h = (sum(p)-sum(q)) / n
    poly = mul(power([b, h], rank-1), power([1-b, -h], n-rank))
    return F(comb(n-1, rank-1)) * integrate(poly, density)


def certify(q, p, rank, test, lam, density=(F(1),)):
    assert integrate([F(1)], density) == 1
    assert all(0 <= x <= 1 for x in test)
    assert all(0 <= x <= 1 for x in lam)
    B = integrated_matrix(q, p, density)
    beta = reference_beta(q, p, rank, density)
    influences = [sum(b*f for b, f in zip(row, test)) for row in B]
    primal = sum(max(F(0), beta-i) for i in influences)
    signed = [sum(lam[i]*B[i][j] for i in range(len(q))) for j in range(len(test))]
    assert sum(signed) == 0
    support = sum(map(abs, signed))/2
    dual = beta*sum(lam)-support
    assert primal == dual, (primal, dual)
    return dict(beta=beta, optimum=primal, support=support, influences=influences)


def mass(p, x):
    out = F(1)
    for r, bit in zip(p, x):
        out *= r if bit else 1-r
    return out


def main():
    # Complete two-coordinate certificate at rational midpoint points.
    count = 0
    for a in range(8, 17):
        for b in range(17-a, a+1):
            r1, r2 = F(a, 16), F(b, 16)
            t = (r1-r2)/(2*r1)
            test = [x[0]*(t+(1-t)*x[1]) for x in cube(2)]
            lam = [F(1), (1-r2)/r1]
            ans = certify([r1,r2], [r1,r2], 2, test, lam)
            formula = (r1-r2)*(r1+r2-1)/(2*r1)
            assert ans['optimum'] == formula <= F(1,8)
            count += 1

    # Finite gap and the tangent experiment at exactly its midpoint.
    q, p = [F(1),F(1),F(1,4)], [F(1)]*3
    beta = F(37,48)
    test = [x[0]*x[1]*(1-beta+beta*x[2]) for x in cube(3)]
    finite = certify(q,p,3,test,[F(1),F(1),F(3,4)])
    assert finite['optimum'] == F(23,192)
    r = [F(1),F(1),F(5,8)]
    beta = F(49,64)
    test = [x[0]*x[1]*(1-beta+beta*x[2]) for x in cube(3)]
    tangent = certify(r,r,3,test,[F(1),F(1),F(3,4)])
    assert tangent['optimum'] == F(27,256)
    assert finite['optimum']-tangent['optimum'] == F(11,768)

    # Conditioning-compatible extension is false, even for an affine density.
    q, p = [F(1),F(1),F(0)], [F(1)]*3
    density = [F(3,10),F(7,5)]
    beta = F(83,108)
    test = [x[0]*x[1]*(1-beta+beta*x[2]) for x in cube(3)]
    tilted = certify(q,p,3,test,[F(1),F(1),F(23,30)],density)
    assert tilted['optimum'] == F(409,3240)
    assert tilted['optimum']-F(1,8) == F(1,810)

    # Independent check of the channel decomposition on every three-cube input.
    alpha = [F(1,5),F(1,3),F(0)]
    gamma = [F(2,5),F(1,2),F(3,4)]
    for x in cube(3):
        parameters = [a+g*b for a,g,b in zip(alpha,gamma,x)]
        direct = sum(mass(parameters,y) for y in cube(3) if sum(y)>=2)
        mixture = F(0)
        for maps in product((0,1,2),repeat=3): # zero, identity, one
            weight = F(1)
            output = []
            for i,kind in enumerate(maps):
                weight *= (1-alpha[i]-gamma[i],gamma[i],alpha[i])[kind]
                output.append((0,x[i],1)[kind])
            if sum(output)>=2:
                mixture += weight
        assert direct == mixture

    # The subset-threshold family is genuinely smaller than all tests.
    p = [F(19,20),F(9,20),F(9,20)]
    q = [F(17,20),F(7,20),F(7,20)]
    states = cube(3)
    differences = [mass(p,x)-mass(q,x) for x in states]
    V = sum(map(abs,differences))/2
    W = max(sum(v for x,v in zip(states,differences)
                if sum(x[i] for i in range(3) if mask>>i&1)>=k)
            for mask in range(1,8) for k in range(1,mask.bit_count()+1))
    assert V == F(687,4000) and W == F(327,2000)
    assert W/V == F(218,229)
    result = dict(two_coordinate_certificates=count,finite=finite,tangent=tangent,
                  tilted=tilted,subset_example=dict(V=V,W=W,ratio=W/V),status='All exact assertions passed')
    text = json.dumps(result,indent=2,default=str)
    print(text)
    Path(__file__).with_name('exact_audit_results.json').write_text(text+'\n')


if __name__ == '__main__':
    main()
