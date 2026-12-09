#!/usr/bin/env python3
"""Exact certificates for two Bernoulli dimension-reduction results.

Standard library only; every certificate test uses fractions.Fraction.

1. A four-coordinate comparison has ratio < 999/1000, but every
   three-coordinate comparison retaining any two of its coordinates has
   ratio >= 999/1000. This rules out all two-to-one replacements that
   leave the remaining coordinates fixed, not only Markov kernels.
2. Given a rational endpoint parameter s with R_n(s) < target_ratio,
   construct an actual, positive-gap n-coordinate comparison below that
   target ratio, with an explicit rational perturbation size.

This does NOT prove unrestricted dimension monotonicity.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

Point = tuple[F, F]
Triangle = tuple[Point, Point, Point]
MULTISETS = tuple(itertools.combinations_with_replacement(range(3), 3))


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ArithmeticError(message)


def product_pmf(p: list[F]) -> list[F]:
    result = [F(1)]
    for value in p:
        require(0 <= value <= 1, 'Parameter outside [0,1].')
        result = [x * (1-value) for x in result] + [x * value for x in result]
    return result


def binomial_pmf(n: int, a: F) -> list[F]:
    return [F(math.comb(n, k)) * a**k * (1-a)**(n-k) for k in range(n+1)]


def ratio(p: list[F], q: list[F]) -> F:
    require(len(p) == len(q) and len(p) > 0, 'Incompatible dimensions.')
    n = len(p)
    v = sum(abs(a-b) for a, b in zip(product_pmf(p), product_pmf(q))) / 2
    h = sum(abs(a-b) for a, b in zip(binomial_pmf(n, sum(p)/n),
                                    binomial_pmf(n, sum(q)/n))) / 2
    require(h > 0, 'The homogenized distance is zero.')
    return v/h


def endpoint_value(n: int, s: F) -> F:
    m = n-1
    require(n >= 2 and 0 < s < F(1, m), 'Invalid endpoint parameter.')
    return (F(n)*(1-s)/(n-m*s))**m / (1-m*s*s)


def endpoint_family_below(n: int, s: F, target_ratio: F) -> dict:
    """Explicit finite-gap construction, conditional on R_n(s)<target_ratio."""
    m = n-1
    r0 = endpoint_value(n, s)
    require(r0 < target_ratio, 'This endpoint family does not certify the input.')
    C = 1-m*s*s
    v = [(1-m*s)/C] + [s*(1-s)/C]*m
    p = [F(1)] + [1-s]*m
    A = sum(p)/n
    a0 = A**m
    beta = F(m, 2*n)*A**(m-1)
    curvature = 1-sum(x*x for x in v)
    epsilon = min((1-m*s)/2,
                  a0*(target_ratio-r0)/(2*(curvature+target_ratio*beta)))
    q = [a-epsilon*b for a, b in zip(p, v)]
    require(epsilon > 0 and all(0 <= x <= 1 for x in q), 'Invalid output pair.')
    require(sum(v) == 1, 'Direction is not normalized.')
    actual = ratio(p, q)
    require(actual < target_ratio, 'The finite-gap certificate failed.')
    bound = (r0*a0 + curvature*epsilon)/(a0-beta*epsilon)
    require(actual <= bound < target_ratio, 'The Taylor bound failed.')
    return {'p': p, 'q': q, 'epsilon': epsilon, 'ratio': actual,
            'certified_upper_bound': bound, 'tangent_ratio': r0}


def clean_polygon(poly: list[Point]) -> list[Point]:
    result = []
    for p in poly:
        if not result or p != result[-1]:
            result.append(p)
    if len(result) > 1 and result[0] == result[-1]:
        result.pop()
    return result


def signed_area2(poly: list[Point]) -> F:
    return sum(p[0]*q[1]-p[1]*q[0] for p, q in zip(poly, poly[1:]+poly[:1]))


def area2(poly: list[Point]) -> F:
    return abs(signed_area2(poly))


def clip(poly: list[Point], line: tuple[F,F,F], sign: int = 1) -> list[Point]:
    if not poly:
        return []
    a, b, c = line
    def value(p: Point) -> F:
        return sign*(a*p[0]+b*p[1]+c)
    result = []
    for P, Q in zip(poly, poly[1:]+poly[:1]):
        fp, fq = value(P), value(Q)
        if fp >= 0:
            result.append(P)
        if fp*fq < 0:
            t = fp/(fp-fq)
            result.append((P[0]+t*(Q[0]-P[0]), P[1]+t*(Q[1]-P[1])))
    return clean_polygon(result)


def atom_lines(Ap: list[F], Bq: list[F]) -> list[tuple[F,F,F]]:
    result = []
    for a, b in zip(Ap, Bq):
        result += [(a,-b,F(0)), (-a,b,a-b)]
    return result


def partition(Ap: list[F], Bq: list[F]) -> tuple[list[list[Point]], list[Triangle]]:
    polygons = [[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]]
    for line in atom_lines(Ap,Bq):
        result = []
        for poly in polygons:
            values = [line[0]*u+line[1]*v+line[2] for u,v in poly]
            if min(values) < 0 < max(values):
                for sign in (-1,1):
                    part = clip(poly,line,sign)
                    if len(part) >= 3 and area2(part) > 0:
                        result.append(part)
            else:
                result.append(poly)
        polygons = result
        require(sum(area2(p) for p in polygons) == 2, 'Partition lost area.')
    triangles = []
    for poly in polygons:
        for j in range(1,len(poly)-1):
            tri = (poly[0],poly[j],poly[j+1])
            if area2(list(tri)) > 0:
                triangles.append(tri)
    return polygons,triangles


def tv_append(Ap: list[F], Bq: list[F], z: Point) -> F:
    u,v = z
    return sum(abs(a*u-b*v)+abs(a*(1-u)-b*(1-v))
               for a,b in zip(Ap,Bq))/2


def polar_tails(a: F,b: F,c: F) -> tuple[F,F,F]:
    # Degree-three polar forms of 3z-3z^2+z^3, 3z^2-2z^3, z^3.
    pair = a*b+a*c+b*c
    product = a*b*c
    return a+b+c-pair+product, pair-2*product, product


def bernstein_margins(tri: Triangle, Ap: list[F], Bq: list[F],
                      Sp: F, Sq: F, constant: F) -> list[F]:
    tv = [tv_append(Ap,Bq,z) for z in tri]
    aa = [(Sp+z[0])/3 for z in tri]
    bb = [(Sq+z[1])/3 for z in tri]
    result = []
    for i,j,k in MULTISETS:
        tv_polar = (tv[i]+tv[j]+tv[k])/3
        pp = polar_tails(aa[i],aa[j],aa[k])
        qq = polar_tails(bb[i],bb[j],bb[k])
        # These are the smaller of the +/- Bernstein coefficients.
        result += [tv_polar-constant*abs(a-b) for a,b in zip(pp,qq)]
    return result


def subdivide(tri: Triangle) -> list[Triangle]:
    a,b,c = tri
    def midpoint(p: Point,q: Point) -> Point:
        return ((p[0]+q[0])/2,(p[1]+q[1])/2)
    ab,bc,ca = midpoint(a,b),midpoint(b,c),midpoint(c,a)
    return [(a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)]


def generate_certificate(pa: list[F],qa: list[F],constant: F) -> dict:
    Ap,Bq = product_pmf(pa),product_pmf(qa)
    polygons,roots = partition(Ap,Bq)
    stack = [(t,0) for t in roots]
    leaves = []
    max_depth = 0
    while stack:
        tri,depth = stack.pop()
        if min(bernstein_margins(tri,Ap,Bq,sum(pa),sum(qa),constant)) >= 0:
            leaves.append(tri)
            max_depth = max(max_depth,depth)
        else:
            require(depth < 16, 'Certificate search reached its depth limit.')
            stack += [(t,depth+1) for t in subdivide(tri)]
    return {'pa':pa,'qa':qa,'constant':constant,'triangles':leaves,
            'initial_polygons':len(polygons),'initial_triangles':len(roots),
            'maximum_subdivision_depth':max_depth}


def intersection_area2(first: Triangle,second: Triangle) -> F:
    poly = list(first)
    orientation = 1 if signed_area2(list(second)) > 0 else -1
    for P,Q in zip(second,second[1:]+second[:1]):
        dx,dy = Q[0]-P[0],Q[1]-P[1]
        # Left half-plane of the directed edge, with orientation correction.
        poly = clip(poly,(-dy,dx,dy*P[0]-dx*P[1]),orientation)
        if len(poly) < 3:
            return F(0)
    return area2(poly)


def verify_certificate(cert: dict) -> F:
    """Independent checks: coverage, disjointness, sign cells, and coefficients."""
    pa,qa,c = cert['pa'],cert['qa'],cert['constant']
    Ap,Bq = product_pmf(pa),product_pmf(qa)
    leaves = cert['triangles']
    require(sum(area2(list(t)) for t in leaves) == 2, 'Incorrect total area.')
    smallest = None
    for tri in leaves:
        require(area2(list(tri)) > 0, 'Degenerate triangle.')
        require(all(0 <= x <= 1 for p in tri for x in p), 'Triangle outside square.')
        for a,b,d in atom_lines(Ap,Bq):
            values = [a*u+b*v+d for u,v in tri]
            require(not(min(values) < 0 < max(values)), 'TV is not affine on triangle.')
        margin = min(bernstein_margins(tri,Ap,Bq,sum(pa),sum(qa),c))
        require(margin >= 0, 'A Bernstein coefficient is negative.')
        smallest = margin if smallest is None else min(smallest,margin)
    for i,first in enumerate(leaves):
        for second in leaves[:i]:
            require(intersection_area2(first,second) == 0, 'Triangles overlap in area.')
    require(smallest is not None, 'Empty certificate.')
    return smallest


def json_ready(value):
    if isinstance(value,F):
        return str(value)
    if isinstance(value,dict):
        return {key:json_ready(item) for key,item in value.items()}
    if isinstance(value,(tuple,list)):
        return [json_ready(item) for item in value]
    return value


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-certificate',type=Path)
    args = parser.parse_args()
    p = [F(3,5)]*3+[F(91,120)]
    q = [F(1,2)]*3+[F(364,625)]
    source = ratio(p,q)
    require(source < F(999,1000), 'Source inequality failed.')
    print('Four-coordinate source ratio:',source,'=',float(source))
    certificates = []
    for label,pa,qa,c in [
        ('two ordinary coordinates retained',[F(3,5)]*2,[F(1,2)]*2,F(999,1000)),
        ('ordinary and exceptional retained',[F(3,5),F(91,120)],
         [F(1,2),F(364,625)],F(1)),
    ]:
        cert = generate_certificate(pa,qa,c)
        margin = verify_certificate(cert)
        cert['description'] = label
        cert['smallest_bernstein_margin'] = margin
        certificates.append(cert)
        print(label+':',len(cert['triangles']),'terminal triangles;',
              'lower bound',c,'; exact coverage and coefficients verified')
    target = endpoint_family_below(3,F(1,4),source)
    print('Constructed finite three-coordinate ratio:',float(target['ratio']))
    fixed_p = [F(1),F(3,4),F(3,4)]
    fixed_q = [F(124,125),F(747,1000),F(747,1000)]
    fixed_ratio = ratio(fixed_p,fixed_q)
    require(fixed_ratio < source, 'Concrete global replacement failed.')
    print('Simpler fixed three-coordinate ratio:',fixed_ratio,'=',float(fixed_ratio))
    two_ratio = ratio([F(1),F(1,2)],[F(17,18),F(17,36)])
    require(two_ratio == F(32,35) < F(12,13),'Two-coordinate calculation failed.')
    print('Fixed two-coordinate ratio:',two_ratio)
    if args.write_certificate is not None:
        data = {'source_p':p,'source_q':q,'source_ratio':source,
                'certificates':certificates,'constructed_target':target}
        args.write_certificate.write_text(json.dumps(json_ready(data),indent=2)+'\n')
        print('Wrote',args.write_certificate)
    print('All exact checks passed. No unrestricted reduction theorem is asserted.')


if __name__ == '__main__':
    main()
