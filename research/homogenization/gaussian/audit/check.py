"""Run with Python 3, without -O. Independently inspect the archived data."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from itertools import product
from collections import Counter
import json
if not __debug__:raise RuntimeError("enable assertions")
p=Path(__file__).resolve().parent
s=json.loads((p/'splines.json').read_text(),parse_float=Q)
for n,values in s.items():
    beta,nodes,w=values
    assert len(w)==len(nodes)==17 and nodes[0]==0 and nodes[-1]==Q(9,2)
    assert all(l<r for l,r in zip(nodes,nodes[1:]))
    assert w[0]==[[0,0]]*4
    v={'0':'.04','4':'.041','5':'.0413','6':'.037','8':'.037','3':'.064'}[n]
    assert w[-1]==[[0,0],[Q(v),0],[0,0],[0,0]]
    assert beta==Q({'0':'.054','8':'.055','3':'.06681540954'}.get(n,'.064'))
    if n=='3':continue
    assert nodes[1]==Q(1,4)
    # Bernstein coefficients in 16X and q on the entire unit square
    for t in [0,4]:
        M=[[Q(0)]*4 for _ in range(4)]
        M[0][0]=Q('.0778')-beta
        M[1][0]=-M[0][0]/2
        M[2][1]=-Q('1.02')
        for h,F,G in [(0,[1,-2],[0,1]),(1,[0,3,-4],[0,0,1]),(3,[0,3,-9,6],[0,0,1,-1])]:
            a,b=w[1][h]
            for i,c in [(1,48*a-4*b),(2,16*b-128*a)]:
                for j,f in enumerate(F):M[i][j]+=c*f
                for j,g in enumerate(G):
                    M[i][j]+=2*c*(i+1)*g
                    M[i+1][j]-=t*c*(i+1)*g
        def line(z):
            a,b,c,d=z
            return [a,(a+b)/2,(a+2*b+c)/4,(a+3*b+3*c+d)/8],[(a+3*b+3*c+d)/8,(b+2*c+d)/4,(c+d)/2,d]
        def prove(A,r):
            if min(map(min,A))>Q('.0013'):return
            assert r>0
            for side in range(2):prove([line(z)[side] for z in zip(*A)],r-1)
        prove([[sum(M[i][j]*comb(a,i)*comb(b,j)/(16**i*comb(3,i)*comb(3,j)) for i in range(a+1) for j in range(b+1)) for b in range(4)] for a in range(4)],20)
for prefix in ('original','alternate'):
    L=(p/(prefix+'-all.log')).read_text().splitlines()
    assert len(L)==789 and L[-1].startswith('Verified 750 jobs ')
    assert [int(x.split()[0]) for x in L[:32]]==list(range(1,33))
    assert L[32].startswith('tail ok') and all(Q(x.split()[2])>Q('.0013') for x in L[33:38])
    cells=Counter()
    for l in L[38:-1]:
        n,j,h,a,b,err,*rest=map(int,l.split())
        assert err==0 and 0<=a<=b<4
        cells.update((n,j,h,q) for q in range(a,b+1))
    assert cells==Counter(product([0,*range(4,16)],range(16),[-1,0,1],range(4)))
    L=(p/(prefix+'-three.log')).read_text().splitlines()
    assert len(L)==83 and L[-1].startswith('All checks passed')
    assert [x.split()[1] for x in L[-5:-1]]==['0.04','0.2','0.45','1']
    cells=Counter()
    for l in L[:-5]:
        ok,j,a,b,total,depth=l.split()
        assert ok=='ok' and 0<=int(a)<int(b)<=1024
        cells.update((int(j),q) for q in range(int(a),int(b)))
    assert cells==Counter(product(range(16),range(1024)))
print("Spline endpoints, exact small-range bounds and transcript coverage passed.")
