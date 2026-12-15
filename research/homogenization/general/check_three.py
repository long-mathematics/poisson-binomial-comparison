from fractions import Fraction as F
from itertools import product,permutations
from random import Random
from math import prod
rng=Random(38101)
def sample():
 a=[rng.randrange(7) for _ in range(rng.randrange(2,5))]
 b=[rng.randrange(7) for _ in a]
 a[0]+=1
 b[-1]+=1
 return [(F(x,sum(a)),F(y,sum(b))) for x,y in zip(a,b)]
def tv(*w):
 return sum(abs(prod(a for a,b in o)-prod(b for a,b in o)) for o in product(*w))/2
def g(A,t):
 return sum(abs(a-b+t*(a+b)) for a,b in A)/2
def verify(V):
 d=list(map(tv,V)); D=tv(*V); S=sum(d); delta=max(0,S-2*D)
 total=6*D+sum(tv(v,v,v) for v in V)
 for i,j,k in permutations(range(3)):
  a,b,c=V[i],V[j],V[k]
  s=(d[j]+d[k])/2
  for h in (-s,s):
   assert g(a,h)-abs(h)<=d[i]-delta
  M=D+d[i]-(delta*d[k]/2/s if s else 0)
  H=tv(a,a,b)
  assert H<=M
  total+=3*H
  for x,y in c:
   if x+y: assert g(a,(x-y)/(x+y))-g(c,(x-y)/(x+y))<=M-D
 assert total<=42*D
 return delta>0
for m in [4,7,10,21]:
 print(m,verify([[(F(1,m),F(2,m)),(1-F(1,m),1-F(2,m))]]*3))
print('active',sum(verify([sample() for i in range(3)]) for _ in range(1000)))
