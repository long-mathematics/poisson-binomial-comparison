"""Direct tensor differentiation, integer boxes on a fixed scale."""
from math import factorial
from itertools import product
from fractions import Fraction
assert __debug__
Q=10**42
class I:
 def __init__(self,l,h=None):
  self.l=l;self.h=l if h is None else h
 def __add__(x,y):
  if type(y)==int:y=I(y*Q)
  return I(x.l+y.l,x.h+y.h)
 __radd__=__add__
 def __neg__(x):return I(-x.h,-x.l)
 def __sub__(x,y):return x+(-y)
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if type(y)==int:y=I(y*Q)
  p=[a*b for a,b in product((x.l,x.h),(y.l,y.h))]
  return I(min(p)//Q,-(-max(p)//Q))
 __rmul__=__mul__
 def div(x,n):return I(x.l//n,-(-x.h//n))
def check(l,h):
 x=I(l,h)
 z=I(Q)
 for j in range(100,0,-1):z=1+(z*x).div(j)
 p=[I(Q**2//(z.h+1),-(-Q**2//z.l))]
 for i in range(1,64):p.append((p[-1]*x).div(i))
 def diff(v):return [a-b for a,b in zip([I(0)]+v,v)]
 def plus(u,v):return [a+b for a,b in zip(u,v)]
 v=p[:];v[0]+=1
 w=[(j-x)*z+((j==0)-(j==1))*(x-5) for j,z in enumerate(p)]
 for i,j in ((0,6),(1,802)):
  assert (w[i]+(j-x)*v[i]).l>0 and (w[i]+(j-1-x)*v[i]).h<0
 assert w[0].l>0 and w[1].h<0 and (w[0]*v[1]+w[1]*v[0]).h<0
 dp=diff(p);dd=diff(dp)
 dw=[(j-x)*z-p[j]+((j==0)-(j==1)) for j,z in enumerate(dp)]
 ddw=[(j-x)*z-2*dp[j] for j,z in enumerate(dd)]
 B=G=K=I(0)
 for i,j in product(range(64),repeat=2):
  if (i==j==0 or (min(i,j)==0 and max(i,j)>=6) or (min(i,j)>=2 and i+j>=16)):
   B+=w[i]*v[j]
   G+=dw[i]*v[j]+w[i]*dp[j]
   K+=ddw[i]*v[j]+2*dw[i]*dp[j]+w[i]*dd[j]
 assert K.h<-Q//10
 if l==h:
  A=sum((i-5)*p[i] for i in range(6,64))
  D=sum((i-5)*dp[i] for i in range(6,64))
  c=9076782041678483
  assert (A-(B*c).div(2*10**16)).l>2*10**26
  assert (A-(B*(c+2)).div(2*10**16)).h< -2*10**26
  R=D-(G*c).div(2*10**16)
  assert max(-R.l,R.h)<10**28
for j in range(8):check((77128+j)*Q//10000,(77129+j)*Q//10000)
check(*[771316429921742*Q//10**14]*2)
print("independent sign, curvature and witness tests passed")
from collections import Counter
d=Counter({(0,0,0):1})
for m,u in enumerate([0,6,-3,-3,Fraction(1,2),Fraction(-23,10),Fraction(-39,40)]):
 assert sum(n*(3*((a-b)%2)*(b==c)-a+b) for (a,b,c),n in d.items())==u*factorial(m)
 e=Counter()
 for k,n in d.items():
  for j in range(3):
   a=list(k);a[j]+=1;e[tuple(sorted(a,reverse=True))]+=n
 d=e
print('occupancy recurrence passed')
