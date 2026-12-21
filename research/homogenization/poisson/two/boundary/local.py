"""Rational interval check for the short Poisson interval."""
from fractions import Fraction as F
from math import factorial as fac
class I:
 def __init__(self,a,b=None):self.a=F(a);self.b=F(b) if b!=None else self.a
 def __add__(self,t):
  if not isinstance(t,I):t=I(t)
  return I(self.a+t.a,self.b+t.b)
 __radd__=__add__
 def __neg__(self):return I(-self.b,-self.a)
 def __sub__(self,t):return self+(-t)
 def __rsub__(self,t):return -self+t
 def __mul__(self,t):
  if not isinstance(t,I):t=I(t)
  a,b,c,d=self.a*t.a,self.a*t.b,self.b*t.a,self.b*t.b
  return I(min(a,b,c,d),max(a,b,c,d))
 __rmul__=__mul__
def expm(x,n):return sum((-x)**i/fac(i) for i in range(n+1))
def verify(l,r):
 x=I(l,r);p0=I(expm(r,79),expm(l,80))
 p=[I(p0.a*l**i/fac(i),p0.b*r**i/fac(i)) for i in range(40)]
 d=x-5
 w=[(i-x)*p[i]+d*((i==0)-(i==1)) for i in range(40)]
 v=[p[i]+(i==0) for i in range(40)]
 assert w[0].a>0 and w[1].b<0 and (w[0]*v[1]+w[1]*v[0]).b<0
 for i,k in [(0,6),(1,802)]:
  assert (w[i]+(k-x)*v[i]).a>0 and (w[i]+(k-1-x)*v[i]).b<0
 def diff(y):return [I(0),*y[:-1]]
 dp=[a-b for a,b in zip(diff(p),p)]
 ddp=[a-b for a,b in zip(diff(dp),dp)]
 dw=[(i-x)*dp[i]-p[i]+((i==0)-(i==1)) for i in range(40)]
 ddw=[(i-x)*ddp[i]-2*dp[i] for i in range(40)]
 # w0*v0 + w0*tail6 + v0*x*p5 + x*p1*tail2 - low wedge.
 def prod(a,b,c,u,v,w):return a*w+2*b*v+c*u
 def W(i):return w[i],dw[i],ddw[i]
 def V(i):return v[i],dp[i],ddp[i]
 def tail(k):return 1-sum(p[:k]),p[k-1],dp[k-1]
 def xp(k):return x*p[k],p[k]+x*dp[k],2*dp[k]+x*ddp[k]
 b=prod(*W(0),*V(0))+prod(*W(0),*tail(6))+prod(*V(0),*xp(5))+prod(*xp(1),*tail(2))
 for i in range(2,14):
  for j in range(2,16-i):b-=prod(*W(i),*V(j))
 assert b.b<F('-.1'),float(b.b)
 if l==r:
  u=I(0);du=I(0)
  def term(a,b,c,y,z,t):return a*y,b*y+a*z
  for j in [term(*W(0),*V(0)),term(*W(0),*tail(6)),term(*V(0),*xp(5)),term(*xp(1),*tail(2))]:u+=j[0];du+=j[1]
  for i in range(2,14):
   for j in range(2,16-i):
    a1,b1=term(*W(i),*V(j));u-=a1;du-=b1
  A=x-5+sum((5-i)*p[i] for i in range(5));DA=1-sum(p[:5])
  assert (A-F(".9076782041678483")*u*F(1,2)).a>F("2e-16")
  assert (A-F(".9076782041678485")*u*F(1,2)).b<F("-2e-16")
  deriv=DA-F(".9076782041678483")*du*F(1,2)
  assert -F("1e-14")<deriv.a<=deriv.b<F("1e-14")
for i in range(8):
 verify(F(77128+i,10000),F(77129+i,10000))
print("signs certified, twice truncated B second derivative below -0.1")
verify(F("7.71316429921742"),F("7.71316429921742"))
