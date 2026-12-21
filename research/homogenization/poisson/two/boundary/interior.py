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
assert __debug__
def mag(a):return max(a.b,-a.a)
def check(l,r,t):
 x=I(l,r);p0=I(expm(r,79),expm(l,80))
 p=[I(p0.a*l**i/fac(i),p0.b*r**i/fac(i)) for i in range(48)]
 v=[a+(i==0) for i,a in enumerate(p)]
 w=[(p[i-1] if i else I(0))-a+t*((i==0)-(i==1)) for i,a in enumerate(p)]
 dv=[(i==1)-(i==0) for i in range(48)]
 dw=[-t*((i==0)-2*(i==1)+(i==2)) for i in range(48)]
 slope=0
 for i in range(3):
  for j in range(i,48):
   y=w[i]*v[j]+v[i]*w[j]
   z=dw[i]*v[j]+dv[i]*w[j]+w[i]*dv[j]+v[i]*dw[j]
   end=y+z*F(1,100)
   a=z.b if min(y.a,end.a)>=0 else -z.a if max(y.b,end.b)<=0 else mag(z)
   slope+=a*(1 if i==j else 2)
 A=sum(max(0,(w[i]-t*((i==0)-(i==1))+t*p[i]).b) for i in range(48))
 print("upper bounds on chord slope, A",float(slope/8),float(A))
 assert slope/8<F('-.50') and A<F('.39')
check(F('7.7128'),F('7.7136'),I('.351','.353'))
