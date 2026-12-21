from fractions import Fraction as R
from math import factorial as fac,isqrt
from functools import lru_cache
assert __debug__
eta=R(831,1000)
def poly(x,n,start=1):
 return sum((-x)**i/(fac(i)*(2*i+1)) for i in range(n+1))
@lru_cache(None)
def bounds(s):
 return (R(397,1000)*poly(R(51,100)*s*s,5),
  min(R(1,4)/s if s else 1,R(283,1000)*poly(R(92,100)*s*s,4)),
  sum((-R(501,1000)*s*s)**j/fac(j) for j in range(10)))
count=0
def test(l,h,u,v,a,b,depth=0):
 global count
 count+=1
 # s, r, p
 V,F,exp=bounds(h);F=bounds(l)[1]
 e=eta*(b*v+F-l*u*u)
 if V>e or (1-eta*b)*u+eta*l*u*u>eta*F:return
 if 2*l*u>b:return
 z=2*h*v/a
 if z<1:
  t=v/a*(1+z/2+z*z/(3*(1-z)))+h*h/115
  if t<2:
   G=R(39894,100000)*(1+sum((-1)**j*t**(2*j+2)/(2**j*fac(j)*(2*j+1)*(2*j+2)) for j in range(6)))-t/2-R(13,1000)
   pq=a*(a-2*h*v)
   if G>0 and (1-eta*b)*u+eta*l*u*u+R(isqrt(10**14*pq.numerator//pq.denominator),10**7)*exp*G>eta*F:return
 assert depth<43,(l,h,u,v,a,b)
 if h-l>=max(v-u,b-a):
  m=(l+h)/2;test(l,m,u,v,a,b,depth+1);test(m,h,u,v,a,b,depth+1)
 elif v-u>=b-a:
  m=(u+v)/2;test(l,h,u,m,a,b,depth+1);test(l,h,m,v,a,b,depth+1)
 else:
  m=(a+b)/2;test(l,h,u,v,a,m,depth+1);test(l,h,u,v,m,b,depth+1)
test(R(0),R(9,5),R(0),R(3,2),R(606,1000),R(1))
print('high boxes',count)
