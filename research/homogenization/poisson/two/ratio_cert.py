"""Exact rational thresholds for F/G at Poisson midpoint >=4/5."""
from functools import lru_cache
from fractions import Fraction as R
assert __debug__
Q=10**40
# probabilities rounded down from mode-relative weights
@lru_cache(20000)
def mass(x):
 a,b=x.as_integer_ratio()
 m=a//b
 p=[0]*180
 p[m]=Q
 for j in range(m,0,-1):p[j-1]=p[j]*b*j//a
 for j in range(m+1,180):p[j]=p[j-1]*a//(j*b)
 z=sum(p)
 return [y*Q//z for y in p]
@lru_cache(30000)
def gap(u,r):
 a=u*r
 if a:
  p=mass(u+a);q=mass(u-a)
  U=V=G=0
  for i,j in zip(p,q):
   G+=V*i-U*j
   U+=i;V+=j
  F=sum(abs(i-j) for i,j in zip(mass(2*(u+a)),mass(2*(u-a))))
  return (2406*G-1000*F)/(4000*Q**2*a)
 p=mass(u);q=mass(2*u)
 G=sum(i*(i+j) for i,j in zip(p,[0]+p))
 return R(1203*G-2000*max(q)*Q,1000*Q**2)
def check(l,h,a,b,depth=0):
 global count
 count+=1
 # fixed u, vary r. fixed r, vary u
 m=min(gap(x,y) for x in [l,h] for y in [a,b])
 assert m>R(1,10**12) and depth<45,(l,h,a,b,m)
 if m>R(1,10**12)+10*(4*(h-l)**2+h*h*(b-a)**2):return
 if 2*(h-l)>=h*(b-a):
  t=(l+h)/2
  check(l,t,a,b,depth+1);check(t,h,a,b,depth+1)
 else:
  t=(a+b)/2
  check(l,h,a,t,depth+1);check(l,h,t,b,depth+1)
count=0
if __name__=='__main__':
 check(R(4,5),R(12),R(0),R(1))
 print("ratio boxes",count, gap.cache_info())
