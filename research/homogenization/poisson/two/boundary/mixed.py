from fractions import Fraction as F
from math import isqrt,factorial
assert __debug__
def atan(q,n):
 return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n+1))
lo=16*atan(5,19)-4*atan(239,20)
hi=16*atan(5,20)-4*atan(239,19)
a=F('0.3989422804014326779');b=F('1.1283791670955125738')
for x,y in [(a,F(1,2)),(b,4)]:
 assert x*x*hi<y<(x+F(1,10**19))**2*lo
def series(x,y):
 z=F(0)
 for i in range(30,-1,-1):z=F(1,2*i+1)-y*z/(i+1)
 return x*z
def phi(x):return a*series(x,x*x/2)
t=F(5,6)
assert 2*phi(F(3,2))>F('.86')
e=sum(F((-2)**i,factorial(i)) for i in range(31))
assert 2*(a*e-1+2*phi(F(2)))<F('.016999')
mins=[1]*3
for i in range(6144):
 s=F(2*i+1,8192)
 E=t*b*series(s,s*s)/2
 if i<1792:
  u=1-4*s*s
  tail=F(17,1000)*F(1+isqrt(10**24*u.numerator//u.denominator),10**12)
  ws=[(0,F('.72')),(1,F('.968')+s*s/2)]
 else:ws=[(2,F('.8'))]
 for j,w in ws:
  p,q=phi(w+s),phi(w-s)
  A,B=p-q,p+q
  if j==2:g=A-(t-B)**2/(2*t)-E
  else:g=(A-E)/s-tail-((t-B)**2/t if j==0 else 2*max(0,2*t-1-B))
  assert g>F(3,1000),(i,j,float(g))
  mins[j]=min(mins[j],g)
print('midpoint minima',list(map(float,mins)))
