"""Rebuild twice the pooled derivative from its negative support only."""
from fractions import Fraction as F
from math import factorial as fact
from collections import defaultdict
assert __debug__
u=[F(1,fact(i)) for i in range(804)]
# keys (degree in x, degree in y)
def v(i):
 return [(i,1,u[i])]+([(0,0,1)] if i==0 else [])
def w(i):
 a=[(i,1,i*u[i]),(i+1,1,-u[i])]
 if i<2:a.extend([(1,0,1-2*i),(0,0,-5*(1-2*i))])
 return a
neg=[(0,j) for j in range(1,6)]+[(1,j) for j in range(1,802)]+[(i,j) for i in range(2,8) for j in range(i,16-i)]
C=defaultdict(F)
for i,j in neg:
 for a,b in {(i,j),(j,i)}:
  for k,l,n in w(a):
   for r,s,m in v(b):C[k+r,l+s]-=n*m
def U(j):return u[j] if 0<=j<=801 else 0
def J(j):return (2**j-2-2*j)*u[j] if 4<=j<=15 else 0
for j in range(810):
 d=(j==1)-5*(j==0)
 a=(5-j)*u[j] if j<5 else 0
 f=a-5*(j==0)+U(j-1)-5*U(j)
 g=(U(j-1) if 2<=j<=6 else 0)+(j==6)*u[5]+U(j-2)-U(j-1)+(j==803)*u[801]-(j in [2,3])-F(j,2)*J(j)+J(j-1)
 assert [C[j,l] for l in range(3)]==[d,f,g]
assert all(k<804 and l<3 or not n for (k,l),n in C.items())
def h(j):return C[j,1]-((5-j)*u[j] if 0<=j<5 else 0)
for j in range(808):
 L=h(j)-(j*h(j)-h(j-1)-5*((j+1)*h(j+1)-h(j)))
 assert L==20*(j==0)-5*(j==1)+u[801]*((j==803)-10*(j==802)+25*(j==801))
print('Negative support, all coefficients and stationarity identity verified')
