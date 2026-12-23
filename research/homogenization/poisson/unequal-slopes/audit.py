"""Rational cross-checks for the analytic constants, independent of the cone search."""
from fractions import Fraction as F
from math import factorial
from itertools import product
C=F('.908')
q=C/27
assert 1-30*q<0
assert F('.18')*(1+54*q)<F('.52')
assert F(5**5,120)<F('.18')*sum(F(5**k,factorial(k)) for k in range(20))
assert F(2,1)**2<5*F('.9')**2
def expupper(t):
    return sum(t**i/factorial(i) for i in range(15))+t**15/factorial(15)/(1-t/16)
assert 2*expupper(F(1,20))<F('3.14159')*F('.82')**2
h=F('.03')
assert F(1,64*6)/(1-h*h/20)<F('.0511')**2
assert F(1,4*16*2)/(1-h*h/12)<F('.08842')**2
r=F('1.291')
assert r*r>F(5,3)
assert F('.0511')*(1+C*(r-F(4,9)))<F('.0905')
assert F('.08842')*2*(1+2*C/9)<F('.2126')
assert (F('.82')*C/9)**2<2*F('.059')**2
assert F('.052')*(1+C*r)<F('.114')
assert F('.052')*C*r/2<F('.031')
assert F('.089')*(1+2*C/3)<F('.144')
assert (C*F(8,27)/4)**2*F(3,2)<F('.083')**2
assert (C*F(6,27)/8)**2/2<F('.018')**2
# Verify the word polynomial and moment identities at enough rational points.
for t in range(1,8):
    w=F(t,4)
    a=1+w/2
    z=1-w/a
    avg=sum(1-z**word.count(0) for word in product(range(3),repeat=3))/27
    assert w-C*a*avg==(1-C)*w+C*w*w/a*(F(1,3)-w/(27*a))
for t in range(5):
    u=F(t,4)
    vals=(0,u,1-u)
    words=list(product(range(3),repeat=3))
    v=[sum(vals[i] for i in w) for w in words]
    assert sum(v)==27
    assert sum(a*a for a in v)==27*(F(2,3)+u*u+(1-u)**2)
    assert sum(w.count(0)*a for w,a in zip(words,v))==18
print('Analytic constants and word identities passed.')
def cost(r):
    return F('.0905')+F('.2126')*r+F('.059')*r*r
assert F('.0055')*F(41,49)>F('.20')**2*cost(F(1,10))
assert q*F(25,4)>F('.20')*cost(F(5,2))
print('Additional special-distance regimes passed.')
