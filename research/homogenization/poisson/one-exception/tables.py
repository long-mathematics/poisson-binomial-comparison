from fractions import Fraction as F
from math import factorial
from pathlib import Path
assert __debug__
T=1<<44
def floor(a):return a.numerator//a.denominator
def ceil(a):return -floor(-a)
def at(x,k):
 return sum(F((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(k))
lo=16*at(5,28)-4*at(239,9)
hi=16*at(5,29)-4*at(239,10)
assert F('3.14159')<lo<hi<F('3.14160')
c=F('.39894228040143267793')
assert c*c*2*hi<1<(c+F(1,10**20))**2*2*lo
L=sum(2*F(1,(2*k+1)*3**(2*k+1)) for k in range(18))
assert F(69314718055994,10**14)<L<L+F(3,3**37)<F(69314718055995,10**14)
assert 12193974156572 < L*T < (L+F(3,3**37))*T < 12193974156573
with open('jobs','w') as f:
 def tr(n):
    if n==0:
        z=sum(F(1,factorial(i)) for i in range(30))
        return 1/z,1/(z+F(2,factorial(30)))
    return F(n-1,n)**n,F(n-1,n)**(n-1)
 ends=list(range(3,24))+[24,26,28,30,33,36,40,45,51,58,68,82,101,135,201,401,0]
 for l,e in zip(ends,ends[1:]):
    r=e-1 if e else 0
    p,a=tr(l);q,b=tr(r)
    print(l,r,ceil(q*T),ceil(a*T),floor((1-p-a)*T),ceil((1-q-b)*T) if r else ceil((1-2*b)*T),ceil(F(l,l-1)*T),floor(F(1,r)*T) if r else 0,file=f)
# phi, Phi tables at i/4096
M=10**50
C=floor(c*M);E=10**30
assert F(2*32**161,factorial(161))<F(1,10**40)
with open('normal','w') as f:
 for i in range(8*4096+1):
    v=i*i;d=2*4096**2
    a=b=M
    for j in range(1,161):
        a=-a*v//(j*d)
        b+=a
    # recurrence error at most 161 exp(32) units, series tail < 1e-40
    z=10**20
    pl=(b-z)*C//M; pu=((b+z)*(C+E)+M-1)//M
    assert pl>0
    u=w=M
    for j in range(160,0,-1):
        h=4096**2*(2*j+1)
        u=M+u*v//h; w=M+(w*v+h-1)//h
    w+=1+M//10**40
    l=M//2+pl*u*i//(4096*M)
    h=M//2+(pu*w*i+4096*M-1)//(4096*M)
    print(pl*T//M,(pu*T+M-1)//M,l*T//M,(h*T+M-1)//M,file=f)
