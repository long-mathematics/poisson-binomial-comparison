"""Exact score correction and scalar bounds. Run with python3, assertions on."""
from fractions import Fraction as Q
from itertools import combinations,product
C=Q('.908')
a=(1-13*C/27)/2
b=7*C/54
A=[(0,97),(80,73),(140,40),(180,5),(220,-40),(250,-82),(1000*a,-141)]
A=[(Q(x)/1000,Q(y)/1000)for x,y in A]
Z=[Q(i,10)for i in (0,2,4,6,8,10,12,14,16,20,25,30)]
F=[Q(i,1000)for i in (58,65,76,91,109,130,151,172,194,239,297,355)]
slopes=[(g-f)/(y-x)for x,y,f,g in zip(Z,Z[1:],F,F[1:])]+[b]
assert sorted(slopes)==slopes and slopes[0]>=0
def B(x):return max(f+l*(abs(x)-z)for f,l,z in zip(F,slopes,Z))
def low(x):return max(l*x+k for l,k in A)
u=(1-C)/4
assert a/2-u==b
L=Q('.35')
S=sorted({Q(0),L,Q(5)}|{(k-j)/(m-l) for (l,k),(m,j)in combinations(A,2) if 0<(k-j)/(m-l)<5})
def clip(x):return min(1,x/L)
def gap(x,y,d):return (low(x)+low(y))/2+d*u*(x*clip(y)+y*clip(x))-B(x+d*y)
for d in (-1,1):
    r=min((gap(x,y,d),x,y)for x,y in product(S,S)if d<0 or min(x,y)<=L)
    print('sign',d,'minimum',r)
    assert r[0]>(Q('.0067') if d<0 else Q('.0055'))
assert low(5)==a*5-Q('.141')
# Divide finite gap by s^2, substitute s=.2 on 0<=r<=1, use interval lower sums.
def check():
    N=10000
    def K(w):
        a=1+w/2
        return C/a*(Q(1,3)-w/(27*a))
    def cost(r,w):
        return Q('.083')*r+Q('.2')*(Q('.114')+Q('.031')*w+Q('.144')*r+Q('.018')*r*r)
    def cell(i):
        r,h=Q(i,N),Q(i+1,N)
        return max(0,Q('.125')-Q('.225')*h)+K(h/5)*r*r-cost(h,h/5)
    print('finite gap',min(map(cell,range(N))))
    assert min(map(cell,range(N)))>0
    # r >= 1, use w <= .5 through 2.5, then divide by r^2
    assert K(Q('.5'))>cost(1,Q('.5'))
    assert K(Q(2))*Q('2.5')**2>cost(Q('2.5'),2)
check()
# Multiply the margin at s=.1 by 27*1000000*N^3.
N=400
worst=None
for i in range(N):
    j=i+1
    k=min(j,N-i)
    for l in range(3*N//2):
        h=l+1
        lo=max(5500*(N*N-j*j-k*k),550*i*l)+120*i*l+i*max(0,25000*i-45000*h)
        cost=905*N*N+2126*h*N+590*h*h
        val=27*N*(lo-cost)+90800*l*l*max(N,2*i)
        if worst is None or val<worst:worst=val
print('arbitrary experiment',worst)
assert worst>0
assert 90800*9>27*(905*4+2126*6+590*9)
