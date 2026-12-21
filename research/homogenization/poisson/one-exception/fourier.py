"""Upper bounds for the Fourier comparison by rational arithmetic."""
from fractions import Fraction as Q
from math import factorial
assert __debug__
T=10**12
def fl(x):return (x.numerator*T)//x.denominator
def ce(x):return -fl(-x)
def ex(x,k=32):return sum(x**i/factorial(i) for i in range(k+1))
# pi
def at(x,k):return sum(Q((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(k))
pi=Q('3.14159'); P=Q('3.14160')
assert pi<16*at(5,28)-4*at(239,9)<16*at(5,29)-4*at(239,10)<P
assert (Q(1,4)-1/pi**2-Q(1,12))/pi**2<Q('.0067')
# exp(-z) <= (1+1/5000)^(-floor(5000 z))
u=[T]
for _ in range(20*5000):u.append((u[-1]*5000+5000)//5001)
# middle range: .29 to 6
M=512
table=[]
for i in range(1609):
 x=Q(i,M);y=x+Q(1,M)
 assert x<pi
 b=1-sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(11))
 table.append((fl(Q('.999')*b),ce(y*(1+y*y/32)/6/M),ce((Q(1,12)+Q('.0067')*y*y)/M)))
assert y>P
tail=[]
for i in range(400):
 x=Q('3.14')+Q(i,16); y=x+Q(1,16)
 tail.append((fl(x*x/2),ce(1/x-1/y)))
tail.append((fl(y*y/2),ce(1/y)))
top=0
for j in range(145,3000):
 a=j*j*5000;b=(j+1)**2
 den=T*500**2
 val=sum(u[min(100000,a*l//den)]*(b*g+500**2*h) for l,g,h in table)
 val+=500**2*sum(u[min(100000,a*l//den)]*h for l,h in tail)
 top=max(top,2*Q(val,T*T*500**2)/pi)
print('middle',float(top));assert top<Q('.30')
# large r
for R,B in [(6,Q('.13')),(30,Q('.1091'))]:
 c=Q('.999')*(1-Q(3,R**2))
 assert Q('1.254')**2>P/2 and Q('.999')*2/P**2>Q('.2')
 invroot=Q('1.046') if R==6 else Q('1.003')
 assert c*invroot**2>1
 v=1/(6*c)+1/(96*c*c*R*R)+Q('1.254')*invroot/R*(Q(1,12)+Q('.0067')/(c*R*R))
 assert (1+P**2/32)/6<Q('.22') and Q(1,12)+Q('.0067')*P**2<Q('.16')
 v+=(Q('.22')+Q('.16')/(6*R))*Q('2.5')/ex(Q('7.2'))
 v+=1/(pi*ex(Q(30)))
 print('large',R,float(2*v/pi));assert 2*v/pi<B
assert Q('.10')**2/12<Q('.001')
assert Q(1,2)*(Q(1,10)+1/ex(Q(5)))<Q('.054')
assert ex(Q(1))-0 >Q('2.718')
assert 1/ex(Q('.95')-1/ex(Q(5)))<Q('.40')
assert 1-Q('.908')*Q('1.101')==Q('.000292')
assert Q('.000292')*Q('.52')+Q('.908')*Q('.0054')>(Q('.11')+Q('.908')*Q('.198'))/60
assert Q('.9198')-Q('.11')*Q('2.2')/60>Q('.908')
assert 1-1/ex(Q('2.42'))>Q('.908')
# Length-dependent margins and word-specific log gaps
from pathlib import Path
rows=[list(map(int,l.split())) for l in Path('cert.log').read_text().splitlines()]
assert len(rows)==37 and [v[:2] for v in rows]==[list(map(int,l.split()[:2])) for l in Path('jobs').read_text().splitlines()]
assert rows[0][:2]==[3,3] and rows[-1][1]==0 and all(a[1]+1==b[0] for a,b in zip(rows,rows[1:]))
for l,e,g,o,x,y in rows:
 assert Q(x,2**44)>Q('.00549' if l==3 else '.0062') and Q(y,2**44)>Q('.04')
assert sum(x[2] for x in rows)==64774901 and sum(x[3] for x in rows)==100233
for k,delta,w in [(41,'.00549',1),(37,'.0062',1),(35,'.00549',Q(19,27)),(31,'.0062',Q(175,256))]:
 margin=Q('.000292')*Q('.52')+Q('.908')*Q(delta)-Q('.1091')*(1+Q('.908')*w)/k
 print('threshold',k*k,'margin',float(margin));assert margin>0
assert Q('2.2')/30<Q('.10') and Q('.9198')-Q('.1091')*Q('2.2')/30>Q('.908')
print('PASS')
