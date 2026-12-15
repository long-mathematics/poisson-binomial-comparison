import numpy as np
rng=np.random.default_rng(14514)
w,p=np.polynomial.legendre.leggauss(24);w=(1+w)/2;p=p/2
for n in [3,4,5,6,12,50,200]:
 for m in range(5):
  z=(1-rng.random((n,1800))**(m+1))*np.exp(1j*(rng.random((n,1800))-.5)*6*(.2**m))
  x=(1-abs(z)**2)/2; y=abs(1-z)**2/2; a=x.sum(0)
  r=np.zeros_like(x)
  for t,s in zip(w,p):
   r+=2*t*s*np.exp(-t*(a-x)-(1-t)*(1-2/n)*a)
  assert np.all(abs(z.mean(0)**n-z.prod(0))<=(r*y).sum(0)+1e-10)
  assert np.all((x*r).sum(0)<=1-(1-x).prod(0)+1e-10)
 print(n,'ok')
