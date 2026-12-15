import numpy as np
rng=np.random.default_rng(203)
for n in [2,3,4,5,7,15,50]:
 X=rng.normal(size=(n,100000))
 s=X.sum(axis=0)
 err=np.sinh(abs(s-X)-abs(X)).sum(0)-(n-2)*abs(np.sinh(s))
 assert (err/(np.cosh(s)*n)).max()<1.e-12
 print(n, (err/(np.cosh(s)*n)).max())
