import numpy as np
from scipy.optimize import least_squares,brentq
from scipy.special import gammaln,betainc
from math import comb

def phi(n,k,t):
    if not (0<=t<=n): return 0.
    if n==1:return 1.
    if (k<0 or k>=n): return 0.
    p=t/n
    if p==0:return float(k==0)
    if p==1:return float(k==n-1)
    return float(np.exp(gammaln(n)-gammaln(k+1)-gammaln(n-k) + k*np.log(p)+(n-1-k)*np.log1p(-p)))

def e(n,k,P,Q):
    # beta normalized via counts
    return 1-(betainc(k+1,n-k,Q/n)-betainc(k+1,n-k,P/n))

def tie_partner(r,g,x):
    m=r+g; A=r-x
    lev=r*np.log(A)+g*np.log(m-A)
    def f(y):return r*np.log(r+y)+g*np.log(g-y)-lev
    return brentq(f,1e-14,g*(1-1e-14),xtol=1e-14)

def ctx(r,g,s,j,x,e0,z,th,details=False):
    m=r+g;ell=s+j;n=m+ell;k=r+s-1
    y=tie_partner(r,g,x);A=r-x;B=r+y;C=s-e0;D=s+z;U=A+C;V=B+D
    O=e(m,r-1,A,B);W=e(ell,s-1,C,D)
    X=phi(n,k,U);Y=phi(n,k,V);gamC=phi(ell,s-1,C);gamD=phi(ell,s-1,D)
    fA=th*phi(m,r-1,A)+(1-th)*phi(m,r,A)
    fB=th*phi(m,r-1,B)+(1-th)*phi(m,r,B)
    residuals=np.array([X-W*fA,Y-W*fB,X-O*gamC,Y-O*gamD])
    if not details:return residuals
    yp=x*(r+y)*(g-y)/(y*(r-x)*(g+x));alpha=O/(phi(m,r-1,A)+yp*phi(m,r-1,B));beta=yp*alpha
    pU=k/U-(n-1-k)/(n-U);pV=k/V-(n-1-k)/(n-V)
    qC=(s-1)/C-j/(ell-C);qD=(s-1)/D-j/(ell-D)
    faA=th*phi(m,r-1,A)*(r-1)/A +(1-th)*phi(m,r,A)*r/A
    # better f'(t)= θ phi*( (r-1)/t -g/(m-t) ) + etc
    fpa=th*phi(m,r-1,A)*((r-1)/A-g/(m-A))+(1-th)*phi(m,r,A)*(r/A-(g-1)/(m-A))
    fpb=th*phi(m,r-1,B)*((r-1)/B-g/(m-B))+(1-th)*phi(m,r,B)*(r/B-(g-1)/(m-B))
    Z=alpha*X+beta*Y
    aa=(alpha**2*X*pU-beta**2*Y*pV)/Z
    bb=(alpha**2*X*qC-beta**2*Y*qD)/Z
    jj=W*(alpha**2*fpa-beta**2*fpb)/Z
    La=2-4*aa+bb+jj
    # active crossing rho
    P1=U;Q1=V
    rho=n*(np.log((n-P1)/(n-Q1)))/(np.log(Q1/P1)+np.log((n-P1)/(n-Q1)))
    comp=(ell*np.log((ell-C)/(ell-D)))/(np.log(D/C)+np.log((ell-C)/(ell-D)))
    return dict(r=r,g=g,s=s,j=j,x=x,y=y,e0=e0,z=z,th=th,A=A,B=B,C=C,D=D,U=U,V=V,O=O,W=W,aa=aa,bb=bb,jj=jj,Lambda=La,pU=pU,pV=pV,qC=qC,qD=qD,rho=rho,comp=comp,err=np.linalg.norm(residuals),pooled_overlap=e(n,k,U,V),S=e(n,k,U,V)-O*W)


if __name__ == "__main__":
    from scipy.optimize import brentq
    from scipy.special import betainc
    import numpy as np
    rng = np.random.default_rng(20261110)
    def lh(n,k,P): return k*np.log(P)+(n-k)*np.log(n-P)
    def upper(n,k,P):
        L=lh(n,k,P)
        return brentq(lambda Q: lh(n,k,Q)-L,k+1e-12,n-1e-12)
    shapes=[(r,g,s,j) for r,g in [(1,1),(1,2),(1,5),(1,20),(1,100),(2,1),(5,1),(20,1),(100,1)]
             for s,j in [(2,1),(2,2),(3,1),(3,3),(5,1),(5,5),(20,1),(20,10)]]
    samples=negative_M=negative_OC=negative_PB=0
    minimum_PB=(1e9,None)
    minimum_M_at_contact=(1e9,None)
    for r,g,s,j in shapes:
      m=r+g;ell=s+j;n=m+ell;t=r+s;k=t-1
      for _ in range(200):
        x=float(rng.uniform(.0001,.999));e0=(1-x)*rng.uniform(.0001,.999)
        A=r-x;y=tie_partner(r,g,x);B=r+y;C=s-e0;U=A+C
        try:
          Dmax=min(upper(ell,s,C),upper(n,t,U)-B)
          if Dmax<=C: continue
          D=C+rng.uniform(0,1)*(Dmax-C);V=B+D
          O=e(m,r-1,A,B);yp=x*(r+y)*(g-y)/(y*(r-x)*(g+x))
          # Both densities in the denominator are necessary.
          alpha=O/(phi(m,r-1,A)+yp*phi(m,r-1,B));beta=yp*alpha
          X=phi(n,k,U);Y=phi(n,k,V);gC=phi(ell,s-1,C);gD=phi(ell,s-1,D)
          M=e(n,k,U,V)-alpha*X-beta*Y
          lower=X-O*gC
          if M< -1e-9: negative_M+=1
          if lower>=-1e-10 and M< -1e-9: negative_OC+=1
          pU=k/U-(n-1-k)/(n-U);pV=k/V-(n-1-k)/(n-V)
          qC=(s-1)/C-j/(ell-C);qD=(s-1)/D-j/(ell-D)
          pb=2+(alpha**2*gC*(qC-4*pU)+beta**2*gD*(4*pV-qD))/(alpha*gC+beta*gD)
          if pb<minimum_PB[0]: minimum_PB=(pb,(r,g,s,j,x,e0,D-s))
          if pb<0: negative_PB+=1
          samples+=1
        except (ValueError,ZeroDivisionError,FloatingPointError):continue
    print('shapes',len(shapes),'feasible',samples,'negative pooled Mills',negative_M,
          'negative Mills satisfying lower-contact inequality',negative_OC,
          'negative beta term (with source curvature dropped)',negative_PB,
          'minimum beta term',minimum_PB)
    print('All conclusions from this program are numerical diagnostics, not proofs.')
