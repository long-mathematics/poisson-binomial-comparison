"""Independent fixed point audit. Run with python3, assertions enabled."""
import sys
assert __debug__
from functools import lru_cache
Q=10**36
L=2**24
C=907678205
M=10**9
def masses(X):
 m=X//L
 p=[0]*(2*m+201)
 p[m]=Q
 for i in range(m,0,-1):p[i-1]=p[i]*i*L//X
 for i in range(m+1,len(p)):p[i]=p[i-1]*X//(i*L)
 z=sum(p)
 return [a*Q//z for a in p]
@lru_cache(maxsize=50)
def table(X):
 p=masses(X)
 T=[Q]
 for a in p:T.append(T[-1]-a)
 return p,T,masses(2*X)[2*X//L]
def orig(X,k):
 p,T,q=table(X)
 g=T[k]-(X<k*L)*Q
 return X*p[k-1]+(X-k*L)*g if k else X*Q
count=[0,0]
def tangent(l,r,k,j):
 count[0]+=1
 X=(l+r)//2
 assert l<X<r and 2*X==l+r
 p,T,q=table(X)
 f=(2*M-C)*orig(X,k)-C*(abs(X-k*L)*Q+X*q)
 df=(2*M-C)*(T[k]-(X<k*L)*Q)*L-C*((1 if X>k*L else -1)*Q*L+((j+1)*L-2*X)*q)
 if f*L-abs(df)*(r-X)>Q*L*L//100000: return
 tangent(l,X,k,j);tangent(X,r,k,j)
@lru_cache(maxsize=500)
def gap(X,k):
 p=masses(X)[:128]
 v=p[:];v[0]+=Q
 h=1 if X>=k*L else -1
 w=[h*(i*L-X)*z for i,z in enumerate(p)]
 w[0]+=abs(X-k*L)*Q;w[1]-=abs(X-k*L)*Q
 # Sum positive entries of ordered rows via a sliding threshold
 idx=[i for i in range(2,128) if v[i]][::h]
 for i in (0,1):
  a=next((a for a,j in enumerate(idx) if w[i]*v[j]<=w[j]*v[i]),len(idx))
  idx.insert(a,i)
 a=len(idx);W=V=B=0
 for i in idx:
  while a:
   j=idx[a-1]
   if w[i]*v[j]+v[i]*w[j]<=0:break
   a-=1;W+=w[j];V+=v[j]
  B+=w[i]*V+v[i]*W
 return 4*M*orig(X,k)*Q-C*B
def small(l,r,k):
 count[1]+=1
 if k==5 and l*10000>77128*L and r*10000<77136*L:return
 if (min(gap(l,k),gap(r,k))-4*Q*Q*L//100000)*2*L>401*(r-l)**2*M*Q*Q:return
 x=(l+r)//2
 assert l<x<r,(l,r,k)
 small(l,x,k);small(x,r,k)
if __name__=='__main__':
 for j in range(3200):
  l=j*L//2;r=l+L//2
  for k in range(max(0,j//2-161),j//2+162):
   if max(l-k*L,k*L-r,0)**2>16*r*L:continue
   if k>=7:tangent(l,r,k,j)
   else:small(max(l,L//8) if k==0 else l,r,k)
 print("labelled tangent cells and unlabelled chord cells",count)
