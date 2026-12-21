// g++ -O3 -std=c++17 -fno-fast-math -ffp-contract=off poisson.cpp -o poisson
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <limits>
#include <cfenv>
using T=long double;
static_assert(std::numeric_limits<T>::digits>=64 && std::numeric_limits<T>::min_exponent<=-16000);
constexpr T target=.907678205L;
long long large_count=0,small_count=0;
T seed(T x,int n){
 T t=-x/n,s=1;
 for(int i=24;i>0;--i)s=1+t*s/i;
 for(;n>1;n/=2)s*=s;
 return s;
}
T exact(T x,int k,int h,T *out=nullptr){
 T d=h*(x-k),p=seed(x,128),v[128],w[128],a=0,b=0;
 for(int i=0;i<128;i++){
  if(h*(i-k)>0)a+=h*(i-k)*p;
  v[i]=p+(i==0);
  w[i]=h*(i-x)*p+d*((i==0)-(i==1));
  p*=x/(i+1);
 }
 for(int i=0;i<128;i++)for(int j=0;j<=i;j++)
   b+=(i==j?1:2)*fabsl(w[i]*v[j]+w[j]*v[i]);
 b/=8;
 if(out)*out=a/b;
 return a-target*b;
}
void checksmall(T l,T r,int k,int h,T a,T b,int depth){
 ++small_count;
 if(k==5&&l>7.7128L&&r<7.7136L)return;
 if(fminl(a,b)>1.e-10L+2000*(r-l)*(r-l)/8)return;
 if(depth>=26){printf("failed small %d %.15Lf %.15Lf %.12Lg\n",k,l,r,a);exit(1);}
 T m=(l+r)/2,c=exact(m,k,h);
 checksmall(l,m,k,h,a,c,depth+1);checksmall(m,r,k,h,c,b,depth+1);
}
T point(T x,int k,int h,int j){
 T p=seed(x,8192),s=0;
 for(int i=0;i<k;i++){s+=p;p*=x/(i+1);}
 T a=x*p+(x-k)*(1-s-p);
 if(h<0)a-=x-k;
 p=seed(2*x,8192);
 for(int i=1;i<=j;i++)p*=2*x/i;
 return a-target*(a+h*(x-k)+x*p)/2;
}
void checklarge(T l,T r,int k,int h,int j,T a,T b,int depth){
 ++large_count;
 if(fminl(a,b)>1.e-7L+4*(r-l)*(r-l)/8)return;
 if(depth>=20){printf("failed label %d %.15Lf %.15Lf %.12Lg\n",k,l,r,a);exit(1);}
 T m=(l+r)/2,c=point(m,k,h,j);
 checklarge(l,m,k,h,j,a,c,depth+1);checklarge(m,r,k,h,j,c,b,depth+1);
}
int main(){
 if(fegetround()!=FE_TONEAREST)return 1;
 for(int j=0;j<3200;j++){
  T l=j*.5L,r=l+.5L;
  for(int k=0;k<=1760;k++){
   int h=l>=k?1:-1;
   T gap=h>0?l-k:k-r;
   if(gap*gap>16*r)continue;
   if(k<=6){
    if(r>32)return 2;
    T a=k==0&&j==0?.125L:l;
    checksmall(a,r,k,h,exact(a,k,h),exact(r,k,h),0);
   }else checklarge(l,r,k,h,j,point(l,k,h,j),point(r,k,h,j),0);
  }
 }
 T z=0;exact(7.71318L,5,1,&z);
 printf("small %lld labelled %lld witness %.15Lf\n",small_count,large_count,z);
 return z<.907678205L-1.e-10L?0:3;
}
