#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <algorithm>
#include <limits>
#include <cfenv>
using namespace std;
using T=double;
constexpr int N=68;
constexpr T c=.907678205;
static long long calls;
struct Poi{
 T p[N];
 Poi(T x){
  T a=1;
  for(int i=21;i;i--)a=1-(x/128)*a/i;
  for(int i=0;i<7;i++)a*=a;
  p[0]=a;
  for(int i=1;i<N;i++)p[i]=p[i-1]*x/i;
 }
};
struct Data{
 T v[N],w[N],a[19],b[19],p[N],q[N];
 Data(T u,T x,T t,T h){
  if(h&&h<1./131072)abort();
  T r=1-abs(t);
  Poi U(u-h*t),V(u+h*t),X(x+h*r),Y(x-h*r);
  for(int i=0;i<N;i++){
   p[i]=(X.p[i]+Y.p[i])/2;
   q[i]=h?(X.p[i]-Y.p[i])/(2*h):r*((i?X.p[i-1]:0)-X.p[i]);
   T a0=(U.p[i]+V.p[i])/2;
   T b0=h?(U.p[i]-V.p[i])/(2*h):t*(U.p[i]-(i?U.p[i-1]:0));
   v[i]=p[i]+a0;w[i]=q[i]+b0;
   if(i<19)a[i]=a0,b[i]=b0;
  }
 }
};
struct Test{
 T sign[19][N];
 Test(Data m){
  for(int i=0;i<19;i++)for(int j=0;j<N;j++)
   sign[i][j]=(m.a[i]*m.q[j]+m.b[i]*m.p[j]>=0)?1:-1;
 }
};
T gap(Data d, const Test& m){
 T A=0,B=0;
 for(int i=0;i<N;i++){
  #pragma omp simd reduction(+:B)
  for(int j=0;j<i;j++)B+=abs(d.w[i]*d.v[j]+d.v[i]*d.w[j]);
  B+=abs(d.w[i]*d.v[i]);
 }
 for(int i=0;i<19;i++){
  #pragma omp simd reduction(+:A)
  for(int j=0;j<N;j++)A+=m.sign[i][j]*(d.a[i]*d.q[j]+d.b[i]*d.p[j]);
 }
 return A/2-c*B/4;
}
void visit(T a,T b,T l,T r,T s,T t,T m,T n,int depth=0){
 calls++;
 if(l>0&&r<a)return;
 if(m*min(abs(s),abs(t))>b||m*(1-max(abs(s),abs(t)))>r)return;
 if(b<=1./512 && l>=7.25 && r<=8.25 && s>=.1875 && t<=.34375)return;
 if(depth>95){printf("fail %.12g %.12g %.12g %.12g %.12g %.12g %.12g %.12g\n",a,b,l,r,s,t,m,n);exit(1);}
 T h=b-a,k=r-l,f=t-s,g=n-m;
 T y=(a+b)/2,x=(l+r)/2,z=(s+t)/2,d=(m+n)/2;
 T err=2*(h*h+k*k+g*g*.34)+2.25*n*f*f+3e-7;
 if(err<.3&&f<=.25&&n*max(abs(s),abs(t))<=a+.03125&&n*(1-min(abs(s),abs(t)))<=l+.03125){
  Test P(Data(y,x,z,d));
  bool ok=true;
  for(T u:{a,b})for(T w:{l,r})for(T j:{s,t})for(T v:{m,n})if(ok&&gap(Data(u,w,j,v),P)<err)ok=false;
  if(ok)return;
 }
 T K=k,H=h,F=f*max(2.,n),G=g*.625;
 if(K>=H&&K>=F&&K>=G){visit(a,b,l,x,s,t,m,n,depth+1);visit(a,b,x,r,s,t,m,n,depth+1);}
 else if(H>=F&&H>=G){visit(a,y,l,r,s,t,m,n,depth+1);visit(y,b,l,r,s,t,m,n,depth+1);}
 else if(F>=G){visit(a,b,l,r,s,z,m,n,depth+1);visit(a,b,l,r,z,t,m,n,depth+1);}
 else{visit(a,b,l,r,s,t,m,d,depth+1);visit(a,b,l,r,s,t,d,n,depth+1);}
}
int main(int argc,char** argv){
 if(fegetround()!=FE_TONEAREST)return 1;
 for(int j=atoi(argv[1]);j<atoi(argv[2]);j++)for(int s:{-1,0}){
  visit(0,.8125,j,j+1,s,s+1,0,8);
  printf("%d %d %lld\n",j,s,calls);fflush(stdout);
 }
}
