#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <algorithm>
#include <limits>
#include <cfenv>
using namespace std;
using T=double;
constexpr int N=56;
constexpr T c=.907678205;
static long long calls;
struct Poi{
 T p[N],d[N];
 Poi(T x){
  T a=1;
  for(int i=22;i;i--)a=1-(x/64)*a/i;
  for(int i=0;i<6;i++)a*=a;
  p[0]=a;d[0]=-a;
  for(int i=1;i<N;i++)p[i]=p[i-1]*x/i,d[i]=p[i-1]-p[i];
 }
};
struct Test{
 bool pos[15][N];
 Test(T u,T x,T t){
  Poi U(u),X(x);
  for(int i=0;i<15;i++)for(int j=0;j<N;j++)
   pos[i][j]=((1-abs(t))*U.p[i]*X.d[j]-t*U.d[i]*X.p[j]>0);
 }
};
T gap(T u,T x,T t, const Test& m){
 Poi U(u),X(x);
 T w[N],v[N],A=0,B=0;
 T b=1-abs(t);
 for(int i=0;i<N;i++){
  w[i]=b*X.d[i]-t*U.d[i];v[i]=X.p[i]+U.p[i];
  for(int j=0;j<i;j++)B+=abs(w[i]*v[j]+v[i]*w[j]);
  B+=abs(w[i]*v[i]);
 }
 for(int i=0;i<15;i++)for(int j=0;j<N;j++)if(m.pos[i][j])A+=b*U.p[i]*X.d[j]-t*U.d[i]*X.p[j];
 return A-c*B/4;
}
void visit(T a,T b,T l,T r,T s,T t,int depth=0){
 calls++;
 T h=b-a,k=r-l,f=t-s;
 // special region
 if(b<=1./512 && l>=7.25 && r<=8.25 && s>=.1875 && t<=.34375)return;
 if(depth>76){printf("fail %.12g %.12g %.12g %.12g %.12g %.12g\n",a,b,l,r,s,t);exit(1);}
 T y=(a+b)/2,x=(l+r)/2,z=(s+t)/2;
 T err=2*(h*h+k*k)+1e-9;
 if(err<.3 && f<=.25){
  Test m(y,x,z);
  bool ok=true;
  for(T u:{a,b})for(T w:{l,r})for(T j:{s,t})if(ok&&gap(u,w,j,m)<err)ok=false;
  if(ok)return;
 }
 if(k>=h&&k>=f*3){visit(a,b,l,x,s,t,depth+1);visit(a,b,x,r,s,t,depth+1);}
 else if(h>=f*3){visit(a,y,l,r,s,t,depth+1);visit(y,b,l,r,s,t,depth+1);}
 else{visit(a,b,l,r,s,z,depth+1);visit(a,b,l,r,z,t,depth+1);}
}
int main(){
 if(fegetround()!=FE_TONEAREST)return 1;
 for(int j=0;j<10;j++)for(int s:{-1,0}){
  visit(0,.4453125,j,j+1,s,s+1);
  printf("%d %d %lld\n",j,s,calls);fflush(stdout);
 }
}
