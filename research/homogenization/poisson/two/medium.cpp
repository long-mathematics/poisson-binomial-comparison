#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cfenv>
using namespace std;
using T=long double;
const T E=.831L;
const int N=5200;
long long visits=0;
struct Data {
 T d[N],p[N],q[N],f,P0[N],Q0[N],D0[N];
 int n;
 void poi(T x,T *p,int n){
  int k=int(x);assert(k>0&&k<n-1);
  p[k]=1;
  for(int j=k;j>0;j--)p[j-1]=p[j]*j/x;
  for(int j=k+1;j<n;j++)p[j]=p[j-1]*x/j;
  T z=0;for(int i=0;i<n;i++)z+=p[i];
  for(int i=0;i<n;i++)p[i]/=z;
 }
 void init(T y,T s){
  assert(s==0||s>=1.L/65536);
  T a=y*(y+s),b=y*(y-s);
  f=0;
  for(int k:{2,1}){
   n=int(k*a+30*y+140);
   assert(n<N);
   poi(a*k,p,n);poi(b*k,q,n);
   for(int j=0;j<n;j++){
    d[j]=s?(p[j]-q[j])/(2*s):k*y*((j?p[j-1]:0)-p[j]);
    if(k==2)f+=abs(d[j])/4;
   }
  }
  for(int j=0;j<n;j++)P0[j]=p[j],Q0[j]=q[j],D0[j]=d[j];
  for(int i=1;i<n;i++)p[i]+=p[i-1],q[i]+=q[i-1],d[i]+=d[i-1];
 }
};
struct Box{
 Data A[4];
 T y,s,h,k;
 bool good(T a,T b,int o,T p0,T beta,int depth){
  T r=(a+b)/2;
  // pick a common threshold using one corner
  int lo=-1,hi=A[0].n-1;
  while(hi-lo>1){
   int j=(lo+hi)/2;
   T P=A[0].P0[j],Q=A[0].Q0[j];
   T D=A[0].D0[j];
   if(o<0)swap(P,Q);
   if(D*p0+o*r*(beta*P+(1-beta)*Q)<0)lo=j;else hi=j;
  }
  int j=o>0?lo:hi-1;
  T slack=1;
  for(int i=0;i<4;i++){
   auto& d=A[i];
   T P=j<0?0:d.p[j],Q=j<0?0:d.q[j],D=j<0?0:d.d[j];
   T B=o>0?1-beta*P-(1-beta)*Q:beta*Q+(1-beta)*P;
   T L=B-E*p0,R=E*(1-2*beta)*(s+(i%2)*k);
   T v=R>0?clamp(-L/(2*R),a,b):(L>0?a:b);
   slack=min(slack,-p0*D-E*d.f+v*(L+R*v));
  }
  T loss=(10+2*b)*h*h+(2+b)*k*k+1e-8L;
  if(slack>loss)return true;
  if(depth>=14||slack<loss-(b-a)*3)return false;
  return good(a,r,o,p0,beta,depth+1)&&good(r,b,o,p0,beta,depth+1);
 }
 bool run(){
  for(int i=0;i<4;i++)A[i].init(y+h*(i/2),s+k*(i%2));
  for(int o:{1,-1})
   if(!good(0,3,o,1,0,0)||!good(0,3,o,.606L,.25L,0))return false;
  return true;
 }
}box;
void visit(T y,T s,T h,T k){
 visits++;
 box.y=y;box.s=s;box.h=h;box.k=k;
 if(box.run())return;
 if(h<1.L/8192){printf("fail %Lf %Lf\n",y,s);exit(1);}
 for(int i:{0,1})for(int j:{0,1})visit(y+i*h/2,s+j*k/2,h/2,k/2);
}
int main(){
 assert(fegetround()==FE_TONEAREST&&numeric_limits<T>::digits>=64);
 for(int i=100;i<1280;i++){
  for(int j=0;j<29;j++)visit(T(i)/32,T(j)/16,1.L/32,1.L/16);
  if(i%50==0)printf("%d %lld\n",i,visits),fflush(stdout);
 }
 printf("medium boxes %lld\n",visits);
}
