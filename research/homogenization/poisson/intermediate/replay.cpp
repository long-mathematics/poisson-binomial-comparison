// g++ -O3 -ffp-contract=off -std=c++17 pool.cpp -o pool
#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int K=192;
constexpr double C=.909;
long long boxes=0,tests=0;
void law(double z,double *p){
 assert(z>=0&&z<=54);
 long double a[K+1]; a[0]=1;long double sum=1;
 for(int k=1;k<=K;k++){a[k]=a[k-1]*z/k;sum+=a[k];}
 for(int k=0;k<=K;k++)p[k]=a[k]/sum;
}
double coeff[4][K+1];
struct Corner {
 double d,F[K+2],Q[K+2],a[4][K+1],b[4][K+1],az,bz;
 void init(double X,double D,int rev){
   d=D;
   double low[K+1],hi[K+1];
   a[0][0]=b[0][0]=1;
   for(int j=1;j<=3;j++){
     law(j*X,low);law(j*(X+D),hi);
     prev[j]=low[j-1];
     if(j==1){az=1+2*(rev?hi[0]:low[0]);bz=1+2*(rev?low[0]:hi[0]);}
     if(j==2){
       F[0]=Q[0]=0;
       for(int k=0;k<=K;k++){
         double s=d?(low[k]-hi[k])/d:2*(low[k]-(k?low[k-1]:0));
         F[k+1]=F[k]+(rev?-s:s);Q[k+1]=Q[k]+(rev?low[k]:hi[k]);
       }
     }
     for(int k=j;k<=K;k++){
       a[j][k]=rev?hi[k]:low[k];b[j][k]=rev?low[k]:hi[k];
     }
   }
 }
 double H(double r,int rev)const{
   double A=1,B=1,dd=0,ans=0;
   for(int j=3;j>=0;j--){
     int top=j?K:0;
     for(int k=j;k<=top;k++){
       double z;
       if(d)z=A*a[j][k]-B*b[j][k];
       else{
         double last=k==0?0:(k==j?prev[j]:a[j][k-1]);
         z=(3-j)*(r+(rev?-1:1)*(az-1))*(A/az)*a[j][k]+A*(rev?-j:j)*(a[j][k]-last);
       }
       ans+=coeff[j][k]*max(0.,z);
     }
     dd=dd*az+A*(r+(rev?-1:1)*(az-1));
     A*=az;B*=bz-d*r;
   }
   return ans/(27*(d?d:1.));
 }
 double prev[4];
 double base_prev(int j)const{return prev[j];}
 double value(int k,double r,int rev)const{
   double z=F[k]+Q[k]*r;return rev?r-z:z;
 }
 int opt(double r,int rev)const{
   int best=0;for(int k=1;k<=K+1;k++)if(value(k,r,rev)>value(best,r,rev))best=k;
   return best;
 }
};
struct Box{
 Corner p[4];double x,d,dx,dv;int rev;
 bool proof(double l,double h,int dep){
    if(l*d>=1)return true;
    tests++;
    double m=(l+h)*.5;
    if((d+dv)*h<=2){
      double A=(4+h)/3;
      double charge=(20+5*h)*dx*dx+(8+4*h+A*A*A)*dv*dv+.09*(d+dv)*(h-l)*(h-l)+.000002;
      int k=p[0].opt(m,rev);
      bool ok=true;
      for(auto &t:p)if(t.value(k,l,rev)-C*t.H(l,rev)<charge||t.value(k,h,rev)-C*t.H(h,rev)<charge){ok=false;break;}
      if(ok)return true;
    }
    if(!dep||h-l<dx*.125)return false;
    return proof(l,m,dep-1)&&proof(m,h,dep-1);
 }
 bool check(double X,double D,double DX,double DV,int R){
    boxes++;x=X;d=D;dx=DX;dv=DV;rev=R;
    for(int i=0;i<4;i++)p[i].init(x+i%2*dx,d+i/2*dv,rev);
    return proof(0,12,19);
 }
};
void rec(double x,double d,double dx,double dv,int rev){
 Box t;
 if(t.check(x,d,dx,dv,rev))return;
 if(dx<=0x1p-14 ||dv<=0x1p-14){
   printf("fail %.10f %.10f %d\n",x,d,rev);exit(1);
 }
 if(dx>=dv){rec(x,d,dx/2,dv,rev);rec(x+dx/2,d,dx/2,dv,rev);}
 else{rec(x,d,dx,dv/2,rev);rec(x,d+dv/2,dx,dv/2,rev);}
}
int main(int argc,char**argv){
 coeff[0][0]=1;
 double u=1,v=1,w=1;
 for(int k=1;k<=K;k++){u*=.5;v*=2./3;w/=3;
  coeff[1][k]=6;coeff[2][k]=12*(1-2*u);coeff[3][k]=8*(1-3*v+3*w);}
 for(int rev=1;rev>=0;--rev)
 for(int i=atoi(argv[1]);i<atoi(argv[2]);i++){
   for(int j=0;j<44;j++)rec(i*.25,j*.25,.25,.25,rev);
   printf("%d %.2f boxes %lld tests %lld\n",rev,(i+1)*.25,boxes,tests);fflush(stdout);
 }
}
