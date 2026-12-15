#include "rigor.h"
#include <vector>
#include <array>
#include <cstring>
#include <complex>
#include <ctime>
using namespace std;
#ifndef COUNT
#define COUNT 0
#endif
constexpr int N=COUNT;constexpr double K0=N?.24:0;
constexpr double C=1.0778,k=.0778;
struct V{double a,b,t,g;};
V operator+(V x,V y){return {x.a+y.a,x.b+y.b,x.t+y.t,x.g+y.g};}
V operator*(double y,V x){return {x.a*y,x.b*y,x.t*y,x.g*y};}
struct Point{double a,b,t,x,u,z,err,up;};
struct Cloud{
 vector<Point> pts;
 double maxA=0,maxB=0,maxT=0;
 void add(double x,double t,double err,double up){
  if(x==0)return;
  B r=negexp(x),a=1-r*cosine(t),b=r*sine(t),u=.5*(1-negexp(4*B(x)));
  require(a.r+b.r+u.r<1.e-9*x && t<3.142);
  err+=1.e-9*x;
  pts.push_back({a.c,b.c,t,x,u.c,1/(x+K0),err,up});
  maxA=max(maxA,(a.c+err)/x);maxB=max(maxB,(abs(b.c)+err)/x);maxT=max(maxT,t/x);
 }
 void build(double lo,double hi,double q,double tol){
  pts.clear();maxA=maxB=maxT=0;
  vector<double> x={lo},t={lo==0?0.:min(pi+1e-13,ph(lo,lo,q))},er={0};
  while(x.back()<hi){
   double l=x.back(),a=t.back(),h=min(hi,l+(l==0?tol:sqrt(6*tol*l*exp(l))));
   double b=0,r=0;
   for(;;){
    b=ph(h,h,q);
    bool cross=b>=pi && a<pi;
    if(a>=pi)b=pi+1e-13;
    if(cross && b>pi+.0001){h=l+(h-l)*.5;continue;}
    B del=sq(B(h)-l)+sq(B(b)-a);
    r=(negexp(l)*del*(l==0?.5:.125)*inv(B(l==0?h:l))).high();
    if(r<tol*1.05)break;
    h=l+(h-l)*.7;
   }
   require(h>l);er.back()=max(er.back(),r);
   x.push_back(h);t.push_back(b);er.push_back(r);
  }
  for(int i=0;i<(int)x.size();i++){
   if(!x[i])continue;
   int K=max(1,int(ceil(t[i]/sqrt(8*tol*x[i]*exp(x[i])))));
   double ang=(negexp(x[i])*sq(B(t[i])*inv(B(K)))*.125).high();
   for(int j=0;j<=K;j++){
    double up=2*x[i];
    if((N==4)&&j>1){
     int a=max(0,i-1),b=min(i+1,(int)t.size()-1);
     double l=min({t[a],t[i],t[b]});
     double p=min(x[a],lower_p(x[b],q,(B(l)*(j-1)*inv(K)).low()));
     if(p>0)up=(.5+(B(x[i])-p-.25)*2*negexp(4*B(p))).high();
    }
    add(x[i],j==K?t[i]:t[i]*j/K,(B(er[i])*x[i]+ang).high()+1e-14,up);
   }
  }
 }
};
constexpr int M=32,MA=8*M,MB=5*M;
double tab[MA+1][MB+1];
double power(double A,double b,int n){
 if(!n)return (negexp(A)*(b<3?cosine(b):-cosine(B(b)-lit(pi)))).low();
 B a=1-B(A)*inv(n),v=B(b)*inv(n),r=1,i=0;
 for(;n;n>>=1){
  if(n&1){B u=r*a-i*v;i=i*a+r*v;r=u;}
  B u=a*a-v*v;v=2*a*v;a=u;
 }
 return r.low();
}
double val(double A,double b){
 if(N)return power(A,b,N);
 double z=power(A,b,0);
 for(int n:{128,64,48,40,32,28,24,22,20,18,17,16}){
  z=min(z,power(A,b,n));
 }
 // derivative bounds in s=1/n
 B y=B(A)*A+B(b)*b,mu=1-B(A)*(1./16),h=inv(mu);
 B d=y*sq(h)*.5,e=sq(d)+(2*third())*y*root(y)*h*sq(h);
 B mag=negexp(B(A)-y*(1./32));
 return (B(z)-mag*e*(1./(8*128*128))).low();
}
void init(){
 for(int i=0;i<=MA;i++)for(int j=0;j<=MB;j++)
  tab[i][j]=val(double(i)/M,double(j)/M);
}
struct Rect{
 int al,ah,bl,bh;
 double error;
 void setup(){
  require(al>=0&&ah<=MA&&bl>=-MB&&bh<=MB&&bl<=bh&&al<=ah);
  B l=double(al)/M,b=double(max(abs(bl),abs(bh)))/M;
  if(N){
   B z=bigger(abs(1-l*inv(N)),abs(1-B(double(ah)/M)*inv(N)));
   B r=root(sq(z)+sq(b*inv(N))),m=1;
   for(int j=0;j<N-2;j++)m=m*r;
   error=(m*(1./(8*M*M))).high();
  }else{
   B r=negexp(l-(sq(l)+sq(b))*(1./32))*sq(inv(1-B(double(ah)/M)*(1./16)));
   error=(r*(1./(8*M*M))).high();
  }
 }
 double get(V v,V&grad){
  double mn=1e10;int ii=0,jj=0;
  auto test=[&](int i,int j){double u=tab[i][abs(j)]-(v.a*i+v.b*j)/M;if(u<mn)mn=u,ii=i,jj=j;};
  for(int i=al;i<=ah;i++){test(i,bl);test(i,bh);}
  for(int j=bl;j<=bh;j++){test(al,j);test(ah,j);}
  grad={-double(ii)/M,-double(jj)/M,0,0};return mn-error;
 }
};
