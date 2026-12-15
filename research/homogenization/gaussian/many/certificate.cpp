#include <functional>
#include <cmath>
#include <cstdio>
#include <algorithm>
#include <cstdlib>
#include "params.h"
#include <limits>
#include <cfenv>
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
using namespace std;
constexpr double tiny=1e-13;
struct I{
 double a,b;
 I(double z=0):a(z),b(z){}
 I(double x,double y):a(x),b(y){}
 double mid()const{return (a+b)*.5;}
 double w()const{return b-a;}
};
I pad(double x,double y){double d=tiny*(1+max(abs(x),abs(y)));return {x-d,y+d};}
I operator+(I x,I y){return pad(x.a+y.a,x.b+y.b);}
I operator-(I x,I y){return pad(x.a-y.b,x.b-y.a);}
I operator*(I x,I y){double a=x.a*y.a,b=x.a*y.b,c=x.b*y.a,d=x.b*y.b;return pad(min(min(a,b),min(c,d)),max(max(a,b),max(c,d)));}
I hull(I x,I y){return {min(x.a,y.a),max(x.b,y.b)};}
I nonneg(I x){return {max(x.a,0.),max(x.b,0.)};}
I recip(I x){if(x.a<=0)abort();return pad(1/x.b,1/x.a);}
I pospow(I x,int n){I y(1);while(n--)y=y*x;return y;}
// All analytic functions are enclosed using interval operations.
I node(double x){return {x-tiny,x+tiny};}
I root(I x){return pad(sqrt(max(0.,x.a)),sqrt(max(0.,x.b)));}
I em(I x){
 I t=x*(1./32), y=1;
 if(t.a<-.001 || t.b>.29)abort();
 for(int j=16;j>=2;j--)y=1+t*y*node(1./j);
 y=t*y+I(-1e-20,1e-20);
 for(int j=0;j<5;j++)y=y*(2+y);
 return y;
}
I ex(double t){
 static double key[65536];
 static I val[65536];
 static bool known[65536];
 size_t i=hash<double>{}(t)%65536;
 if(!known[i] || key[i]!=t){
  key[i]=t; known[i]=true; val[i]=recip(1+em(t));
 }
 return val[i];
}
I ee(I x){return {ex(x.b).a,ex(x.a).b};}
int kind,seg;
I P[3][4];
void setup(){
 auto s=spl[kind]+seg;
 auto dt=node(grid[seg+1])-node(grid[seg]);auto h=recip(dt);
 for(int i=0;i<3;i++){
  auto p=P[i];
  p[0]=node(s[0][i]);p[1]=node(s[0][i+3]);
  I d=node(s[1][i+3]),a=(node(s[1][i])-p[0])*h;
  p[2]=(3*a-2*p[1]-d)*h;p[3]=(p[1]+d-2*a)*h*h;
 }
}
// Phi = (1-2q)W + 2q(1-q)W_q + q U W_X + k(1-exp(-X))
// cubic in q, bounded by its Bernstein coefficients
I barrier(I X,I q,I U){
 I h=X-node(grid[seg]),V[3],D[3],R=ee(X);
 for(int j=0;j<3;j++){
  auto p=P[j];V[j]=p[0]+h*(p[1]+h*(p[2]+h*p[3]));D[j]=p[1]+h*(2*p[2]+h*(3*p[3]));
 }
 auto value=[&](double a,double b,double c){
  // a,b,c are Bernstein coefficients of q,q^2,q^3
  I A=node(a),B=node(b),C=node(c);
  return (.0178+.12*A)*(1-R)-.06*R*U*A+
    (1-2*A)*V[0]+(3*A-4*B)*V[1]+(3*A-9*B+6*C)*V[2]+
    U*(A*D[0]+B*D[1]+(B-C)*D[2]);
 };
 double l=q.a,r=q.b;
 return hull(hull(value(l,l*l,l*l*l),value((2*l+r)/3,(l*l+2*l*r)/3,l*l*r)),
             hull(value((l+2*r)/3,(r*r+2*l*r)/3,l*r*r),value(r,r*r,r*r*r)));
}
// Upper bound on 1-cos(min(pi,phase)). All arguments nonnegative.
double loss(double x,double f,double q){
 static double X[65536],F[65536],Q[65536],V[65536];
 static bool known[65536];
 size_t i=(hash<double>{}(x)+239*hash<double>{}(f)+347*hash<double>{}(q))%65536;
 if(known[i] && X[i]==x && F[i]==f && Q[i]==q)return V[i];
 X[i]=x;F[i]=f;Q[i]=q;known[i]=true;
 I p=I(x)*f,v=root(em(4*p)),u=root(q),cc=1-I(q);
 I r=u*v*recip(root(1+cc*v*v));
 I w=v;
 for(int j=0;j<5;j++)w=w*recip(root(2*(1+root(1+cc*w*w))));
 I z=w*recip(root(1+cc*w*w)),y=cc*z*z;
 I t=r;
 for(int j=0;j<3;j++)t=t*recip(1+root(1+t*t));
 if(t.b>.201 || y.b>.041 || t.a<-.001 || y.a<-.001)abort();
 I a=0,b=0;
 for(int j=12;j>=0;j--){
  a=node(1./(2*j+1))+y*a;
  b=node(1./(2*j+1))-t*t*b;
 }
 I rem(-1e-17,1e-17);
 I angle=.5*(u*32*z*(a+rem)-8*t*(b+rem))+(x-p)*r;
 if(angle.b>=3.14159265358979)return V[i]=2;
 I h=.5*max(0.,angle.b),m=1;
 for(int j=12;j>=1;j--)m=1-h*h*m*node(1./((2*j)*(2*j+1)));
 I sn=h*m+I(-1e-19,1e-19);
 return V[i]=(2*sn*sn).b;
}
I weight(I x,I t){
 I p=x*t;
 auto L=[](double x,double p){return .5+(2*(x-I(p))-.5)*ex(4*p);};
 return {L(x.a,min(x.a,p.b)).a,L(x.b,max(0.,p.a)).b};
}
long long calls=0;
int maxi=0;
bool verify(I X,I q,I b,int depth){
 calls++;maxi=max(maxi,depth);
 I R=ee(X),U; double H,pen=0,alt=-10;
 if(kind==0){
  I x=X*.5;U=2*weight(x,b);
  auto f=(1+2*ee(x)*(1-I(loss(x.b,b.b,q.b))))*node(1./3);
  H=(f*f*f).a;
  alt=-2*loss(x.b,b.b,q.b);

 }else if(kind==1){
  I x=X*.5*b,y=nonneg(X*.5*(1-b));
  U={ (2-ee(4*x)-ee(4*y)).a,2*X.b+tiny };
  I C=ee(x)*(1-I(loss(x.b,1,q.b))),D=ee(y)*(1-I(loss(y.b,1,q.b)));
  I dl=ee(x)*loss(x.b,1,q.b)+ee(y)*loss(y.b,1,q.b);
  I radial=ee(I(X.b)*b.a*.5)+ee(I(X.b)*(1-I(b.a))*.5);
  auto m=hull(C+D,radial-dl)*.5;
  m.a=max((C+D).a,(radial-dl).a)*.5;
  alt=-2*dl.b;

  H=pospow(nonneg(m),4).a;
  if(m.a<0)pen=.001;
 }else{
  U={(1-R*R).a,2*X.b+tiny};
  I x=nonneg(X*.5*b);
  double y=x.b;
  double a=1;
  // Bound the quotient separately for x below and above 0.04.
  if(y>=.0399999999999){
   double d=x.a<=.00001?1:((1-ee(x.a))*recip(x.a)).b;
   a=(I(d)+ee(x.a)*loss(y,1,q.b)*recip(max(x.a,.0399999999999))).b;
   if(x.a<.0400000000001)a=max(a,1.);
  }
  auto l=1-X*a*node(1./6);H=pospow(nonneg(l),6).a;
  if(l.a<0)pen=.003;
 }
 I A=barrier(X,q,U.a),B=barrier(X,q,U.b);
 double margin=min(A.a,B.a)+max(H-R.b,alt)-pen;
 if(!isfinite(margin))abort();
 if(margin>1.e-8)return true;
 if(depth>=78){printf("FAIL %d %.14g %.14g %.14g margin %.9g\n",seg,X.mid(),q.mid(),b.mid(),margin);return false;}
 I *p=&X;
 double h=X.w()*(1.0+1.5*(X.b>.6));
 if(q.w()*min(2.,X.b)*.5>h)h=q.w()*min(2.,X.b)*.5,p=&q;
 double w=b.w()*min(1.,X.b)*(kind==0?.26:kind==1?.54:1.);
 w*=min(1.,X.b);
 if(w>h)p=&b;
 I save=*p;p->b=save.mid();if(!verify(X,q,b,depth+1))return false;
 p->a=save.mid();p->b=save.b;return verify(X,q,b,depth+1);
}
int main(int argc,char**argv){
 if(fegetround()!=FE_TONEAREST || argc!=4)return 2;
 kind=atoi(argv[1]);
 if(kind<0 || kind>2 || atoi(argv[2])<0 || atoi(argv[3])>16 || atoi(argv[2])>=atoi(argv[3]))return 2;
 for(seg=atoi(argv[2]);seg<atoi(argv[3]);seg++){
  setup();calls=0;maxi=0;
  if(seg==0){
   // Bound V_i/X^2 and V_i'/X on [0,1/1024].
   for(int i=0;i<3;i++){
    I u(0,1./1024);auto p=P[i];
    if(spl[kind][0][i]!=0 || spl[kind][0][i+3]!=0)abort();
    I a=p[2]+u*p[3],d=2*p[2]+3*u*p[3];
    printf("initial %d %d %.6g %.6g\n",kind,i,max(-a.a,a.b),max(-d.a,d.b));
    if(max(-a.a,a.b)>.32 || max(-d.a,d.b)>.64)abort();
   }
  }
  if(!verify({max(1./1024,grid[seg]-tiny),grid[seg+1]+tiny},{0,1},{kind==1?.5:0,1},0))return 1;
  printf("ok %d %d %lld %d\n",kind,seg,calls,maxi);fflush(stdout);
 }
}
