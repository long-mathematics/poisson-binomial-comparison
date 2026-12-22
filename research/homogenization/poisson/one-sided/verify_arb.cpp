// Rigorous (Arb ball arithmetic) certificate for "Poisson homogenization with several one-sided sources", Proposition 3.
// Cells [X0,X1]x[s0,s1] cover 0<=X<=9, 0<=s<=7/4, X=h/s.  Mode 3: z>=3.  Mode 2: z=2.
// U(x,k,s)=sup_A[P(A)-(1-sx)Q(A)]/s, P,Q=N(-sk,1),N(sk,1): increasing in x,k, decreasing in s.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include "rigor.h"
using namespace std;
static const double c=.908, NEED=.00695, GUARD=1e-7, BMAX=.26, XMAX=9, SMAX=1.75;
static const int JM=44;                    // indices 0..JM; the tail is in GUARD
static double Phi(double x){return .5*erfc(-x*M_SQRT1_2);}
static double phi(double x){return .3989422804014327*exp(-.5*x*x);}
static double U(double x,double k,double s){
  if(s==0){double q=x/(2*k);return x*Phi(q)+2*k*phi(q);}
  double v=s*x;if(v>=1)return x;double q=-log1p(-v)/(2*s*k);
  return (Phi(q+s*k)-(1-v)*Phi(q-s*k))/s;}
static double Uy(double x,double k,double s){          // derivative in y=k^2
  if(s==0)return phi(x/(2*k))/k;double v=s*x;if(v>=1)return 0;
  double q=-log1p(-v)/(2*s*k);return phi(q+s*k)/k;}
// upper bound for sup_{y>=0}[U(x,sqrt y,s)-b(y-1)]: tangent line at a point past the
// tangency from y=0 whose slope is <= b.
static double G(double x,double s,double b){
  if(s>0&&s*x>=1)return x+b;
  double crude=x+.16/b+b;                              // U<=x+.8k
  if(s>0)crude=min(crude,1/s+b);                       // TV<=1
  auto good=[&](double y){double k=sqrt(y),d=Uy(x,k,s);return d<=b&&U(x,k,s)-x-y*d>=1e-11;};
  double lo=-9,hi=7;                                   // y=e^t
  if(!good(exp(hi)))return crude;
  if(good(exp(lo)))hi=lo;else for(int i=0;i<34;i++){double m=.5*(lo+hi);(good(exp(m))?hi:lo)=m;}
  double y=exp(hi+1e-7);if(!good(y))return crude;
  double k=sqrt(y);return min(crude,b+U(x,k,s)-y*Uy(x,k,s));}
struct Row{int L;double p[JM+1];};static vector<Row> rows;static double poi3[JM+1];
static double lbin(int n,int j){return j>n?-1e9:lgamma(n+1.)-lgamma(j+1.)-lgamma(n-j+1.)+j*log(2./n)+(n-j)*log1p(-2./n);}
static void tables(){double e2=exp(-2.),e3=exp(-3.),f=1;
  for(int j=0;j<=JM;j++){if(j)f*=j;poi3[j]=e3*pow(3.,j)/f;}
  int L=3;while(L<=4000){int R=L<40?L:(int)(L*1.08);Row r;r.L=L;for(int j=0;j<=JM;j++){r.p[j]=0;
      for(int n=L;n<=R;n++)r.p[j]=max(r.p[j],n==j?pow(2./n,n):exp(lbin(n,j)));}
    rows.push_back(r);L=R+1;}
  Row r;r.L=L;f=1;double q=exp(1./L+4./((double)L*L));for(int j=0;j<=JM;j++){if(j)f*=j;r.p[j]=q*e2*pow(2.,j)/f;}rows.push_back(r);}
struct Cell{double X0,X1,s0,s1;};
static double dlow(const Cell&C){double x=C.s1==0?C.X0:-expm1(-C.X0*C.s1)/C.s1;return U(x,1,C.s1);}
static double m3(const Cell&C,double b){ // b normalised slope
  if(!(b>=.01&&b*C.s1<=BMAX))return -9;double t=0;
  double h1=C.X1*C.s1,a=C.X1*C.X1*C.s1/2;       // (1-(1+h)e^-h)/s <= X^2 s/2, and at h1 over s0
  if(C.s0>0)a=min(a,(1-(1+h1)*exp(-h1))/C.s0);
  double e=C.X1*exp(-C.X0*C.s0);
  for(int j=0;j<=JM;j++)t+=poi3[j]*G(a+e*j/3.,C.s0,b);
  return dlow(C)-c*(t+GUARD)-GUARD;}
struct Mem{double b,v;};
static double m2(const Cell&C,const double*B){double b2=B[2];
  if(!(b2>=.01&&b2*C.s1<=BMAX&&B[0]>=.01&&B[1]>=.01))return -9;double g[JM+1];
  for(int j=0;j<=JM;j++){double u=j/2.,x=C.s0==0?C.X1*u:-expm1(-C.X1*C.s0*u)/C.s0;g[j]=G(x,C.s0,j<2?B[j]:b2);}
  double w=0;for(auto&r:rows){double nu=r.L-2,t=0,run=0;
    for(int j=0;j<=JM;j++){double k=j<2?max(0.,(2-j)*(B[j]-b2)):0;run=max(run,g[j]+k/nu);t+=r.p[j]*run;}w=max(w,t);}
  return dlow(C)-c*(w+GUARD)-GUARD;}

// ---------------- rigorous evaluation ----------------
static B rPhi(const B&x){return Erfc(-x/Sqrt(B(2)))*B(.5);}
static B rphi(const B&x){return Exp(-(x*x)*B(.5))/Sqrt(B(2)*Pi());}
// U and dU/dy at exact x,s>=0 and ball k>0; caller guarantees s*x<1 when s>0
static B rU(double x,const B&k,double s){if(s==0){B q=B(x)/(B(2)*k);return B(x)*rPhi(q)+B(2)*k*rphi(q);}
  B v=B(s)*B(x),q=-Log1p(-v)/(B(2)*B(s)*k);return (rPhi(q+B(s)*k)-(B(1)-v)*rPhi(q-B(s)*k))/B(s);}
static B rUy(double x,const B&k,double s){if(s==0)return rphi(B(x)/(B(2)*k))/k;
  B v=B(s)*B(x),q=-Log1p(-v)/(B(2)*B(s)*k);return rphi(q+B(s)*k)/k;}
// rigorous upper bound for G at exact x (the search proposes y0; Lemma: tangent valid if
// f'(y0)<=b and f(y0)-x-y0 f'(y0)>0, f convex-then-concave)
static B rG(double x,double s,double b){B crude=B(x)+B(.16)/B(b)+B(b);
  if(s>0){crude=Min(crude,B(1)/B(s)+B(b));B sx=B(s)*B(x);if(ge(sx,B(1)))return B(x)+B(b);if(!lt(sx,B(1)))return crude;}
  auto good=[&](double y){double k=sqrt(y),d=Uy(x,k,s);return d<=b&&U(x,k,s)-x-y*d>=1e-11;};
  double lo=-9,hi=7;if(!good(exp(hi)))return crude;
  if(good(exp(lo)))hi=lo;else for(int i=0;i<34;i++){double m=.5*(lo+hi);(good(exp(m))?hi:lo)=m;}
  double y0=exp(hi+1e-7);B Y(y0),k=Sqrt(Y),u=rU(x,k,s),d=rUy(x,k,s);
  if(!(finite(u)&&finite(d)&&ge(B(b),d)&&lt(B(0),u-B(x)-Y*d)))return crude;
  return Min(crude,B(b)+u-Y*d);}
struct RRow{int L;B p[JM+1];};static vector<RRow> rrows;static B rpoi3[JM+1],rtail3,rpoi2tail;
static void rtables(){B f(1);for(int j=0;j<=JM;j++){if(j)f=f*B(j);rpoi3[j]=Exp(B(-3))*Exp(B(j)*Log1p(B(2)))/f;}
  int L=3;while(L<=4000){int R=L<40?L:(int)(L*1.08);RRow r;r.L=L;for(int j=0;j<=JM;j++){B m(0);
      for(int n=max(L,j);n<=R;n++){B N(n);B lp=Lgamma(N+B(1))-Lgamma(B(j+1))-Lgamma(N-B(j)+B(1))+B(j)*Log1p(B(2)/N-B(1))+B(n-j)*Log1p(-B(2)/N);
        m=Max(m,(n==j)?Exp(B(n)*Log1p(B(2)/N-B(1))):Exp(lp));}
      r.p[j]=m;}rrows.push_back(r);L=R+1;}
  RRow r;r.L=L;f=B(1);B q=Exp(B(1)/B(L)+B(4)/(B(L)*B(L)));for(int j=0;j<=JM;j++){if(j)f=f*B(j);r.p[j]=q*Exp(B(-2))*Exp(B(j)*Log1p(B(1)))/f;}rrows.push_back(r);}
// tail beyond JM: z>=3 weights Poi(3), ratio p_{j+1}/p_j<=3/46; G(x)<=x+b+.16/b, x_j<=a+e*j/3
static B tail3(const B&a,const B&e,double b){B r=B(3)/B(46),p=rpoi3[JM]*B(3)/B(JM+1);   // p_{45}
  B C=a+B(b)+B(.16)/B(b)+e*B(JM+1)/B(3),g=B(1)/(B(1)-r);return p*(C*g+e/B(3)*r*g*g);}
// z=2: weights <= e^{1/3+4/9} Poi(2)(j) for every n>=3; run_j <= run_JM + (x_j+b+.16/b) with x_j<=X1*j/2
static B tail2(const B&run,double X1,double bmax){B r=B(2)/B(46),f(1);for(int j=1;j<=JM+1;j++)f=f*B(j);
  B p=Exp(B(1)/B(3)+B(4)/B(9))*Exp(B(-2))*Exp(B(JM+1)*Log1p(B(1)))/f,g=B(1)/(B(1)-r);
  B C=run+B(X1)*B(JM+1)/B(2)+B(bmax)+B(.16)/B(.01);return p*(C*g+B(X1)/B(2)*r*g*g);}
static B rdlow(const Cell&C){B x=-Expm1(-B(C.X0)*B(C.s1))/B(C.s1);return rU(dn(x),B(1),C.s1);}
static B rm3(const Cell&C,double b){if(!(b>=.01&&b*C.s1<=BMAX))return B(-9);
  B a=B(C.X1)*B(C.X1)*B(C.s1)/B(2);if(C.s0>0){B h1=B(C.X1)*B(C.s1);a=Min(a,(B(1)-(B(1)+h1)*Exp(-h1))/B(C.s0));}
  B e=B(C.X1)*Exp(-B(C.X0)*B(C.s0)),t(0);
  for(int j=0;j<=JM;j++)t=t+rpoi3[j]*rG(up(a+e*B(j)/B(3)),C.s0,b);
  t=t+tail3(a,e,b);return rdlow(C)-B(c)*t;}
static B rm2(const Cell&C,const double*Bs){double b2=Bs[2];
  if(!(b2>=.01&&b2*C.s1<=BMAX&&Bs[0]>=.01&&Bs[1]>=.01))return B(-9);B g[JM+1];
  for(int j=0;j<=JM;j++){B u=B(j)/B(2),x=C.s0==0?B(C.X1)*u:-Expm1(-B(C.X1)*B(C.s0)*u)/B(C.s0);g[j]=rG(up(x),C.s0,j<2?Bs[j]:b2);}
  double bmax=max(max(Bs[0],Bs[1]),b2);B w(0);
  for(auto&r:rrows){B nu(r.L-2),t(0),run(0);
    for(int j=0;j<=JM;j++){B k=j<2?Max(B(0),B(2-j)*(B(Bs[j])-B(b2))):B(0);run=Max(run,g[j]+k/nu);t=t+r.p[j]*run;}
    t=t+tail2(run,C.X1,bmax);w=Max(w,t);}
  return rdlow(C)-B(c)*w;}
static bool rigorous(int md,const Cell&C,const double*Bs,double&lb){B v=md==3?rm3(C,Bs[0]):rm2(C,Bs);lb=dn(v);return finite(v)&&ge(v,B(NEED));}
static long leaves,nodes,rfail;static double worst=9,slack=9;
static double eval(int md,const Cell&C,const double*B){return md==3?m3(C,B[0]):m2(C,B);}
static void opt1(int md,const Cell&C,double*B,double&best){double st=.6;int d=md==3?1:3;
  while(st>.02){bool mv=false;for(int i=0;i<(md==2?d+1:d);i++)for(int g=-1;g<=1;g+=2){double O[3]={B[0],B[1],B[2]};
      for(int l=0;l<3;l++)if(i==3||i==l)B[l]*=exp(g*st);double v=eval(md,C,B);
      if(v>best+1e-9){best=v;mv=true;}else for(int l=0;l<3;l++)B[l]=O[l];}
    if(!mv)st/=2;}}
// slope search only; nothing in it is used by the proof
static void opt(int md,const Cell&C,double*B){double best=eval(md,C,B);opt1(md,C,B,best);if(best>=NEED)return;
  for(double b:{.02,.05,.12,.22}){double b1=min(b,.99*BMAX/C.s1),T[3]={b1,b1,b1},v=eval(md,C,T);opt1(md,C,T,v);if(v>best){best=v;for(int i=0;i<3;i++)B[i]=T[i];}}}
static bool rec(int md,const Cell&C,const double*P,int dep){nodes++;double B[3]={P[0],P[1],P[2]};double v=eval(md,C,B);
  if(v<NEED&&dep%3==0){opt(md,C,B);v=eval(md,C,B);}
  if(v>=NEED){double lb;if(rigorous(md,C,B,lb)){leaves++;slack=min(slack,lb);return true;}rfail++;}
  if(dep>16){printf("FAIL %g %g %g %g : %g (b %g %g %g)\n",C.X0,C.X1,C.s0,C.s1,v,B[0],B[1],B[2]);return false;}
  double xm=.5*(C.X0+C.X1),sm=.5*(C.s0+C.s1);Cell a=C,b=C;
  if(C.X1-C.X0>=1.2*(C.s1-C.s0)){a.X1=xm;b.X0=xm;}else{a.s1=sm;b.s0=sm;}
  return rec(md,a,B,dep+1)&&rec(md,b,B,dep+1);}
int main(int ac,char**av){int md=atoi(av[1]),part=ac>2?atoi(av[2]):0,np=ac>3?atoi(av[3]):1;tables();rtables();bool ok=true;
  const int NX=72,NS=28; // 1/8 by 1/16
  for(int i=part;i<NX&&ok;i+=np)for(int j=0;j<NS&&ok;j++){Cell C{XMAX*i/NX,XMAX*(i+1)/NX,SMAX*j/NS,SMAX*(j+1)/NS};
    double b=min(.22,.2/C.s1);double B[3]={b,b,b};ok=rec(md,C,B,0);}
  printf("mode %d part %d/%d %s nodes %ld leaves %ld rigorous min margin %.7f (need %.5f), float-pass cells split again %ld\n",md,part,np,ok?"PASS":"FAIL",nodes,leaves,slack,NEED,rfail);return !ok;}
