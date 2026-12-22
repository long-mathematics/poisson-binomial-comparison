// Certificate for "Poisson homogenization with several one-sided sources", Proposition 3.
// Cells [X0,X1]x[s0,s1] cover 0<=X<=9, 0<=s<=7/4, X=h/s.  Mode 3: z>=3.  Mode 2: z=2.
// U(x,k,s)=sup_A[P(A)-(1-sx)Q(A)]/s, P,Q=N(-sk,1),N(sk,1): increasing in x,k, decreasing in s.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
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
static long leaves,nodes;static double worst=9,slack=9;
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
  if(v>=NEED){leaves++;slack=min(slack,v);return true;}
  if(dep>16){printf("FAIL %g %g %g %g : %g (b %g %g %g)\n",C.X0,C.X1,C.s0,C.s1,v,B[0],B[1],B[2]);return false;}
  double xm=.5*(C.X0+C.X1),sm=.5*(C.s0+C.s1);Cell a=C,b=C;
  if(C.X1-C.X0>=1.2*(C.s1-C.s0)){a.X1=xm;b.X0=xm;}else{a.s1=sm;b.s0=sm;}
  return rec(md,a,B,dep+1)&&rec(md,b,B,dep+1);}
int main(int ac,char**av){int md=atoi(av[1]),part=ac>2?atoi(av[2]):0,np=ac>3?atoi(av[3]):1;tables();bool ok=true;
  const int NX=72,NS=28; // 1/8 by 1/16
  for(int i=part;i<NX&&ok;i+=np)for(int j=0;j<NS&&ok;j++){Cell C{XMAX*i/NX,XMAX*(i+1)/NX,SMAX*j/NS,SMAX*(j+1)/NS};
    double b=min(.22,.2/C.s1);double B[3]={b,b,b};ok=rec(md,C,B,0);}
  printf("mode %d part %d/%d %s nodes %ld leaves %ld min verified margin %.6f\n",md,part,np,ok?"PASS":"FAIL",nodes,leaves,slack);return !ok;}
