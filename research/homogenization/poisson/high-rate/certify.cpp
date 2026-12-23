// Ball-arithmetic certificate for the one-parameter inequality (I) of the note
// "Poisson homogenization at high rates".  FLINT 3 / Arb; doubles are only exact grid points.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include "rigor.h"
using namespace std;
static B Cos(const B&a){B r;arb_cos(r.v,a.v,PREC);return r;}
static B Sin(const B&a){B r;arb_sin(r.v,a.v,PREC);return r;}
static B Sinh(const B&a){B r;arb_sinh(r.v,a.v,PREC);return r;}
static B Atan(const B&a){B r;arb_atan(r.v,a.v,PREC);return r;}
static B upB(const B&a){return B(up(a));}  static B dnB(const B&a){return B(dn(a));}
static B Kf(const B&y){B s=Sin(y*B(.5));return B(1)/(B(4)*s*s)-B(1)/(y*y);}     // sum_{k!=0}(y+2pi k)^-2
static B Cfun(const B&h){return B(6)*(Sinh(h)-h)/(h*h*h);}
static const double A=.26;                                                       // claimed constant
// x * int_0^pi exp(-(1-cos y)/x^2) K(y) dy, upper bound (exp decreasing, K increasing)
static B revival(const B&x,int n){B t(0),dy=Pi()/B(n),e(1);
  for(int i=0;i<n;i++){B y=dy*B(i+1);t=t+e*Kf(y);e=Exp(-(B(1)-Cos(y))/(x*x));}return x*t*dy;}
// int_{xV}^pi exp(-(1-cos y)/x1^2) y^-2 dy * x1, upper bound for x in [x0,x1]
static B firstpart(const B&x0,const B&x1,const B&V){const int n=300;B a=x0*V,dy=(Pi()-a)/B(n),t(0);
  for(int i=0;i<n;i++){B y=a+dy*B(i);t=t+Exp(-(B(1)-Cos(y))/(x1*x1))/(y*y);}return x1*t*dy;}
struct Grid{double du;int n;vector<B> e,q;};                                     // nodes u_i=i*du
static long cells=0;static double minslack=9;
// final=false: all sources M>=R, certifies kappa-1 <= A/Rn.   final=true: all M>=R'>=R, kappa-1<=A/R'
static bool cert(double R,double Rn,bool fin){
  B rho=B(1)/Sqrt(B(R)),V=fin?B(12):Pi()*Sqrt(B(R)),Rs;
  Grid g;g.n=fin?24000:9000;double top=fin?12:dn(V);if(!fin)g.n=(int)(min(top,14.)/(R<2.7?8e-5:R<3.5?2e-4:6e-4));
  bool cut=!fin&&top>14; if(cut)top=14;   // beyond u=14 use Jordan: E>=2u^2/pi^2 for rho*u<=pi
  g.du=ldexp(floor(ldexp(top/g.n,40)),-40);double Uend=g.du*g.n; // Uend<=min(V,14), exact product of a 40-bit number
  B U(Uend),jc=B(2)/(Pi()*Pi()),je=Exp(-jc*U*U);
  for(int i=0;i<=g.n;i++){B u=B(g.du)*B(i),E=(B(1)-Cos(rho*u))*B(R);if(i==0){g.e.push_back(B(1));g.q.push_back(B(.5));continue;}
    g.e.push_back(upB(Exp(-E)));g.q.push_back(dnB(-Expm1(-E)/(u*u)));}
  // R*: sup over x<=rho of int_V^inf exp(-E_x)/u^2
  if(!fin){int nr=R<3?30000:6000;Rs=B(0);B x1=rho;for(int k=0;k<10;k++){B x0=x1*B(.98);Rs=Max(Rs,firstpart(x0,x1,V)+revival(x1,nr));x1=x0;}
    Rs=Max(Rs,Exp(B(-2)*B(R))/V+revival(x1,nr));}
  else{ // R*/rho^2 for every rho<=rho_1
    B m2(0),m4(0);for(int i=0;i<g.n;i++){B v=B(g.du)*B(i+1);v=v*v;m2=m2+g.e[i]*v;m4=m4+g.e[i]*v*v;}   // moments, tails u>12 <=1e-6
    if(!(lt(m2*B(g.du)+B(1e-6),B(1.3))&&lt(m4*B(g.du)+B(1e-6),B(4))&&lt(je*U*U*U/jc,B(1e-6))))return false;
    B t(0);for(int i=0;i<g.n;i++)t=t+g.e[i]*Kf(rho*B(g.du)*B(i+1));Rs=t*B(g.du)+B(.15)*je/(B(2)*jc*U)+B(R)*B(R)*Exp(B(-2)*B(R));}
  Rs=upB(Rs);if(fin&&!lt(B(2)*Rs,B(.22)))return false;
  // Uend<V: the strip [Uend,V] and (cut) [14,V] are covered by Jordan in both integrals
  double S=fin?4:sqrt(2*log1p(Rn/A))*(1+1e-9);
  if(!fin&&!ge(B(A)/B(Rn)*Expm1(B(S)*B(S)*B(.5)),B(1))){puts("S");return false;}   // s>=S: 1/(1-e^{-s^2/2})-1<=A/Rn
  double s0=0,ds=.01;
  while(s0<S){double s1=min(S,s0+ds);B a(s0),b(s1),b2=b*b,C=Cfun(b*rho);
    if(!lt(C,B(2)))return false;
    B N(0),I(0),R2=fin?B(1):rho*rho;
    for(int i=0;i<g.n;i++){double ur=g.du*(i+1),ul=g.du*i;B v=B(ur)*B(ur),z=C*b2+v,W=R2*v*z*z/(B(72)*(b2+v));
      if(!fin&&i>0)W=Min(W,B(2)/(a*a+B(ul)*B(ul)));N=N+g.e[i]*W;
      if(i>0){B l=B(ul)*B(ul);I=I+g.q[i+1]*l/(b2+l);}}
    N=N*B(g.du);I=I*B(g.du);
    // remainder u>=Uend.  not fin: w<=2, 1/(s^2+u^2)<=1/u^2 ; fin: P<=C^2 u^2(s^2+u^2)/72<=u^4 (u>=12,s<=4,C<2)
    if(!fin)N=N+(cut?B(2)*je/(B(2)*jc*U*U*U):B(2)*(V-U)/(U*U));else N=N+je*U*U*U/jc;                    // int u^4 e^{-ju^2}<=U^3 e/(j) for jU^2>=3
    I=I+((fin||cut)?(B(1)-je)*Atan(b/U)/b:Atan(b/V)/b);
    B rev=Rs;I=I-(fin?Rs*rho*rho:rev);
    B rhs=I;if(s0>0)rhs=rhs+Pi()*B(.5)*Expm1(a*a*B(.5))/a;
    B lhs=N+B(2)*rev,need=B(A)*(fin?B(1):B(1)/B(Rn))*rhs;
    if(finite(lhs)&&finite(need)&&ge(need,lhs)){cells++;minslack=min(minslack,dn((need-lhs)/lhs));s0=s1;ds*=1.6;}
    else{ds/=2;if(ds<1e-5){printf("FAIL R=%g s=%g lhs %g rhs %g\n",R,s0,up(lhs),dn(need));return false;}}}
  return true;}
int main(){double R=2.5;int k=0;bool ok=true;
  while(R<1000&&ok){double d=.5*(A/(.2085+.125/R)-1),Rn=min(1000.,R*(1+d));ok=cert(R,Rn,false);k++;R=Rn;if(k%20==0){printf("R up to %.4f\n",R);fflush(stdout);}}
  printf("grid: %d values of R, %s\n",k,ok?"PASS":"FAIL");
  bool f=ok&&cert(1000,0,true);printf("all R>=1000, s<=4: %s\n",f?"PASS":"FAIL");
  // R>=1000, 4<=s<=sqrt R: (2/pi) s e^{-s^2/2}[C^2(1.3 s^2+4)/72+.22]/(1-e^{-s^2/2}) <= A at s=4 (decreasing in s), C=C(1)
  B C=Cfun(B(1)),e=Exp(B(-8)),l=B(2)/Pi()*B(4)*e*(C*C*(B(1.3)*B(16)+B(4))/B(72)+B(.22))/(B(1)-e);
  // s>=sqrt R: 1/(e^{s^2/2}-1)<=A/R ; R/(e^{R/2}-1) is decreasing
  bool t=lt(l,B(A))&&lt(B(1000)/Expm1(B(500)),B(A));
  // the moment bounds 1.3, 4 and 2R*/rho^2<=.22 are checked in cert(1000,0,true)
  printf("large s: %s\ncells %ld, least relative slack %.2e\n%s\n",t?"PASS":"FAIL",cells,minslack,ok&&f&&t?"ALL PASS":"FAILED");return !(ok&&f&&t);}
