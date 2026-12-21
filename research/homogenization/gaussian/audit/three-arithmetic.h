#pragma once
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <utility>
#include "params.h"
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
constexpr double pi=3.14159265358979323846;
constexpr double fuzz=2.e-15;
void require(bool ok){if(!ok)abort();}
// Alternate arithmetic for replay. Binary64 balls, separate elementary series.
struct B{
 double c,r;
 B(double v=0,double e=0):c(v),r(e){}
 double low()const{return c-r-4e-15*(1+fabs(c)+r);}
 double high()const{return c+r+4e-15*(1+fabs(c)+r);}
};
B cover(double v,double e){return B(v,(1+4e-15)*e+5e-16*fabs(v)+1e-35);}
B lit(double v){return cover(v,0);}
B operator-(B a){return B(-a.c,a.r);}
B operator+(B a,B b){return cover(a.c+b.c,a.r+b.r);}
B operator-(B a,B b){return a+(-b);}
B operator*(B a,B b){return cover(a.c*b.c,(fabs(a.c)+a.r)*b.r+a.r*fabs(b.c));}
B abs(B a){return B(fabs(a.c),a.r);}
B sq(B a){return a*a;}
B inv(B a){
 require(a.c>0 && a.r<a.c*.75);
 double v=1/a.c;
 return cover(v,(a.r/(a.c-a.r))*v);
}
B root(B a){
 double s=sqrt(max(0.,a.c));
 if(a.c<=a.r)return cover(0,sqrt(max(0.,a.c+a.r)));
 return cover(s,a.r/(sqrt(a.c-a.r)+s));
}
B bigger(B a,B b){return B(max(a.c,b.c),max(a.r,b.r));}
B smaller(B a,B b){return -bigger(-a,-b);}
B clip(B x,B l,B h){return smaller(h,bigger(l,x));}
B third(){return lit(1./3);}
B ep(B x){
 require(abs(x).high()<19);
 B y=x*(1./32), f=1;
 for(int i=20;i>=1;i--)f=1+f*y*lit(1./i);
 f=f+B(0,1e-22);
 for(int i=0;i<5;i++) f=sq(f);
 return f;
}
B em(B x){return ep(x)-1;}
B negexp(B x){return ep(-x);}
B sine(B x){
 require(abs(x).high()<3.143);
 B z=x*.25,a=1,y=-sq(z);
 for(int j=10;j>0;j--)a=1+a*y*lit(1./(2*j*(2*j+1)));
 B s=z*a+B(0,1e-22);
 B c=root(1-sq(s));
 return 4*s*c*(1-2*sq(s));
}
B cosine(B x){return 1-2*sq(sine(.5*x));}
// Distance to the nearest multiple of 2 pi, then cosine on [0,pi].
B cosmax(B t,B rad){
 // Fold once more for the tiny overhang of the outer angle box.
 B p=lit(pi),d=abs(abs(abs(t)-p)-p);
 d=p-abs(d-p);
 return cosine(bigger(0,d-rad));
}
B sinmid(B t){
 B p=lit(pi);
 if(t.c>pi)t=t-2*p;
 else if(t.c< -pi)t=t+2*p;
 return sine(t);
}
// Upper phase at fixed x, p, q. No c = sqrt(1-q) in a denominator.
double ph(double x,double p,double q){
 if(!p||!q)return 0;
 B u=root(q),v=root(em(4*B(p))),d=1-B(q);
 B r=u*v*inv(root(1+d*sq(v))),z=r;
 for(int j=0;j<4;j++)z=z*inv(1+root(1+sq(z)));
 B f=0;
 require(abs(z).high()<.1);
 for(int j=10;j>=0;--j)f=lit(1./(2*j+1))-sq(z)*f;
 // asinh(c v)/c from the binomial series after seven halvings
 B t=v;
 for(int j=0;j<7;j++)t=t*inv(root(2+2*root(1+d*sq(t))));
 B y=d*sq(t),g=1;
 require(abs(y).high()<.01);
 for(int j=10;j>=1;j--)g=1-g*y*lit(double((2*j-1)*(2*j-1))/(2*j*(2*j+1)));
 return (64*u*t*(g+B(0,2e-22))-8*z*(f+B(0,2e-22))+(B(x)-p)*r).high();
}
// These library calls only propose a bound. ph checks it before use.
double lower_p(double x,double q,double angle){
 if(angle<=0||x<=0||q<=0)return 0;
 double a=0,b=x,c=sqrt(1-q),d=sqrt(q);
 for(int i=0;i<11;i++){
  double p=.5*(a+b),u=sqrt(expm1(4*p)),r=d*u/sqrt(1+(1-q)*u*u);
  double f=.5*(d*(c==0?u:asinh(c*u)/c)-atan(r))+(x-p)*r;
  if(f<angle)a=p;else b=p;
 }
 if(a>0 && a<=x && ph(x,a,q)<angle)return a;
 return 0;
}
B& operator+=(B& x,B y){return x=x+y;}
B& operator-=(B& x,B y){return x=x-y;}
struct I{
 double a,b;
 I(double lo=0,double hi=0):a(lo),b(hi){}
 double mid()const{return (a+b)*.5;}
 double rad()const{return (b-a)*.5;}
 B m()const{return (B(a)+b)*.5;}
 B d()const{return (B(b)-a)*.5;}
 double norm()const{return max(abs(a),abs(b));}
 bool cap(double l,double r){a=max(a,l);b=min(b,r);return a<=b;}
};
I operator+(I x,I y){return {(B(x.a)+y.a).low(),(B(x.b)+y.b).high()};}
I operator*(I x,I y){
 B a=B(x.a)*y.a,b=B(x.a)*y.b,c=B(x.b)*y.a,d=B(x.b)*y.b;
 return {min({a.low(),b.low(),c.low(),d.low()}),max({a.high(),b.high(),c.high(),d.high()})};
}
I realpart(I r,I t){
 return r*I(cosine(t.b).low()-1.e-14,cosine(t.a).high()+1.e-14);
}
I imagpart(I r,I t){
 B a=sine(t.a),b=sine(t.b);
 return r*I(min(a.low(),b.low()), t.b<pi/2-1.e-14?b.high():t.a>pi/2+1.e-14?a.high():1.);
}
double lower3(I a,double b){
 B l=B(a.a)*third(),r=B(a.b)*third(),h=B(b)*third();
 auto f=[&](B x){return x*x*x-3*x*h*h;};
 return min({(l*l*l).low(),f(l).low(),f(r).low(),f(clip(h,l,r)).low()});
}
struct Box{I X,q,x[3],t[3];};
