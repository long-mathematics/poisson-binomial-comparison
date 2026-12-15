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
// A center and absolute error. The one-argument constructor is exact.
struct B{
 double c,r;
 B(double x=0):c(x),r(0){}
 B(double x,double d):c(x),r(d){}
 double low()const{return (c-r)-fuzz*(1+abs(c)+r);}
 double high()const{return (c+r)+fuzz*(1+abs(c)+r);}
};
B op(double c,double r){return {c,r+fuzz*(abs(c)+r+1.e-25)};}
B lit(double c){return op(c,0);}
B operator+(B x,B y){return op(x.c+y.c,x.r+y.r);}
B operator-(B x,B y){return op(x.c-y.c,x.r+y.r);}
B operator-(B x){return {-x.c,x.r};}
B operator*(B x,B y){return op(x.c*y.c,abs(x.c)*y.r+x.r*(abs(y.c)+y.r));}
B abs(B x){return {abs(x.c),x.r};}
B sq(B x){return x*x;}
B inv(B x){
 require(x.c>2*x.r && x.c>1.e-15);
 return op(1/x.c,2*x.r/(x.c*x.c));
}
B root(B x){
 if(x.c<=x.r){double a=sqrt(max(0.,x.c+x.r));return op(0,a);}
 double a=sqrt(x.c);return op(a,x.r/a);
}
B bigger(B x,B y){return {max(x.c,y.c),max(x.r,y.r)};}
B smaller(B x,B y){return {min(x.c,y.c),max(x.r,y.r)};}
B clip(B x,B l,B h){return smaller(h,bigger(l,x));}
B third(){return lit(1./3);}
// Elementary functions by series after argument reduction.
B em(B x){
 B t=x*(1./64),s=1;
 require(abs(t).high()<=.29);
 for(int i=16;i>=2;i--)s=1+t*s*lit(1./i);
 s=t*s+B(0,1.e-20);
 for(int i=0;i<6;i++)s=s*(2+s);
 return s;
}
B negexp(B x){return inv(1+em(x));}
B sine(B x){
 require(abs(x).high()<3.142);
 B y=x*x,z=1;
 for(int i=17;i>0;i--)z=1-y*z*lit(1./((2*i)*(2*i+1)));
 return x*z+B(0,1.e-22);
}
B cosine(B x){
 require(abs(x).high()<3.142);
 B y=x*x,z=1;
 for(int i=17;i>0;i--)z=1-y*z*lit(1./((2*i)*(2*i-1)));
 return z+B(0,1.e-22);
}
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
 if(q==0||p==0)return 0;
 B u=root(B(q)),cc=1-B(q),v=root(em(4*B(p))),r=u*v*inv(root(1+cc*v*v));
 B w=v,t=r;
 for(int i=0;i<6;i++)w=w*inv(root(2*(1+root(1+cc*w*w))));
 B z=w*inv(root(1+cc*w*w)),y=cc*z*z;
 for(int i=0;i<3;i++)t=t*inv(1+root(1+t*t));
 require(abs(t).high()<=.201 && abs(y).high()<=.041);
 B a=0,b=0;
 for(int i=12;i>=0;i--){
  a=lit(1./(2*i+1))+y*a;
  b=lit(1./(2*i+1))-t*t*b;
 }
 B rem(0,1e-17);
 return (.5*(u*64*z*(a+rem)-8*t*(b+rem))+(B(x)-p)*r).high();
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
