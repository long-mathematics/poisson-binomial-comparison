// g++ -O3 -std=c++17 -ffp-contract=off cones.cpp -o cones
#include <cstdio>
#include <cmath>
#include <cassert>
#include <algorithm>
#include <cstdlib>
using namespace std;
constexpr int K=240;
constexpr double C=.908;
struct Vec{
 double b,c,w;
 Vec operator+(Vec v)const{return {b+v.b,c+v.c,w+v.w};}
 Vec operator*(double t)const{return {b*t,c*t,w*t};}
 double dot(Vec v)const{return b*v.b+c*v.c+w*v.w;}
};
struct Law{
 double z,p[K+1],q[K+2],f[K+2];
 void init(double a){
    assert(a>0&&a<=96);z=a;int m=int(a);
    p[m]=1;double tot=1;
    for(int i=m;i>0;i--){p[i-1]=p[i]*i/z;tot+=p[i-1];}
    for(int i=m;i<K;i++){p[i+1]=p[i]*z/(i+1);tot+=p[i+1];}
    q[0]=0;f[0]=0;
    for(int i=0;i<=K;i++){p[i]/=tot;q[i+1]=q[i]+p[i];f[i+1]=f[i]+(a-i)*p[i];}
 }
 // prefix [0,k), or its complement if b<0
 int cut(double t,double b) const{
    if(!b)return t>0?K+1:0;
    double u=t/b;
    return u<=0?0:u>=K?K+1:int(u)+1;
 }
 double single(double b,double h)const{
    double t=b*z-h;int k=cut(t,b);
    double s=b*f[k]-h*q[k];
    return b<0?b*f[K+1]-h*q[K+1]-s:s;
 }
};
long long cnt=0;
struct Problem{
 Law X[4],Y[4]; double pen,delta;
 Vec grad(int j,int k,Vec v)const{
    const auto &A=X[j],&B=Y[k];
    int n=3-j-k;
    double x=0,y=0,w=0;
    for(int i=0;i<=K;i++){
       double a=A.z-i;
       int l=B.cut(v.b*a+v.c*B.z-n*v.w,v.c);
       double q=v.c<0?B.q[K+1]-B.q[l]:B.q[l];
       double f=v.c<0?B.f[K+1]-B.f[l]:B.f[l];
       x+=A.p[i]*q*a;y+=A.p[i]*f;w+=A.p[i]*q;
    }
    return {x,y,-n*w};
 }
 double upper(Vec v,Vec trial)const{
    double r=3*(grad(2,1,v).dot(v)+grad(1,2,v).dot(v));
    for(int j=2;j<=3;j++)r+=(j==3?1:3)*(X[j].single(v.b,(3-j)*v.w)+Y[j].single(v.c,(3-j)*v.w));
    double prev=r;
    r+=3*(X[1].single(v.b,2*v.w)+Y[1].single(v.c,2*v.w));
    double a=abs(v.b)+abs(v.c);
    double s=sqrt((X[1].z+delta)*v.b*v.b+(Y[1].z+delta)*v.c*v.c);
    double extra=max(0.,.025*s-.045*v.w+.045*delta*a);
    double er=extra+(C/27)*r-(1-C)*v.w;
    const double A=(1-13*C/27)*.5;
    double X0=X[1].z-delta,Y0=Y[1].z-delta;
    double n=sqrt(X0*trial.b*trial.b+Y0*trial.c*trial.c);
    double g=n?(X0*v.b*trial.b+Y0*v.c*trial.c)/n:0;
    double ax=max({.097*s,.08*v.w+.073*s,.14*v.w+.04*s,.18*v.w+.005*s,
                   .22*v.w-.04*g,.25*v.w-.082*g,A*v.w-.141*g});
    return max(er,ax-A*v.w+C/27*prev)+pen*a+2e-8;
 }
 struct Node {Vec v;};
 Node node(Vec v)const{return {v};}
 bool check(Node a,Node b,Node c,int dep)const{
    ++cnt;
    Vec g=grad(1,1,(a.v+b.v)+c.v)*(1-6*C/27);
    for(Vec q:{a.v,b.v,c.v})if(!q.b && !q.c)g={0,0,0};
    Vec t=a.v+b.v+c.v;
    auto yes=[&](Vec v){return (v.b==0 && v.c==0)?g.w==0:g.dot(v)>=upper(v,t);};
    if(yes(a.v)&&yes(b.v)&&yes(c.v))return true;
    if(!dep){printf("ray %.9g %.9g %.9g raw %.9g\n",a.v.b,a.v.c,a.v.w,grad(1,1,a.v).dot(a.v)*(1-6*C/27)-upper(a.v,t)+pen*(abs(a.v.b)+abs(a.v.c)));return false;}
    if(!a.v.b && !a.v.c) {
       double X0=X[1].z-delta,Y0=Y[1].z-delta;
       auto dot=[&](Vec x,Vec y){return X0*x.b*y.b+Y0*x.c*y.c;};
       double f=dot(b.v,c.v);
       if(f*f<.90*dot(b.v,b.v)*dot(c.v,c.v)){
          Node mid=node((b.v+c.v)*.5);
          return check(a,b,mid,dep-1)&&check(a,mid,c,dep-1);
       }
    }
    Node m=node((b.v+c.v)*.5);
    return check(m,a,b,dep-1)&&check(m,c,a,dep-1);
 }
 bool square(Vec o,Vec x,Vec y)const{
    Node a=node(o),b=node(o+x),c=node(o+y),d=node(o+x+y);
    return check(a,b,c,32)&&check(d,c,b,32);
 }
 bool verify(double x,double y,double dx){
   for(int j=1;j<=3;j++){X[j].init(x*j);Y[j].init(y*j);}
   delta=dx;pen=.52*dx*dx/8;
   for(int s:{-1,1})for(int k:{-1,1}){
     Vec a={double(s),0,0},b={0,double(k),0},w={0,0,4};
     if(!square(w,a,b)||!square(a,b,w)||!square(b,a,w))return false;
   }
   return true;
 }
};
int main(int argc,char **argv){
 Problem p;
 int lo=atoi(argv[1]),hi=atoi(argv[2]),den=atoi(argv[3]);long long old=0;
 for(int i=lo;i<=hi && (argc<5||i<=atoi(argv[4]));i++){
   for(int j=i;j<=hi;j++){
    if(!p.verify(double(i)/den,double(j)/den,1./den)){
       printf("fail %.6f %.6f %lld\n",double(i)/den,double(j)/den,cnt);return 1;
    }
   }
   printf("pass %d %lld +%lld\n",i,cnt,cnt-old);fflush(stdout);old=cnt;
 }
}
