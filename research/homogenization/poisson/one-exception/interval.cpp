#include <cassert>
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
using namespace std;
using I=long long;using W=__int128_t;
constexpr int B=44;constexpr I T=1LL<<B;
constexpr W sq(I a){return W(a)*a;}
struct R{I l,h; R(I x=0):l(x*T),h(x*T){} R(I a,I b):l(a),h(b){assert(a<=b && a>=-100000*T && b<=100000*T);}};
R pt(I x){return R(x,x);}
R operator+(R a,R b){return R(a.l+b.l,a.h+b.h);}
R operator-(R a){return R(-a.h,-a.l);}
R operator-(R a,R b){return a+(-b);}
I down(W x){return I(x>>B);}
I up(W x){return -down(-x);}
R operator*(R a,R b){
 W x=W(a.l)*b.l,y=W(a.l)*b.h,z=W(a.h)*b.l,w=W(a.h)*b.h;
 return R(down(min({x,y,z,w})),up(max({x,y,z,w})));
}
R operator/(R a,int b){assert(b>0);return R(a.l/b-(a.l<0),a.h/b+(a.h>0));}
R inv(R a){assert(a.l>0);return R(sq(T)/a.h,sq(T)/a.l+1);}
R rt(R x){
 assert(x.l>=0);
 I a=I(sqrt(double(x.l)*T))-1,b=I(sqrt(double(x.h)*T))+2;
 a=max(0LL,a);assert(sq(a)<=W(x.l)*T && sq(b)>=W(x.h)*T);
 return R(a,b);
}
R high(R a,R b){return R(max(a.l,b.l),max(a.h,b.h));}
R low(R a,R b){return -high(-a,-b);}
R magnitude(R a){return high(high(a,-a),0);}
constexpr int M=4096;
R ph[8*M+1],cdf[8*M+1];
R lookup(I x,bool dens){
 bool neg=x<0;if(neg)x=-x;
 R r;
 if(x>=8*T)r=dens?R(0,1):R(T-1,T);
 else{
   int j=x>>(B-12);I t=(x*M)%T;
   const R* tab=dens?ph:cdf;
   r=tab[j]+pt(t)*(tab[j+1]-tab[j])+R(-131072,131072);
   r=high(0,low(1,r));
 }
 return neg&&!dens?1-r:r;
}
R norm(R x){return R(lookup(x.l,false).l,lookup(x.h,false).h);}
R phi(R x){x=magnitude(x);return R(lookup(x.h,true).l,lookup(x.l,true).h);}
R eta(int i,int d){
 if(i<0)return -eta(-i,d);
 assert(i<d);
 int a=d+i,b=d-i,k=0;
 while(a>2*b){b*=2;k++;}
 R z=R(a-b)/(a+b),q=z*z,v=0;
 for(int j=35;j>=1;j-=2)v=R(1)/j+q*v;
 return z*v+R(0,1)+R(k)*R(12193974156572LL,12193974156573LL)/2;
}
const R C=R(1101)/1000;
int N;
struct Eval{
 int t;R s,k,alpha,ia,phi_a;
 R X[513],A[513],V[513];
 void setup(int u,int m,R K){
   t=u;s=R(t)/80;k=K;alpha=s*k;ia=t?inv(alpha):inv(k);phi_a=phi(alpha);
   for(int i=0;i<=m;i++)if(i*t<80*N){
     X[i]=R(t*i)/(80*N); A[i]=eta(i*t,80*N);
     V[i]=rt(1-X[i]*X[i]);
   }
 }
 R F(int i,int j,R r){
   R z=pt(I(abs(i+j))*(T/N));
   int l=abs(j);
   if(max(i,l)*t>=80*N)return z;
   R d=t?magnitude(A[i]+(j>=0?A[l]:-A[l]))*ia:z*ia;
   R f;
   if(t){
    R e=norm(d+alpha),b=norm(d-alpha);
    f=(1+X[i]*(j>=0?X[l]:-X[l]))*(e-b)*80/t+z*(e+b-1);
   }else f=z*(2*norm(d)-1)+2*k*phi(d);
   R q=k*phi_a*V[i]*V[l]*phi(d)*inv(ph[0]);
   return f-r*low(q,f-z);
 }
};
int main(){
 static_assert((-3LL>>1)==-2);
 ifstream f("normal");
 for(int i=0;i<=8*M;i++)assert(f>>ph[i].l>>ph[i].h>>cdf[i].l>>cdf[i].h);
 assert((2*cdf[7*M/4]-1).l*10000>9198*T);
 int n0,n1;I p,a,b0,b1,k2,r;
 assert(cin>>n0>>n1>>p>>a>>b0>>b1>>k2>>r);
 R k=rt(pt(k2)),beta(b0,b1);
 long long count=0,extra=0; I standard=T,outer=T;
 for(int t=0;t<140;t++){
   N=t<52?16:(t<124?128:256);
   R u=t<124?R(201)/4000:R(0),v=t<124?R(9)/100:R(133)/1000;
   int m=t?min(4*N,(80*N+t-1)/t):4*N;
   Eval left,right;left.setup(t,m,k);right.setup(t+1,m,1);
   R base=pt(p)*left.F(0,0,0),U[513],L[513],val[513],F[513];
   for(int i=0;i<=m;i++){
     R x=pt(I(i)*(T/N));val[i]=x; L[i]=low(x*4/3,1);
     F[i]=right.F(i,0,0);
     U[i]=(C*F[i]-x-pt(a)*high(0,left.F(i,0,pt(r))-x))/2;
   }
   R cost=t<52?C*11/(80*N*N):C/(4*N);
   for(int i=0;i<=m;i++)for(int j=-i;j<=i;j++){
     R x=val[i],y=val[abs(j)];
     R ls=u*(x*L[abs(j)]+y*L[i]);
     R h=left.F(i,j,pt(2*r))-x-y;
     R core=U[i]+U[abs(j)]-base-beta*h+(j<0?-ls:ls);
     R score=core+2*v*x*y*(j<0?-right.s:left.s)-cost;
     standard=min(standard,score.l); count++;
     if(i==4*N && t<=20){
       R w=core+C*(x-F[i])/2+(j<0?-2*v*y:R(0))-cost;
       outer=min(outer,w.l);extra++;
     }
   }
 }
 cout<<n0<<" "<<n1<<" "<<count<<" "<<extra<<" "<<standard<<" "<<outer<<"\n";
 assert(standard*10000>54*T && outer*100>4*T);
}
