#include "grid.h"
double lambda,lowlim,rl,il,cut;
long long calls=0;
void tail(I r,I y,int n,int depth){
 calls++;
 if((B(y.a)+B(lambda)*r.a).low()>cut || (B(y.a)-B(r.b)*.4).low()> .49)return;
 B u=r.m(),v=y.m(),a=1,b=0;
 for(int j=0;j<n;j++){
  B t=a*u-b*v;b=a*v+b*u;a=t;
 }
 B h=root(sq(r.d())+sq(y.d())),l=root(sq(B(r.norm()))+sq(B(y.b))),p=n*h;
 for(int j=0;j<n-1;j++)p=p*l;
 if((a-p).low()>-lowlim)return;
 if(depth>48){printf("failed n=%d x=%g y=%g thresh %g val %.9g\n",n,r.a,y.a,lowlim,a.c);fflush(stdout);exit(1);}
 if(r.rad()>y.rad()){
  tail({r.a,r.mid()},y,n,depth+1);tail({r.mid(),r.b},y,n,depth+1);
 }else{
  tail(r,{y.a,y.mid()},n,depth+1);tail(r,{y.mid(),y.b},n,depth+1);
 }
}
int main(){
 require(fegetround()==FE_TONEAREST);
 for(int j=1;j<=32;j++){
  double q=j/32.;
  Cloud g;g.build(0,3,q,.00005);
  rl=-.05;il=.05;lambda=.055;
  for(auto &s:g.pts){
   rl=min(rl,(1-B(s.a)-s.err).low());il=max(il,(abs(B(s.b))+s.err).high());
   lambda=max(lambda,((abs(B(s.b))+s.err)*inv(B(s.a)-s.err)).high());
   require((abs(B(s.b))-(1-B(s.a))*.4+2*s.err).high()<.49);
  }
  printf("%d %g %g %g\n",j,rl,il,lambda);fflush(stdout);
  require(rl>-.37&&il<.481&&lambda<.731);
  for(int n:{4,5,6,7,8,9,10,11,12,13,14,15,16}){
   lowlim=1;
   for(double r:{q-1./32,q}){
    B beta=lit(n<=7?.064:n<16?.055:.054),v=lit(n==4?.041:n==5?.0413:n<16?.037:.04),h=r<.5?B(1):lit(.98889);
    B bound=lit(.0778)-beta*(1-2*B(r))*h+v*r*(3-4*B(r))-lit(.01111)*(lit(1.0778)+9*beta*r);
    lowlim=min(lowlim,bound.low());
   }
   require(lowlim>.0018);
   if(n<16){
    cut=smaller(lambda,(B(n-1)*lambda+negexp(B(4.5)*inv(n))*root(1+sq(B(lambda))))*inv(n)).high();
    tail({rl,1},{0,il},n,0);
   }else{
    for(int i=50;i<101;i++){
     B u=B(i)*(1./512),w=cosine(u)+sine(u)*inv(lambda);
     for(int j=0;j<4;j++)w=w*w;
     B v=i==100?B(1):-cosine(B(i+1)*(1./32));
     require((w*lowlim-v).low()>0);
    }
   }
  }
 }
 printf("tail ok %lld\n",calls);
}
