#include "rigor.h"
int main(){
 require(fegetround()==FE_TONEAREST&&nodes[0]==0&&nodes[1]==.25);
 double mn=1;
 for(int i=0;i<128;i++)for(int j=0;j<128;j++){
  B X((2*i+1)/4096.,1./4096),q((2*j+1)/256.,1./256);
  B F[3]={1-2*q,q*(3-4*q),q*(1-q)*(3-6*q)},G[3]={q,q*q,q*q*(1-q)};
  B res=(lit(.0778)-lit(b0))*(1-.5*X)-lit(1.02)*q*X*X,der=0;
  for(int l=0;l<3;l++){
   int h=l==2?3:l;
   require(spl[0][h][0]==0&&spl[0][h][1]==0);
   B a=lit(spl[1][h][0])*4,d=lit(spl[1][h][1]);
   B u=(3*a-d)*4,v=(d-2*a)*16;
   res+=F[l]*X*(u+X*v);
   der+=G[l]*X*(2*u+3*X*v);
  }
  mn=min(mn,smaller(res+2*der,res+(2-4*X)*der).low());
 }
 printf("%d lower %.10g\n",COUNT,mn);
 return mn>0?0:1;
}
