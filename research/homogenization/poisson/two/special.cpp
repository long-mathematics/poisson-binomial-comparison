#define main oldmain
#include "deriv.cpp"
#undef main
int main(){
 constexpr T q=1./512;
 for(int k=3;k<=7;k++)for(int j=0;j<=2048;j++){
  T x=7.25+j/2048.,t=(x-k)/(2*x-k);
  Test m(0,x,t);
  for(int i=0;i<15;i++)for(int l=0;l<N;l++)m.pos[i][l]=(i==0&&l>k);
  if(gap(q,x,t,m)<21*q*q){printf("fail %d %.8f\n",k,x);return 1;}
 }
 puts("special 10245 points passed");
}
