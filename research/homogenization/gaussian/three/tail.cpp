#include "rigor.h"
// The right endpoint 4.5 in a radial slot includes the entire ray to infinity.
long long calls;
int maxd;
void tail(Box box,int depth,double end,double floor){
 ++calls;maxd=max(maxd,depth);require(depth<=90);
 I *x=box.x,*t=box.t;
 for(int i=1;i>=0;i--)x[i].a=max(x[i].a,x[i+1].a);
 for(int i=1;i<3;i++)x[i].b=min(x[i].b,x[i-1].b);
 if((B(x[0].b)+x[1].b+x[2].b).high()<4.5)return;
 I A,H;double hi=0;I *cur=x;
 for(int i=0;i<3;i++){
  I l=x[i];if(l.a>l.b)return;
  bool cap=l.b==4.5;
  if(!cap&&!t[i].cap(0,ph(l.b,l.b,end)))return;
  I r(cap?0:negexp(l.b).low(),negexp(l.a).high());
  A=A+realpart(r,t[i]);H=H+imagpart(r,t[i]);
  double w=(cap&&l.a>4.4999)?0:r.rad();
  if(w>hi)hi=w,cur=x+i;
  if(t[i].rad()*r.b>hi)hi=t[i].rad()*r.b,cur=t+i;
 }
 if(lower3(A,H.b)+floor>1.e-6)return;
 I bak=*cur;require(bak.mid()>bak.a && bak.mid()<bak.b);
 cur->b=bak.mid();tail(box,depth+1,end,floor);
 cur->a=bak.mid();cur->b=bak.b;tail(box,depth+1,end,floor);
}
int main(){
 require(fegetround()==FE_TONEAREST);
 for(auto v:{pair<double,double>{.04,.00089},{.2,.011},{.45,.05},{1.,.061}}){
  Box b;for(int i=0;i<3;i++){b.x[i]={0,4.5};b.t[i]={0,pi+1.e-15};}
  calls=0;maxd=0;tail(b,0,min(1.,lit(v.first).high()),v.second);
  printf("tail %g %g %lld %d\n",v.first,v.second,calls,maxd);
 }
}
