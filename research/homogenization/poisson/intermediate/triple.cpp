// g++ -O3 -fno-fast-math -ffp-contract=off -std=c++17 triple.cpp -o triple
#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;

using U=unsigned long long;
constexpr int K=2500, B=14, S=1<<B;
constexpr double C=.909, mult=C/(27-12*C);
constexpr U Z=U(S)*S;
long long cells=0,tests=0;
void law(U z, int L,int H,double *p){
   int k=z/Z;
   assert(L<=k && k<=H && H-L+1<=K && z<=5600*Z);
   p[k-L]=1;double a=1;
   for(int i=k;i>L;i--){p[i-L-1]=p[i-L]*(i*Z)/z;a+=p[i-L-1];}
   for(int i=k;i<H;i++){p[i+1-L]=p[i-L]*z/((i+1)*Z);a+=p[i+1-L];}
   for(int i=0;i<=H-L;i++)p[i]/=a;
}
struct Row{
 double dif[K+1],q[K+1];int L,H;
 void init(int y,int v,int j,int rev){
   double p0[K],p1[K];
   U z=U(j)*y*y,w=U(j)*y*(y+v);
   int u=int(sqrt(double(w)/Z))+1;assert(U(u)*u*Z>=w);
   int radius=11*u+72;
   L=max(0,int(z/Z)-radius);H=int(w/Z)+radius;
   law(z,L,H,p0);law(w,L,H,p1);
   q[0]=dif[0]=0;
   for(int k=0;k<=H-L;k++){
      double delta=v?(p0[k]-p1[k])*S/v:double(j)*y/S*(p0[k]-(k?p0[k-1]:0));
      q[k+1]=q[k]+(rev?p0[k]:p1[k]);
      dif[k+1]=dif[k]+(rev?-delta:delta);
   }
 }
 double val(int k,double w,int rev)const{
    int i=clamp(k-L,0,H-L+1);
    double s=dif[i]+q[i]*w;return rev?w-s:s;
 }
 int opt(double w,int rev)const{
   int l=L;
   for(int k=L+1;k<=H+1;k++)
     if(val(k,w,rev)>val(l,w,rev))l=k;
   return l;
 }
 double best(double w,int rev)const{
   double t[8]={};
   double sign=rev?-1:1;
   for(int i=0;i<=H-L+1;i++)t[i%8]=max(t[i%8],sign*(dif[i]+q[i]*w));
   return (rev?w:0)+*max_element(t,t+8);
 }
};
struct Corner{
 Row a,b,e;
 double v,f;
 void init(int Y,int V,int rev){
    v=double(V)/S;
    a.init(Y,V,1,rev);b.init(Y,V,2,rev);e.init(Y,V,3,rev);
    f=e.best(0,rev);
 }
 double upper(double r,int rev)const{
   double w2,w3;
   if(v*r>=1)w2=w3=1/v;
   else{w2=r*(2-v*r);w3=r*(3-v*r*(3-v*r));}
   return mult*(8*f+6*a.best(w2,rev)+w3);
 }
};
struct Box{
 Corner p[4];double dy,dv,v;int rev;
 bool proof(double l,double h,int depth){
   tests++;
   if(l*v>=1)return true;
   double m=(l+h)/2;
   double charge=(12+5*h)*dy*dy+(1+2*h+2*h*h+2*h*h*h)*dv*dv+0.14*(v+dv)*(h-l)*(h-l)+.000002;
   int k=p[0].b.opt(m,rev);
   bool ok=true;
   for(auto &c:p){
      if(c.b.val(k,l,rev)-c.upper(l,rev)<charge || c.b.val(k,h,rev)-c.upper(h,rev)<charge){ok=false;break;}
   }
   if(ok)return true;
   if(depth==0 || h-l<=dy*.125)return false;
   return proof(l,m,depth-1)&&proof(m,h,depth-1);
 }
 bool check(int Y,int V,int dy0,int dv0,int R){
   cells++;rev=R;dy=double(dy0)/S;dv=double(dv0)/S;v=double(V)/S;
   for(int i=0;i<4;i++)p[i].init(Y+(i%2)*dy0,V+(i/2)*dv0,rev);
   return proof(0,4,18);
 }
};
void rec(int y,int v,int a,int b,int rev){
 Box box;
 if(box.check(y,v,a,b,rev))return;
 if(a==1||b==1){
   printf("fail %.10f %.10f %d\n",double(y)/S,double(v)/S,rev);exit(1);
 }
 if(a*2>=b){rec(y,v,a/2,b,rev);rec(y+a/2,v,a/2,b,rev);}
 else{rec(y,v,a,b/2,rev);rec(y,v+b/2,a,b/2,rev);}
}
int main(int argc,char **argv){
 for(int r=1;r>=0;--r)
  for(int i=argc>1?atoi(argv[1]):20;i<(argc>2?atoi(argv[2]):328);i++){
   for(int j=0;j<18;j++)rec(i*S/8,j*S/4,S/8,S/4,r);
   printf("%d %.3f boxes %lld tests %lld\n",r,(i+1)/8.,cells,tests);fflush(stdout);
  }
}
