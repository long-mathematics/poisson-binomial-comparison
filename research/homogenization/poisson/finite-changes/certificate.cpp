// Exact comparison certificate. Floating point proposes integer roots only.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using W=__int128_t;
constexpr I R=1LL<<31;
constexpr int T=65536, X=128, M=1024;
#ifdef REPLAY
constexpr int N=100, K=330;
#else
constexpr int N=96, K=320;
#endif
constexpr I Z=1LL<<22, U=1LL<<36, J=6750, q=227, alpha=J-6*q;
constexpr I V=1LL<<34, H=1LL<<52;
I ceilq(W a,W b){assert(a>=0&&b>0);return (a+b-1)/b;}
I isq(W z){
   I a=sqrt((long double)z);
   while(W(a)*a>z)--a;
   while(W(a+1)*(a+1)<=z)++a;
   assert(a>=0&&W(a)*a<=z&&W(a+1)*(a+1)>z);
   return a;
}

struct Grid{
 vector<int> knots;
 vector<I> val;
 vector<I> wt;
 void init(int id){
    // units 1/M
    int step=1;
    while(step<64 && 2*step*T<=id*64)step*=2;
    for(int a=0;a<=2*M;a+=step){
        if(a<=step*64 || !(a&(a-1)))knots.push_back(a);
    }
    int n=knots.size();
    for(int i=1;i<n;i++)knots.push_back(-knots[i]);
    sort(knots.begin(),knots.end());
    val.resize(knots.size(),0);
 }
 // val units 1/(2RM), slope and weight units 1/(4RM)
 void weights(){
   I prev=-2*R*M;
   for(int i=0;i<(int)knots.size();i++){
      I b=2*R*M;
      if(i+1<(int)knots.size()){
         I d=knots[i+1]-knots[i],a=(val[i+1]-val[i])*2*M;
         assert(a%d==0);
         b=a/d;
      }
      assert(b>=prev);wt.push_back(b-prev);prev=b;
   }
   assert(val.front()==2*R*M&&val.back()==2*R*M);
 }
 I f(I w)const{
    // argument w/Z, upper value in units 1/U
    if(abs(w)==2*Z)return U;
    assert(abs(w)<2*Z);
    int k=int(upper_bound(knots.begin(),knots.end(),w*M/Z)-knots.begin())-1;
    if(knots[k]*Z>w*M)--k;
    I a=w*M-knots[k]*Z,b=knots[k+1]*Z-w*M;
    assert(a>=0&&b>=0);
    return ceilq((W(val[k])*b+W(val[k+1])*a)*U,W(a+b)*2*R*M);
 }
};
struct Dot{I m,d;}; // m=P+Q, d=P-Q in units of R
inline I eval(Dot p,int z){return 2*M*p.d+I(z)*(R-p.m);}
#ifdef REPLAY
#include "audit.hpp"
#else
struct Curve{
 Dot a[K+2];
 int n;
 void init(int i,int id,int j,I root){
    I p[K+1],r[K+1];
    auto fillp=[&](I *v,I z){
       int k=int(z/V);assert(z>0&&z<=135*V);
       I sum=v[k]=H;
       for(int l=k;l>0;l--){v[l-1]=W(v[l])*l*V/z;sum+=v[l-1];}
       for(int l=k;l<K;l++){v[l+1]=W(v[l])*z/((l+1)*V);sum+=v[l+1];}
       I s=0;
       for(int l=0;l<=K;l++){s+=v[l];v[l]=W(R)*s/sum;}
    };
    I m=i*(V/X),h=W(id)*root/(2*T);
    fillp(p,j*(m-h));fillp(r,j*(m+h));
    a[0]={0,0};n=1;
    for(int k=0;k<=K;k++){
      I u=p[k],v=r[k];
      if(u+v==a[n-1].m)continue;
      Dot b{u+v,u-v};
      // upper hull
      while(n>=2){
        auto g=a[n-2],h=a[n-1];
        if((W)(h.d-g.d)*(b.m-h.m)>(W)(b.d-h.d)*(h.m-g.m))break;
        --n;
      }
      a[n++]=b;
      if(u+v==2*R)break;
    }
    assert(a[n-1].m==2*R);
 }
 void upper(Grid& g)const{
    int j=n-1;
    for(int i=0;i<int(g.knots.size());i++){
       int z=g.knots[i];
       while(j>0&&eval(a[j-1],z)>=eval(a[j],z))--j;
       g.val[i]=max(g.val[i],eval(a[j],z));
    }
 }
};
#endif
struct Lower{
 I m[N+1],d[N+1];
 struct E{I p,r;};
 E atom[N],sum[N+1];
 int n;
 void init(){
   for(int i=0;i<=N;i++){
     I h=min(i,N-i);m[i]=4*R*h*h/(N*N);
     if(i>N/2)m[i]=2*R-m[i];
     d[i]=min(m[i],2*R-m[i]);
   }
 }
 void update(Curve& c){
    int j=1;
    for(int i=1;i<N;i++){
      while(c.a[j].m<m[i])++j;
      auto a=c.a[j-1],b=c.a[j];
      d[i]=min(d[i],a.d+I((W)(b.d-a.d)*(m[i]-a.m)/(b.m-a.m)));
    }
 }
 void finish(){
   int k=0;
   for(int i=0;i<=N;i++){
      while(k>=2&&(W)(d[k-1]-d[k-2])*(m[i]-m[k-1])<=(W)(d[i]-d[k-1])*(m[k-1]-m[k-2]))--k;
      m[k]=m[i];d[k++]=d[i];
   }
   n=k-1;
   for(int i=0;i<=n;i++){
     sum[i]={m[i]+d[i],m[i]-d[i]};
     if(i){atom[i-1]={sum[i].p-sum[i-1].p,sum[i].r-sum[i-1].r};assert(atom[i-1].p>=0&&atom[i-1].r>=0);}
   }
 }
};
struct Single{
 Grid g[2];Lower low;
 I three,errL,errU;
 void build(int id){
    int t=(id+T-1)/T;
    assert(id<=288360);
    low.init();three=0;
    for(auto& h:g)h.init(id);
    for(int i=5*X;i<=32*X;i++){
       Curve a;I root=isq(W(i)*V*V/X);
       for(int j=1;j<=3;j++){
         a.init(i,id,j,root);
         if(j==1)low.update(a);
         if(j<=2)a.upper(g[j-1]);
         else for(int k=0;k<a.n;k++)three=max(three,a.a[k].d*(U/R));
       }
    }
    low.finish();for(auto& h:g)h.weights();
    errL=ceilq(U,100000000)+ceilq((t<=1?2:t<=2?5:t<=4?30:150)*U,8*X*X);
    errU=ceilq(U,500000)+ceilq((t<=1?2:t<=2?4:t<=4?16:45)*U,8*X*X);
 }
};
struct Line{
 W a,b;
 I at(I w)const{
    constexpr W Q=W(4)*R*R;
    W n=2*Z*a+w*b;
    assert(n>=-Q*4*Z&&n<=Q*4*Z);
    return I(n*U/(Q*2*Z))-1;
 }
};
template<int s> Line support(const Lower& x,const Lower& y,I w){
   // w is twice the test offset in units 1/Z
   int h=s==1?y.n:0;
   W a=0,b=0;
   for(int i=0;i<x.n;i++){
      auto p=x.atom[i];
      W u=(4*Z-w)*p.p,v=(4*Z+w)*p.r;
      if(s==1){
        while(h>0&&u*y.atom[h-1].p<=v*y.atom[h-1].r)--h;
        a+=W(p.p)*y.sum[h].p;b+=W(p.r)*y.sum[h].r;
      }else{
        while(h<y.n&&u*y.atom[h].r<=v*y.atom[h].p)++h;
        a+=W(p.p)*(2*R-y.sum[h].r);b+=W(p.r)*(2*R-y.sum[h].p);
      }
   }
   return {a-b,W(4)*R*R-a-b};
}
I mixed(const Grid&x,const Grid&y,int sign){
   W z=0;
   for(int k=0;k<(int)x.knots.size();k++)z+=W(x.wt[k])*y.f(-sign*x.knots[k]*(Z/M));
   return ceilq(z,4*R*M);
}
constexpr int L=64;
struct Slab{
 int lo,hi;I score[L+1],A[L+1],B[L+1];
 struct Cell{int a,b,c,d;};vector<Cell> cells;
 void init(int i,int j){
   lo=i;hi=j;
   for(int k=0;k<=L;k++){
     score[k]=k==L?2*Z:min(2*T,3*lo)*I(k);
     A[k]=10*U*J;B[k]=0;
   }
 }
 void pair(const Single& l,const Single& h,const Single& r,const Single& t){
    for(int sign:{1,-1}){
      I S=h.three+t.three+3*(mixed(h.g[0],t.g[1],sign)+mixed(h.g[1],t.g[0],sign));
      I err=alpha*(l.errL+r.errL)+10*q*(h.errU+t.errU);
      Line lines[2*L];
      for(int k=0;k<L;k++){
        I w=score[k]+score[k+1];
        lines[k]=sign==1?support<1>(l.low,r.low,w):support<-1>(l.low,r.low,w);
        lines[2*L-1-k]=sign==1?support<1>(l.low,r.low,-w):support<-1>(l.low,r.low,-w);
      }
      for(int k=0;k<=L;k++)for(int dir:{1,-1}){
        I w=dir*score[k];
        I lower=U;
        if(k>0)lower=min(lower,lines[dir>0?k-1:2*L-k].at(w));
        if(k<L)lower=min(lower,lines[dir>0?k:2*L-1-k].at(w));
        A[k]=min(A[k],alpha*lower-q*(S+3*h.g[1].f(w)+3*t.g[1].f(sign*w)+abs(w)*(U/(2*Z)))-err);
        B[k]=max(B[k],q*(3*h.g[0].f(w)+3*t.g[0].f(sign*w)+abs(w)*(U/(2*Z))+3*(h.errU+t.errU)));
      }
    }
 }
};
int main(int argc,char**argv){
 assert(argc==6);
 int start=atoi(argv[1]),stop=atoi(argv[2]),res=atoi(argv[3]),steps=atoi(argv[4]),angles=atoi(argv[5]);
 vector<int> axis{0};int limit=288360;
 while(axis.back()<limit)axis.push_back(min(limit,axis.back()+max(1,(axis.back()+3000)/res)));
 auto up=[&](int i){return int(lower_bound(axis.begin(),axis.end(),i)-axis.begin());};
 auto down=[&](int i){return int(upper_bound(axis.begin(),axis.end(),i)-axis.begin()-1);};
 vector<Slab> slabs;vector<int> use(axis.size());
 for(int i=start;i<stop;){
   int j=min(stop,i+max(1,i/steps));
   Slab g;g.init(i,j);
   for(int k=0;k<angles;k++){
     int a=i*k*1LL*70711/(100000*angles), b=(1LL*j*(k+1)*70711+100000*angles-1)/(100000*angles);
     int c=isq(1LL*i*i-1LL*b*b),d=isq(1LL*j*j-1LL*a*a)+1;
     assert(1LL*c*c<=1LL*i*i-1LL*b*b&&1LL*d*d>=1LL*j*j-1LL*a*a);
     int ia=down(a),ib=up(b),ic=down(c),id=up(d);
     g.cells.push_back({ia,ib,ic,id});
     use[ia]=use[ib]=use[ic]=use[id]=1;
   }
   slabs.push_back(g);i=j;
 }
 vector<Single> data(axis.size());
 cerr<<"nodes "<<count(use.begin(),use.end(),1)<<" slabs "<<slabs.size()<<endl;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<(int)axis.size();i++)if(use[i])data[i].build(axis[i]);
 cerr<<"laws finished"<<endl;
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<(int)slabs.size();i++){
   Slab &a=slabs[i];
   for(auto [l,h,r,t]:a.cells)a.pair(data[l],data[h],data[r],data[t]);
 }
 cout<<setprecision(17);
 for(auto& s:slabs){
    cout<<s.lo<<' '<<s.hi;
    for(auto z:{s.score,s.A,s.B})for(int i=0;i<=L;i++)cout<<' '<<z[i];
    cout<<'\n';
 }
}
