#include "grid.h"
const double piup=3.141592653590;
long long calls=0,tests=0,steps=0;
struct Curve{
 double p[2],d[2],r[2];
 double err;
 void make(I X,I q,int i,int j){
  B y=q.a,z=q.b,a=(y*(3-i)+z*i)*third();
  B b=i==0?y*y:i==1?(y*y+2*y*z)*third():i==2?(z*z+2*y*z)*third():z*z;
  B c=i==0?y*y*y:i==1?y*y*z:i==2?y*z*z:z*z*z;
  B F[3]={1-2*a,3*a-4*b,3*a-9*b+6*c},G[3]={a,b,b-c};
  B beta=lit(b0),e=negexp(X.a),e1=abs(beta*F[0])*e,e2=abs(beta*a)*e;
  B R[2]={e,negexp(X.b)},P[2],D[2];
  for(int l=0;l<2;l++){
   P[l]=lit(k)-beta*F[0]*(1-R[l]);D[l]=-beta*a*R[l];
   r[l]=(lit(C)*R[l]).c;
  }
  for(int f=0;f<3;f++){
   int h=f==2?3:f;
   B invh=inv(lit(nodes[j+1])-lit(nodes[j]));
   B v=lit(spl[j][h][0]),g=lit(spl[j][h][1]),s=(lit(spl[j+1][h][0])-v)*invh,t=lit(spl[j+1][h][1]);
   B u=(3*s-2*g-t)*invh,w=(g+t-2*s)*sq(invh),dd=0;
   for(int l=0;l<2;l++){
    B x=B(l?X.b:X.a)-lit(nodes[j]);
    P[l]+=F[f]*(v+x*(g+x*(u+x*w)));
    D[l]+=G[f]*(g+x*(2*u+x*3*w));
    dd=bigger(dd,abs(2*u+6*w*x));
   }
   e1+=abs(F[f])*dd;e2+=abs(G[f]*6*w);
  }
  for(int l=0;l<2;l++){
   require(P[l].r+D[l].r+(lit(C)*R[l]).r<1e-9);
   p[l]=P[l].c;d[l]=D[l].c;require(abs(p[l])+abs(d[l])<10);
  }
  err=((e1+2*B(X.b)*e2+lit(C)*e)*sq(X.d())*.5).high();
 }
};
struct Arc{
 vector<pair<double,double>> v;double er;
 void build(double lo,double hi){
  v.clear();int n=max(1,(int)ceil((hi-lo)*24));
  er=(hi-lo)*(hi-lo)/(8.*n*n)+1e-12;
  for(int j=0;j<=n;j++){
   double t=lo+(hi-lo)*j/n;
   B w=B(t)-lit(pi)*(2*round(t/(2*pi)));
   v.push_back({t,cosine(w).high()});
  }
 }
 double minval(double r,double t,V&grad){
  double z=1e9;grad={};
  for(auto [x,y]:v){
   double f=-r*y-t*x;if(f<z)z=f,grad.t=-x;
  }
  return z-r*er;
 }
};
struct Problem{
 I X,q;
 int seg,mode;
 Cloud sm,big;
 Curve c[4];
 double xmax,amin,amax,bmax,tmax;
 double tol;
 void initc(I x,I Q,int j,int sign,double l,double h,double eps){
  X=x;q=Q;seg=j;mode=sign;tol=eps;
  double cap=mode?min({h,(B(X.b)-l).high(),X.b*.5}):X.b*(N&&N<8&&j>=7?.34375:.5)+1.e-13;
  sm.build(0,max(.00005,cap),Q.b,eps);
  if(mode)big.build(l,h,Q.b,eps);
  double ma=max(sm.maxA,big.maxA),mb=max(sm.maxB,big.maxB),mt=max(sm.maxT,big.maxT);
  amin=(1-negexp(X.a)).low();
  amax=X.b*ma+1e-8;bmax=X.b*mb+1e-8;tmax=X.b*mt+1e-8;
  if(N&&j>=11){bmax=min(bmax,.481*N);amax=min(amax,1.37*N);}
  for(int i=0;i<4;i++)c[i].make(X,q,i,j);
 }
 Rect rect(){return {max(0,int(floor(amin*M))),int(ceil(amax*M)),0,int(ceil(bmax*M))};}
 double oracle(V v,Rect &box,Arc&ang,int i,V &gradient){
  require(abs(v.a)+abs(v.b)+abs(v.t)<100 && v.g==0);
  steps++;Curve &w=c[i];
  V gf;double f=box.get(v,gf);
  double minv[2]={1e10,1e10};V gmin[2]={};

  double av=sqrt(v.a*v.a+v.b*v.b)+abs(w.d[0])+abs(w.d[1])+1e-10;
  for(auto &s:sm.pts){
   double vert=v.b*s.b+v.t*s.t;
   double y=v.a*s.a-abs(vert)-v.g-av*s.err;
   for(int l=0;l<2;l++){
    double u=w.d[l]>=0?s.u:s.up;
    double z=(y+w.d[l]*u)*s.z;
    if(z<minv[l]){
     double dir=vert<0?1:-1;
     minv[l]=z;gmin[l]=s.z*V{s.a,dir*s.b,dir*s.t,-1};
    }
   }
  }
  double ans=1e12;
  for(int l=0;l<2;l++){
   double d=w.d[l],x=l?X.b:X.a;
   V gt,gb={};double val=w.p[l]+ang.minval(w.r[l],v.t,gt);
   double bigv=0,H=0;
   if(mode){
    bigv=1e12;
    for(auto&s:big.pts){
     double u=d>=0?s.u:s.up;
     double z=v.a*s.a+mode*(v.b*s.b+v.t*s.t)+d*u-av*s.err-minv[l]*s.x;
     if(z<bigv)bigv=z,H=s.x,gb={s.a,mode*s.b,mode*s.t,0};
    }
   }
   double a=val+(x+K0*(N-bool(mode)))*minv[l]+bigv;
   if(a<ans)ans=a,gradient=gt+gb+(x-H+K0*(N-bool(mode)))*gmin[l];
  }
  gradient=gradient+gf+V{0,0,0,double(N-bool(mode))};
  return f+ans+(N-bool(mode))*v.g-w.err-.25*(X.b-X.a)*abs(minv[0]-minv[1])-1e-7;
 }
 struct Vertex{
  double x,y;V dir;
 };
 struct Hull{
  vector<Vertex> a;
  void add(Vertex e){
   if(!a.empty()&&a.back().x==e.x){
    if(a.back().y<=e.y)return;
    a.pop_back();
   }
   while(a.size()>=2){
    auto &l=a[a.size()-2],&m=a.back();
    if((m.y-l.y)*(e.x-m.x)<(e.y-m.y)*(m.x-l.x))break;
    a.pop_back();
   }
   a.push_back(e);
  }
  double slope(int i){
   if(i+1>=(int)a.size())return 5;
   return clamp((a[i+1].y-a[i].y)/(a[i+1].x-a[i].x),-5.,5.);
  }
 };
 double dual(V v,Rect &box,Arc&ang,int i,V &gradient){
  require(abs(v.a)+abs(v.b)+abs(v.t)<100 && v.g==0);
  steps++;Curve &w=c[i];
  V gf;double f=box.get(v,gf);
  double ans=1.e10,slopes[2];
  for(int l=0;l<2;l++){
   double x=l?X.b:X.a,d=w.d[l];
   V gt;
   double y=w.p[l]+ang.minval(w.r[l],v.t,gt);
   Hull S,H;S.add({0,0,{}});if(!mode)H.add({0,0,{}});
   double av=sqrt(v.a*v.a+v.b*v.b)+abs(d)+1.e-10;
   auto buildh=[&](Hull& side,Cloud& cloud,int sign){
    for(auto &p:cloud.pts){
     double dir=sign?sign:(v.b*p.b+v.t*p.t>0?-1.:1.);
     double a=v.a*p.a+dir*(v.b*p.b+v.t*p.t)+d*(d>=0?p.u:p.up)-av*p.err;
     side.add({p.x,a,{p.a,dir*p.b,dir*p.t,0}});
    }
   };
   buildh(S,sm,0);if(mode)buildh(H,big,mode);
   double m=N-bool(mode);
   int a=0,b=0;double sl=-5.;
   for(;;){
    double cur=m*S.a[a].x+H.a[b].x;
    if(cur>=x-1.e-12)break;
    double u=S.slope(a),z=H.slope(b);
    sl=min(u,z);
    if(sl==5)break;
    if(u<=z)a++;
    else b++;
   }
   slopes[l]=sl;
   // Recheck the proposed line directly on every atom.
   auto support=[&](Cloud&cloud,int sign,V&grad){
    double lo=sign?1.e10:0;
    grad={};
    for(auto&p:cloud.pts){
     double dir=sign?sign:(v.b*p.b+v.t*p.t>0?-1.:1.);
     double a=v.a*p.a+dir*(v.b*p.b+v.t*p.t)+d*(d>=0?p.u:p.up)-av*p.err-sl*p.x;
     if(a<lo)lo=a,grad={p.a,dir*p.b,dir*p.t,0};
    }
    return lo;
   };
   V vs,vh={};
   y+=sl*x+m*support(sm,0,vs);
   if(mode)y+=support(big,mode,vh);
   if(y<ans){
    ans=y;gradient=gt+vh+m*vs;
    if(sl>-5&&sl<5){
     int a0=a,b0=b;if(a>0&&S.slope(a-1)==sl)a0--;else if(b>0)b0--;
     double t=m*S.a[a].x+H.a[b].x,r=m*S.a[a0].x+H.a[b0].x;
     if(t>r){
      double frac=clamp((x-r)/(t-r),0.,1.);
      gradient=gt+frac*(m*S.a[a].dir+H.a[b].dir)+(1-frac)*(m*S.a[a0].dir+H.a[b0].dir);
     }
    }
   }
  }
  gradient=gradient+gf;
  return f+ans-.25*(X.b-X.a)*max(0.,slopes[1]-slopes[0])-w.err-1.e-7;
 }
 bool solve(Rect &box,Arc&arc,int i,V&bestv){
  constexpr int n=3;
  if(N&&box.bl==0&&arc.v.front().first<=0&&arc.v.back().first>=0){
   double h=X.mid()/2,t=min(pi,ph(h,h,q.b));
   for(double a:{-exp(-X.mid()*(1.-1./max(N,1))),-pow(1-2*(1-exp(-h)*cos(t))/max(N,1),N-1)}){
    V z{a,0,0,0},g;
    if(dual(z,box,arc,i,g)>0){bestv=z;return true;}
   }
  }
  double x[4]={bestv.a,bestv.b,bestv.t,bestv.g};
  double R[4][4]={};
  double s=exp(-X.mid()*.75);
  R[0][0]=s*s;R[1][1]=s*s;R[2][2]=.36*s*s;R[3][3]=.012;
  double best=-1e30;
  for(int iter=0;iter<96;iter++){
   V v={x[0],x[1],x[2],x[3]},g={};
   {
    double a=N?dual(v,box,arc,i,g):oracle(v,box,arc,i,g);
    if(a>best)best=a,bestv=v;
    if(a>0)return true;
    
   }
   double b[4]={g.a,g.b,g.t,g.g},d[4]={},h=0;
   for(int l=0;l<n;l++)for(int j=0;j<n;j++)d[l]+=R[l][j]*b[j];
   for(int l=0;l<n;l++)h+=b[l]*d[l];
   if(h<=1.e-22)break;
   double len=sqrt(h);
   if(best+len<0 && x[3]<=0 && iter>12)break;
   for(int l=0;l<n;l++){
    x[l]+=d[l]/len/(n+1);
    for(int j=0;j<n;j++)R[l][j]=(R[l][j]-2.*d[l]*d[j]/h/(n+1))*(n*n/(n*n-1.));
   }
  }
  return false;
 }
 int failed;Rect bad;I badt;V bv;
 bool rec(Rect box,I T,int dep,int mask,V v){
  tests++;box.setup();Arc arc;arc.build(T.a,T.b);
  int need=0;
  if(N&&seg>=11&&box.bl>0.731*box.ah+1.e-6)return true;
  if(N&&seg>=11&&box.bl>.49*M*N+.4*(N*M-box.al)+1.e-6)return true;
  for(int i=0;i<4;i++)if(mask&(1<<i)){
   if(!solve(box,arc,i,v)){
    need=mask&~((1<<i)-1);break;
   }
  }
  if(!need)return true;
  failed=need;bad=box;badt=T;bv=v;
  if(dep==0)return false;
  auto L=box,H=box;
  double db=(box.bh-box.bl)*1./M,da=(box.ah-box.al)*1./M;
  double dt=T.b-T.a;
  if(N==4&&q.b>.90&&dep<6&&box.bl==0&&box.al<.9*X.a*M&&box.ah>X.a*M&&X.b<1.4&&dt<3.2&&mode)return false;
  if(dt>2.8 && (T.b>2.5||T.a< -2.5)){
   double m=T.a< -2.5?-1.8:1.8;
   if(m<=T.a||m>=T.b)m=T.mid();
   return rec(box,{T.a,m},dep-1,need,v)&&rec(box,{m,T.b},dep-1,need,v);
  }
  if(dt>.8 && db<.32 && da<.64){
   return rec(box,{T.a,T.mid()},dep-1,need,v)&&rec(box,{T.mid(),T.b},dep-1,need,v);
  }
  if(db>.5*da&&db>1./M)L.bh=H.bl=(box.bl+box.bh)/2;
  else if(da>1./M)L.ah=H.al=(box.al+box.ah)/2;
  else return false;
  return rec(L,T,dep-1,need,v)&&rec(H,T,dep-1,need,v);
 }
 bool go(int dep){
  calls++;
  V v={-exp(-X.mid()),0,0,0};
  return rec(rect(),{-tmax,tmax},dep,15,v);
 }
};
int failures=0;
bool prove(int j,I x,I q,int s,I h,int depth){
 Problem P;double tol=(depth<5?.002:depth<9?.0008:depth<13?.00035:depth<21?.0001:.000045);
 P.initc(x,q,j,s,h.a,h.b,tol);
 if(P.go(j>=11?14:depth<8?3:depth<13?5:depth<20?8:16))return true;
 if(depth>=27){
  printf("fail %d x %.7g %.7g q %.7g %.7g s %d h %.6g %.6g  mask %d A %d-%d B %d-%d T %.3g,%.3g  v %.3g,%.3g,%.3g,%.3g\n",j,x.a,x.b,q.a,q.b,s,h.a,h.b,P.failed,P.bad.al,P.bad.ah,P.bad.bl,P.bad.bh,P.badt.a,P.badt.b,P.bv.a,P.bv.b,P.bv.t,P.bv.g);fflush(stdout);failures++;return false;
 }
 double dx=x.rad()*(1.2+.5*x.b),dq=q.rad()*(.5+1.7*x.b+1.4*q.b+3*(q.b>.95)),dh=s?(depth>=2?h.rad()*(j>=7?.42:.65):0.):0.;
 I *cur=dx>=dq?&x:&q;if(dh>max(dx,dq))cur=&h;
 I bak=*cur;
 cur->b=bak.mid();I a=h;a.a=max(a.a,(N&&N<8&&j>=7?.34375:.5)*x.a-1.e-13);a.b=min(a.b,x.b);
 if((!s||a.a<=a.b)&&!prove(j,x,q,s,a,depth+1))return false;
 cur->a=bak.mid();cur->b=bak.b;h.a=max(h.a,(N&&N<8&&j>=7?.34375:.5)*x.a-1.e-13);h.b=min(h.b,x.b);
 return (s&&h.a>h.b)||prove(j,x,q,s,h,depth+1);
}
int main(int argc,char**argv){
 require(argc==5 && fegetround()==FE_TONEAREST);
 init();
 for(int j=atoi(argv[1]);j<=atoi(argv[1]);j++){
  I x={max(.0625,lit(nodes[j]).low()),min(4.5,lit(nodes[j+1]).high())};
  for(int s:{0,1,-1}){
   if(s!=atoi(argv[2]))continue;
   for(int k=atoi(argv[3]);k<=atoi(argv[4]);k++)
   if(!prove(j,x,{k*.25,(k+1)*.25},s,{x.a*(N&&N<8&&j>=7?.34375:.5)-1.e-13,x.b},0))break;
   printf("%d %d %d %d %d %d %lld %lld %lld\n",N,j,s,atoi(argv[3]),atoi(argv[4]),failures,calls,tests,steps);fflush(stdout);
  }
 }
 return failures?1:0;
}
