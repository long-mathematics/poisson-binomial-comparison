#include "rigor.h"
const B k=lit(.0778),C=1+k,spline_base=lit(b0);
long long calls;
int maxd,j;
B P[4][4];
void setup(){
 B h=inv(lit(nodes[j+1])-lit(nodes[j]));
 for(int i=0;i<4;i++){
  B *p=P[i],a=(lit(spl[j+1][i][0])-lit(spl[j][i][0]))*h,d=lit(spl[j+1][i][1]);
  p[0]=lit(spl[j][i][0]);p[1]=lit(spl[j][i][1]);
  p[2]=(3*a-2*p[1]-d)*h;p[3]=(p[1]+d-2*a)*h*h;
  if(j==0){
   require(spl[0][i][0]==0 && spl[0][i][1]==0);
   require(abs(p[2]).high()<2 && abs(p[3]).high()<10);
  }
 }
}
void go(Box box,int depth){
 ++calls;maxd=max(maxd,depth);
 I &X=box.X,q=box.q,*x=box.x,*t=box.t;
 for(int i=1;i>=0;i--)x[i].a=max(x[i].a,x[i+1].a);
 for(int i=1;i<3;i++)x[i].b=min(x[i].b,x[i-1].b);
 for(int i=0;i<3;i++)if(x[i].a>x[i].b)return;
 I S=x[0]+x[1]+x[2];if(!X.cap(S.a,S.b))return;
 for(int i=0;i<3;i++){
  I e=x[(i+1)%3]+x[(i+2)%3];
  if(!x[i].cap((B(X.a)-e.b).low(),(B(X.b)-e.a).high()))return;
  B a=0,b=0;
  for(int l=0;l<i;l++)a+=x[l].b;
  for(int l=i+1;l<3;l++)b+=x[l].a;
  if(!x[i].cap(((X.a-a)*lit(1./(3-i))).low(),((X.b-b)*lit(1./(i+1))).high()))return;
 }
 B e[3],de[3],ee[3],xr[3],umin[3],umax[3],ud[3],jm=0,je=0,jr=0;
 I ci[3],si[3],r[3];
 B y[3],z[3],xt=0,at=0,errz=0,dm=0,dT=0;
 for(int i=0;i<3;i++){
  I l=x[i];
  if(!t[i].cap(0,ph(l.b,l.b,q.b)))return;
  double a=lower_p(l.b,q.b,t[i].a);
  if(!x[i].cap(a,x[i].b))return;
  l=x[i];xr[i]=l.d();
  e[i]=negexp(4*l.m());de[i]=-4*e[i];ee[i]=8*negexp(4*B(l.a))*sq(xr[i]);
  jm+=.5*(1-e[i]);je+=.5*ee[i];jr+=.5*(ee[i]-de[i]*xr[i]);
  umin[i]=.5*(1-e[i]);ud[i]=2*negexp(4*B(a));umax[i]=.5+(l.m()-a-.25)*ud[i];
  r[i]={negexp(l.b).low(),negexp(l.a).high()};
  ci[i]=realpart(r[i],t[i]);si[i]=imagpart(r[i],t[i]);
  B ex=negexp(l.m());y[i]=ex*cosine(t[i].m());z[i]=ex*sine(t[i].m());
  xt+=l.m();at+=y[i]*third();dT+=t[i].d();
  B h=sq(l.d())+sq(t[i].d());
  dm+=r[i].b*root(h)*third();errz+=.5*r[i].b*h;
 }
 I A=ci[0]+ci[1]+ci[2];
 B wr[4],wd[4],w2[4],er[4],ed[4],xm=X.m(),dx=X.d(),R=negexp(xm),Ru=negexp(X.a);
 for(int i=0;i<4;i++){
  B*a=P[i],g=xm-lit(nodes[j]);
  wr[i]=a[0]+g*(a[1]+g*(a[2]+g*a[3]));
  wd[i]=a[1]+g*(2*a[2]+g*3*a[3]);w2[i]=2*a[2]+g*6*a[3];
  er[i]=sq(dx)*(.5*abs(w2[i])+abs(a[3])*dx);ed[i]=sq(dx)*3*abs(a[3]);
 }
 double bmin=1e9,maxq=0,last=0,sus[3]={};
 B slope[4],slx[4][3],val[4];
 // Cubic Bernstein coefficients on the q interval.
 for(int i=0;i<4;i++){
  B l=q.a,r=q.b,a=(l*(3-i)+r*i)*third();
  B b=i==0?l*l:i==1?(l*l+2*l*r)*third():i==2?(r*r+2*l*r)*third():r*r;
  B c=i==0?l*l*l:i==1?l*l*r:i==2?l*r*r:r*r*r;
  B F[4]={1-2*a,3*a-4*b,3*a-4*b,3*a-9*b+6*c},G[4]={a,b,b,b-c};
  B aa=1-2*a;
  B F0=k-spline_base*aa*(1-R),F1=-spline_base*aa*R;
  B err=.5*spline_base*Ru*abs(aa)*dx*dx;
  B D=-spline_base*R*a,D1=spline_base*R*a,Dr=.5*spline_base*a*Ru*dx*dx;
  B J0=F[2]*wr[2],J1=F[2]*wd[2],Jr=abs(F[2])*er[2];
  B E=2*b*wr[2],E1=2*b*wd[2],Er=2*b*er[2];
  for(int l=0;l<4;l++){
   B c=l==2?jm:1;
   F0+=F[l]*wr[l]*c;F1+=F[l]*wd[l]*c;err+=abs(F[l])*er[l]*c;
   D+=G[l]*wd[l]*c;D1+=G[l]*w2[l]*c;Dr+=G[l]*ed[l]*c;
  }
  B vol=0,bs[3];
  for(int l=0;l<3;l++){
   B dc=D+E*e[l],dc1=D1+E1*e[l];
   B dr=Dr+Er*e[l]+b*(abs(wd[2])+abs(w2[2])*dx+ed[2])*jr+(abs(E)+abs(E1)*dx+Er)*(ee[l]-de[l]*xr[l]);
   bool lo=dc.c>=0;
   B u=lo?umin[l]:umax[l],du=lo?2*e[l]:ud[l],eu=lo?.5*ee[l]:0;
   B ur=du*xr[l]+eu;
   B offset=bigger(0.,abs(dc1)*dx+dr-(lo?dc:-dc))*(umax[l]-umin[l]+abs(ud[l]-2*e[l])*xr[l]+.5*ee[l]);
   err+=offset;
   F0+=dc*u;F1+=dc1*u;
   vol+=u;
   bs[l]=dc*du+E*de[l]*u;
   err+=abs(dc)*eu+(abs(dc1)*dx+dr)*ur+abs(E)*ee[l]*u+(abs(E1)*dx+Er)*(ee[l]-de[l]*xr[l])*u;
   sus[l]=max(sus[l],max(0.,-dc.c)*(umax[l].c-umin[l].c));
  }
  err+=Dr*vol+Er*1.5;
  for(int l=0;l<3;l++)err+=Er*e[l]*umax[l];
  err+=(abs(J0+b*wd[2]*vol)*je+(abs(J1+b*w2[2]*vol)*dx+Jr+b*ed[2]*vol)*jr);
  B rad=0;
  for(int l=0;l<3;l++){
   slx[i][l]=bs[l]-.5*de[l]*(J0+b*wd[2]*vol);
   rad+=abs(slx[i][l])*xr[l];
  }
  slope[i]=F1;val[i]=F0-err;
  bmin=min(bmin,(val[i]-abs(F1)*dx-rad).low());
  if(i>0)maxq=max(maxq,abs(F0.c-last));
  last=F0.c;
 }
 double best=1e6,fac=0;
 for(int s=0;s<4;s++){
  B bt=0,T=0;I im;
  for(int i=0;i<3;i++){double sign=s>>i&1?-1:1;im=im+I(sign,sign)*si[i];bt+=sign*z[i]*third();T+=sign*t[i].m();}
  B ct=cosmax(T,dT);
  B bound=bmin-C*bigger(Ru*ct,negexp(X.b)*ct);
  double vl=(bound+lower3(A,im.norm())).low();
  if(vl>1.e-8)continue;
  B aa=at*at-bt*bt,bb=2*at*bt,ma=at*at+bt*bt;
  B base=at*(at*at-3*bt*bt)-ma*errz-(3*root(ma)+dm)*dm*dm;
  B ax[3],ac[3];
  for(int i=0;i<3;i++){
   B zz=(s>>i&1?-1:1)*z[i];
   ax[i]=bb*zz-aa*y[i];ac[i]=-aa*zz-bb*y[i];
  }
  B st=sinmid(T)*C*R;
  B cmin=-cosmax(T-lit(pi),dT);
  for(int l=0;l<2;l++){
   B a=base,gg=l?st:B(0),ca=l?cosmax(T,0):ct;
   a-=C*(R*ca+.5*Ru*dx*dx);
   if(l)a-=C*(R*.5*bigger(0,-cmin)*sq(dT)+Ru*dx*smaller(2,dT));
   for(int i=0;i<3;i++)a-=abs(ac[i]+gg)*t[i].d();
   double vt=1e6;
   for(int i=0;i<4;i++){
    B b=slope[i]+C*R*ca;
    B h0=ax[0]+slx[i][0],h1=ax[1]+slx[i][1],h2=ax[2]+slx[i][2];
    auto loss=[&](B d){return (abs(b+d)*dx-d*(xm-xt)+abs(h0-d)*xr[0]+abs(h1-d)*xr[1]+abs(h2-d)*xr[2]).high();};
    double pen=min({loss(-b),loss(h0),loss(h1),loss(h2)});
    vt=min(vt,(val[i]-pen).low());
   }
   vl=max(vl,(a+vt).low());
  }
  require(isfinite(vl));
  best=min(best,vl);
  if(vl<=1.e-8)fac=max(fac,ma.c);
 }
 if(best>1.e-8)return;
 if(depth>96){fprintf(stderr,"Failed segment %d, X %.10g q %.10g\n",j,xm.c,q.mid());exit(2);}
 // Heuristic split scores do not enter the bounds.
 double high=0;I*cur=&X;
 auto test=[&](I&l,double z){if(z>high)high=z,cur=&l;};
 bool large=j>=12;
 test(X,dx.c*((large?.065:.16)+R.c*.16)+dx.c*dx.c*(large?2.4:1.8));
 test(box.q,q.rad()*(.08*min(1.,xm.c)+q.rad()*.36)+.25*maxq);
 for(int i=0;i<3;i++){
  double f=large?(.09+fac*.45)*r[i].b+.03:(.1+fac*.45)*r[i].b;
  test(x[i],xr[i].c*((large?.055:.16)+fac*.27+xr[i].c*(large?.50:.55)));
  test(t[i],f*t[i].rad()*(.45+t[i].rad())+min((large?.06:.22)*sus[i],(large?.025:.25)*t[i].rad()));
 }
 I bak=*cur;require(bak.mid()>bak.a && bak.mid()<bak.b);
 cur->b=bak.mid();go(box,depth+1);cur->a=bak.mid();cur->b=bak.b;go(box,depth+1);
}
int main(int argc,char**argv){
 require(argc==4 && fegetround()==FE_TONEAREST);
 j=atoi(argv[1]);int u=atoi(argv[2]),v=atoi(argv[3]);
 require(0<=j&&j<16&&0<=u&&u<v&&v<=1024);
 setup();Box box;
 box.X={max(1./131072,lit(nodes[j]).low()),lit(nodes[j+1]).high()};
 box.q={u/1024.,v/1024.};
 for(int i=0;i<3;i++){box.x[i]={0,(box.X.b*lit(1./(i+1))).high()};box.t[i]={0,pi+1.e-15};}
 go(box,0);printf("ok %d %d %d %lld %d\n",j,u,v,calls,maxd);
}
