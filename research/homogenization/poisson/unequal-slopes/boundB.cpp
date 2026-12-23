#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cassert>
using namespace std;
const int N=512, L=4096;
const double C=.908;
int main(){
 double Z[]={0,.2,.4,.6,.8,1,1.2,1.4,1.6,2,2.5,3};
 double bounds[]={.058,.065,.076,.091,.109,.130,.151,.172,.194,.239,.297,.355};
 for(int l=0;l<12;l++){
   double z=Z[l], out=0;
   double R[N+1]={};
   for(int i=5*L;i<=32*L;i++){
     double x=double(i)/L, t=sqrt(x);
     double p[160],q[161],f[161],sum=0;
     p[0]=1;q[0]=f[0]=0;
     for(int k=1;k<160;k++)p[k]=p[k-1]*x/k;
     for(double &v:p)sum+=v;
     for(int k=0;k<160;k++){q[k+1]=q[k]+p[k]/sum;f[k+1]=f[k]+(x-k)*p[k]/sum;}
     for(int h=1;h<=N;h++){
        double b=(double(h)/N)/t;
        int k=clamp((int)(x-z/b)+1,0,160);
        R[h]=max(R[h],b*f[k]-z*q[k]);
        k=clamp((int)(x+z/b)+1,0,160);
        R[h]=max(R[h],b*(f[k]-f[160])-z*(q[160]-q[k]));
     }
   }
   for(int i=1;i<=N;i++){
     int j=0;while((i-1)*(i-1)+j*j<N*N)++j;
     out=max(out,7*C*z/54+C/9*(R[i]+R[j]+2./L));
   }
   printf("%.3f %.9f %.9f\n",z,out,bounds[l]);fflush(stdout);
   assert(out+1e-7<bounds[l]);
 }
}
