// g++ -std=c++17 -O3 check_prefix.cpp -o check_prefix
#include <cmath>
#include <cstdio>
#include <vector>
#include <cassert>
#include <algorithm>
using namespace std;
int main(){
 const int M=120000000;
 vector<unsigned short> f(M+1);
 vector<int> primes;
 for(int i=2;i<=M;++i)if(!f[i]){
   primes.push_back(i);
   if(i<=M/i)for(int j=i*i;j<=M;j+=i)if(!f[j])f[j]=i;
 }
 puts("N,D,cores,B,group,prefix_deficit,pair_mass,open50,open55,open60,open65,open70");
 for(int j=1;j<=150;++j)for(int off:{0,2,4}){
   int n=j<=120?6*(j*1000000/6)+off:6*((3750011*(j-120)+137)/6)+off,z=2;
   if(n>M)n-=6;
   while(1LL*z*z*z*z*z<=n)++z;
   long double y=powl(z,2.4999999L);
   int D=floorl(y);
   assert(min(y-D,D+1-y)>1e-9L);
   vector<int> q;
   for(int d=z-1;d>1;--d) if(!f[d]&&n%d)q.push_back(d);
   double h=.6601618158468696*n/(log(n)*log(n));
   for(int t=n;t>1;){
     int d=f[t]?f[t]:t;
     if(d>2)h*=double(d-1)/(d-2);
     while(t%d==0)t/=d;
   }
   double B=0;
   const double base=double(3*n/4-(n-1)/4)/(log(n)*h);

   vector<double> diff(q.size()),pa(q.size()),pb(q.size()),rest(q.size()),pre(q.size()),exc(q.size());
   double deficit=0,pairmass=0,opened[5]={},totalbad=0,totalexpected=0;
   int cores=0;
   for(int mask=1;mask<(1<<q.size());++mask){
     int c=1,k=0;
     double b=base;
     for(int t=mask;t;t&=t-1){
       int i=__builtin_ctz(t),p=q[i];
       c*=p;++k;b/=p-1;
       if(k%2==0 && 1LL*c*p*p>=D){
         if(t&(t-1))break;
         assert(c<D);
         double initial=b;
         for(int j=i+1;j<(int)q.size();++j){
           b*=double(q[j]-2)/(q[j]-1);
           if(q[j]<7)initial*=double(q[j]-2)/(q[j]-1);
         }
         long double a=0,d=0;
         for(int m=((n+3)/4+c-1)/c;m*c<=3*n/4;++m){
           if(f[n-m*c])continue;
           int least=0;
           for(int j=i+1;j<(int)q.size();++j)if(m%q[j]==0)least=q[j];
           if(!least)a+=log(double(n-m*c));
           else if(least>=7)d+=log(double(n-m*c));
         }
         a/=log(n)*h;d/=log(n)*h;
         pre[i]+=initial-(a+d);exc[i]+=d-(initial-b);
         totalbad+=d;totalexpected+=initial-b;
         double r=b-a;
         ++cores;B+=b;diff[i]+=r;deficit+=max(0.,r);
         if(k==2){pairmass+=b;pa[i]+=a;pb[i]+=b;}else rest[i]+=r;
         for(int j=0;j<5;j++)if(1.L*c*p*p<powl(n,(10+j)/20.L))opened[j]+=b;
         break;
       }
       assert(c<D);
     }
   }
   double g=0;
   for(double x:diff)g+=max(0.,x);
   assert(B>0 && g<=deficit+1e-9);

   printf("%d,%d,%d,%.12f,%.12f,%.12f,%.12f",n,D,cores,B,g/B,deficit/B,pairmass/B);
   for(double x:opened)printf(",%.12f",x/B);
   puts("");
 }
}
