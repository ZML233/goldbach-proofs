// g++ -std=c++17 -O3 check_group.cpp -o check_group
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
 puts("N,set,B,actual,energy_discount,row_deficit,group_deficit,groups,worst_q");
 for(int j=1;j<=150;++j)for(int off:{0,2,4}){
   int n=j<=120?6*(j*1000000/6)+off:6*((3750011*(j-120)+137)/6)+off,z=2;
   if(n>M)n-=6;
   while(1LL*z*z*z*z*z<=n)++z;
   long double y=powl(z,2.4999999L);
   int D=floorl(y);
   assert(min(y-D,D+1-y)>1e-9L);
   vector<int> q;
   for(int d=z-1;d>1;--d) if(!f[d]&&n%d)q.push_back(d);
   vector<int> cost(1<<q.size());
   for(int mask=1;mask<(int)cost.size();++mask){
     int sum=1;
     for(int sub=mask;sub;sub=(sub-1)&mask){
       int prod=1,k=0;
       for(int u=sub;u;u&=u-1){
         int d=q[__builtin_ctz(u)];
         prod*=d;++k;
         if(prod>=D || (k%2==0 && 1LL*prod*d*d>=D)){prod=D;break;}
       }
       if(prod<D)sum+=k%2?-1:1;
     }
     cost[mask]=-sum;
     assert(cost[mask]>=0);
     if(__builtin_popcount(mask)==2){
       int a=q[__builtin_ctz(mask)],b=q[__builtin_ctz(mask&(mask-1))];
       assert(cost[mask]==(a*b*b*b>=D));
     }
   }
   double h=.6601618158468696*n/(log(n)*log(n));
   for(int t=n;t>1;){
     int d=f[t]?f[t]:t;
     if(d>2)h*=double(d-1)/(d-2);
     while(t%d==0)t/=d;
   }
   double B=0;
   const double base=double(3*n/4-(n-1)/4)/(log(n)*h);
   vector<double> model(cost.size(),base);
   for(int mask=0;mask<(int)cost.size();++mask)
     for(int u=0;u<(int)q.size();++u)
       model[mask]*=(mask>>u&1)?1./(q[u]-1):double(q[u]-2)/(q[u]-1);
   auto cumulative=model;
   for(int u=0;u<(int)q.size();++u)
     for(int mask=0;mask<(int)cost.size();++mask) if(!(mask>>u&1))
       cumulative[mask]+=cumulative[mask|(1<<u)];
   for(int mask=0;mask<(int)cost.size();++mask){
     double ref=base;
     for(int u=0;u<(int)q.size();++u) if(mask>>u&1)ref/=q[u]-1;
     assert(abs(cumulative[mask]-ref)<1e-11*ref);
   }
   double A=0,E=0,R=0,G=0,peak=0;
   int worst=0,groups=0;
   vector<double> diff(q.size());
   for(int mask=1;mask<(int)cost.size();++mask) if(cost[mask]){
     long long d=1;
     double b=cost[mask]*model[mask];
     for(int u=0;u<(int)q.size();++u) if(mask>>u&1)d*=q[u];
     double a=0;
     for(long long m=((n+3)/4+d-1)/d;m*d<=3*n/4;++m){
       int p=n-d*m;
       if(f[p])continue;
       bool good=true;
       for(int u=0;u<(int)q.size();++u)if(m%q[u]==0){
         if(!(mask>>u&1)){good=false;break;}

       }
       if(!good)continue;
       double w=cost[mask]*log(p)/(log(n)*h);
       a+=w;

     }
     B+=b;A+=a;E+=pow(max(b-a,0.),2)/b;R+=max(b-a,0.);
     diff[31-__builtin_clz(unsigned(mask))]+=b-a;
   }
   for(unsigned i=0;i<q.size();i++){
     G+=max(diff[i],0.);
     if(diff[i]>peak){peak=diff[i];worst=q[i];}
     if(diff[i]!=0)groups++;
   }
   assert(B>0 && B-A<=G+1e-8 && G<=R+1e-8 && R<=sqrt(E*B)+1e-8);
   printf("%d,%d,%.12f,%.12f,%.12f,%.12f,%.12f,%d,%d\n",n,int(j>120),B,A/B,sqrt(E/B),R/B,G/B,groups,worst);
 }
}
