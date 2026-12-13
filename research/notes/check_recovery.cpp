// g++ -std=c++17 -O3 check_recovery.cpp -o check_recovery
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
 puts("N,cutoff,D,clean,clean_theta,credit_theta,two_theta,three_theta,more_theta,net_theta");
 for(int j=1;j<=120;++j){
   int n=6*(j*1000000/6),z=2;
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
   double h=.6601618158468696*n/(log(n)*log(n)),g[4]={};
   for(int t=n;t>1;){
     int d=f[t]?f[t]:t;
     if(d>2)h*=double(d-1)/(d-2);
     while(t%d==0)t/=d;
   }
   int clean=0;
   for(auto it=lower_bound(primes.begin(),primes.end(),(n+3)/4);it!=primes.end()&&*it<=3*n/4;++it){
     int p=*it,m=n-p,mask=0;
     if(!f[m]||f[m]>=z){
       bool ok=true;
       while(f[m]){int d=f[m];m/=d;if(m%d==0){ok=false;break;}}
       clean+=ok;continue;
     }
     while(m>1 && (f[m]?f[m]:m)<z){
       int d=f[m]?f[m]:m;
       auto pos=find(q.begin(),q.end(),d);
       assert(pos!=q.end());
       mask|=1<<(pos-q.begin());
       do m/=d;while(m%d==0);
     }
     if(cost[mask]){
       double v=cost[mask]*log(p)/log(n);
       int k=__builtin_popcount(mask);
       assert(k>=2);
       g[0]+=v;g[min(4,k)-1]+=v;
     }
   }
   printf("%d,%d,%d,%d,%.9f,%.9f,%.9f,%.9f,%.9f,%.9f\n",n,z,D,clean,clean/h,g[0]/h,g[1]/h,g[2]/h,g[3]/h,(clean-g[0])/h);
 }
}
