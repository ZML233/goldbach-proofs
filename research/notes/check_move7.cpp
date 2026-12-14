// g++ -std=c++17 -O3 check_move7.cpp -o check_move7
#include <cmath>
#include <unordered_map>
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
 puts("N,Y,b1,tail,expanded,band_model,band_actual,rest,points,mixed,leaves,delta,norm");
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

   const double base=double(3*n/4-(n-1)/4)/(log(n)*h);



   const long double cut=powl(n,0.410000001L);
   const int Y=int(cut);
   assert(Y<=D && min(cut-Y,Y+1-cut)>1e-9L);
   long double delta=0,norm=0;

   long double b1=base,tail=0,expanded=0,bm=0,ba=0;
   for(int p:q)b1*=1.L-1.L/(p-1);
   struct Count {int high=0,odd=0,even=0;};
   unordered_map<int,Count> cnt;
   int leaves=0;
   for(int mask=1;mask<(1<<q.size());++mask){
     long long d=1;
     long double b=base;
     int r=0,last=0;
     for(int i=0;i<int(q.size());++i)if(mask>>i&1){
       last=i;r=q[i];d*=r;b/=r-1;
     }
     if(d<=Y)continue;
     const int k=__builtin_popcount(mask),sign=(k%2?1:-1);
     const bool leaf=d/r<=Y;
     long long power=1;
     for(int j=0;j<10 && power<n;++j)power*=r;
     const bool band=leaf && k%2==0 && power>=n;
     long double x=0,a=0;
     for(long long u=((n+3)/4+d-1)/d*d;u<=3*n/4;u+=d){
       if(f[n-u])continue;
       auto &c=cnt[int(u)];
       c.high+=sign;
       double w=log(double(n-u))/(log(n)*h);
       x+=w;
       if(!leaf)continue;
       bool ok=true;
       for(int j=last+1;j<int(q.size());++j)if(u%q[j]==0){ok=false;break;}
       if(!ok)continue;
       a+=w;
       (sign==1?c.odd:c.even)++;
     }
     expanded+=sign*(x-b);
     if(d<=D){delta+=sign*(x-b);norm+=abs(x-b);}
     if(!leaf)continue;
     leaves++;
     for(int j=last+1;j<int(q.size());++j)b*=1.L-1.L/(q[j]-1);
     tail+=sign*(a-b);
     if(band){bm+=b;ba+=a;}
   }
   int mixed=0;
   for(auto &kv:cnt){
     auto &c=kv.second;
     assert(c.high==c.odd-c.even);
     mixed+=(c.odd>0 && c.even>0);
   }
   assert(abs(tail-expanded)<1e-9L);
   printf("%d,%d,%.12f,%.12f,%.12f,%.12f,%.12f,%.12f,%zu,%d,%d,%.12f,%.12f\n",
     n,Y,double(b1),double(tail),double(expanded),double(bm/b1),double(ba/b1),
     double((tail-bm+ba)/b1),cnt.size(),mixed,leaves,double(delta),double(norm));
 }
}
