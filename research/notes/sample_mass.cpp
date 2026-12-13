// g++ -std=c++17 -O3 sample_mass.cpp -o sample_mass
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <vector>
#include <random>
#include <cassert>
using namespace std;
int main(){
 const int Z=1000000, draws=1000000;
 vector<bool> mark(Z+1);
 vector<int> primes;
 for(int p=2;p<=Z;++p)if(!mark[p]){
   if(p>3)primes.push_back(p);
   for(int i=2*p;i<=Z;i+=p)mark[i]=true;
 }
 mt19937_64 rng(81721);
 puts("k,z,draws,total_loss,retained50,retained55,retained60,retained65,retained70,retained75,retained80,se50");
 for(int k:{24,32,40,50,60,70,80,90,96}){
   // N=6*2^k, P excludes exactly 2 and 3
   double L=log(6.)+k*log(2.);
   int z=1+int(exp(L/5));
   long long D=floor(powl(z,2.4999999L));
   vector<double> H;
   for(int p:primes)if(p<z)H.push_back((H.empty()?0:H.back())-log1p(-1./(p-1)));
   double B=0,A[7]={},sq=0,sq50=0;
   for(int j=0;j<draws;++j){
     vector<int> f;
     double h=0,l=0;
     // Skip unselected primes by cumulative log survival.
     while(true){
       h+=-log1p(-generate_canonical<double,53>(rng));
       auto i=upper_bound(H.begin(),H.end(),h);
       if(i==H.end())break;
       int p=primes[i-H.begin()];
       f.push_back(p);l+=log(double(p));h=*i;
     }
     if(f.size()<2)continue;
     int loss=0;
     auto rec=[&](auto&& self,int i,long long prod,int sign)->void{
       loss-=sign;
       for(int t=i;t>=0;--t){
         long long p=f[t];
         if(prod>(D-1)/p)continue;
         long long v=prod*p;
         if(sign<0 && v>(D-1)/p/p)continue;
         self(self,t-1,v,-sign);
       }
     };
     rec(rec,int(f.size())-1,1,1);
     assert(loss>=0);
     B+=loss;sq+=loss*loss;
     if(l<=L/2)sq50+=loss*loss;
     for(int t=0;t<7;t++)if(l<=L*(.5+.05*t))A[t]+=loss;
   }
   printf("%d,%d,%d,%.0f",k,z,draws,B);
   for(double a:A)printf(",%.6f",a/B);
   double r=A[0]/B;
   printf(",%.6f\n",sqrt((1-r)*(1-r)*sq50+r*r*(sq-sq50))/B);
   fflush(stdout);
 }
}
