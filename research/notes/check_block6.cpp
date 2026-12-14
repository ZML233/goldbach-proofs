// g++ -std=c++17 -O3 check_block6.cpp -o check_block6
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
 puts("N,Y,D,B,small,direct,deep,net,odd_model,odd_actual,even_model,even_actual,max_m,leaves");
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



   // Ensure every root is in the low block, even at finite N.
   const int Y=D;
   long double low=0,direct=0,deep=0,model[2]={},actual[2]={};
   int max_m=0,leaves=0;
   vector<bool> seen(Y+1);
   auto visit=[&](auto&& self,int d,int i,int depth,long double b)->void{
     const int sign=depth%2?1:-1;
     long double x=0;
     if(d>Y){
       ++leaves;
       for(int m=((n+3)/4+d-1)/d;m<=3*n/4/d;++m){
         assert(m<=n/(Y+1));
         max_m=max(max_m,m);
         if(f[n-m*d])continue;
         bool ok=true;
         for(int j=i+1;j<int(q.size());++j)if(m%q[j]==0){ok=false;break;}
         if(ok)x+=log(double(n-m*d))/(log(n)*h);
       }
       for(int j=i+1;j<int(q.size());++j)b*=1.L-1.L/(q[j]-1);
       model[depth%2]+=b;actual[depth%2]+=x;
       (depth==1?direct:deep)+=sign*(x-b);
       return;
     }
     assert(!seen[d]);seen[d]=true;
     for(int m=((n+3)/4+d-1)/d;m<=3*n/4/d;++m)
       if(!f[n-m*d])x+=log(double(n-m*d))/(log(n)*h);
     low+=sign*(x-b);
     for(int j=i+1;j<int(q.size());++j)self(self,d*q[j],j,depth+1,b/(q[j]-1));
   };
   for(int mask=1;mask<(1<<q.size());++mask){
     int c=1,k=0;
     long double b=base;
     for(int t=mask;t;t&=t-1){
       int i=__builtin_ctz(t),p=q[i];
       c*=p;++k;b/=p-1;
       if(k%2==0 && 1LL*c*p*p>=D){
         if(t&(t-1))break;
         assert(c<D);

         visit(visit,c,i,0,b);
         for(int j=i+1;j<int(q.size());++j)b*=1.L-1.L/(q[j]-1);
         B+=b;
         break;
       }
       assert(c<D);
     }
   }
   printf("%d,%d,%d,%.12f",n,Y,D,B);
   for(auto x:{low,direct,deep,low+direct+deep,model[1],actual[1],model[0],actual[0]})
     printf(",%.12f",double(x/B));
   printf(",%d,%d\n",max_m,leaves);
 }
}
