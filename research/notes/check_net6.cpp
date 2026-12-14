// g++ -std=c++17 -O3 check_net6.cpp -o check_net6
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
 puts("N,w,B,G,J,pre_abs,removed_model,removed_actual,positive_by_qt,by_t,signed,net");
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


   long double delta[50]={},a[50][50]={},v[50][50]={};
   for(int mask=1;mask<(1<<q.size());++mask){
     int c=1,k=0;
     long double b=base;
     for(int t=mask;t;t&=t-1){
       int i=__builtin_ctz(t),p=q[i];
       c*=p;++k;b/=p-1;
       if(k%2==0 && 1LL*c*p*p>=D){
         if(t&(t-1))break;
         assert(c<D);
         for(int j=int(q.size())-1;j>i;--j){
           int r=q[j];
           v[p][r]+=b/(r-1);
           b*=1.L-1.L/(r-1);
         }
         B+=b;delta[p]+=b;
         for(int m=((n+3)/4+c-1)/c;m*c<=3*n/4;++m){
           if(f[n-m*c])continue;
           int r=0;
           for(int j=int(q.size())-1;j>i;--j)if(m%q[j]==0){r=q[j];break;}
           double x=log(double(n-m*c))/(log(n)*h);
           if(r)a[p][r]+=x;else delta[p]-=x;
         }
         break;
       }
       assert(c<D);
     }
   }
   for(int w:{7,11,17,23,31,43}){
     long double G=0,J=0,E=0,V=0,A=0,L=0;
     for(int p:q){
       long double x=0;
       for(int r:q)if(r>=w && r<p){
         x+=a[p][r]-v[p][r];V+=v[p][r];A+=a[p][r];
         L+=max(0.L,a[p][r]-v[p][r]);
       }
       G+=max(0.L,delta[p]);J+=max(0.L,x);E+=abs(delta[p]-x);
     }
     long double T=0,R=0;
     for(int r:q){
       R+=delta[r];
       long double u=0;
       if(r>=w) for(int p:q) if(p>r) u+=a[p][r]-v[p][r];
       T+=max(0.L,u);
     }
     assert(A-V<=T+1e-9 && T<=L+1e-9 && abs(R-(A-V))<=E+1e-9);
     assert(abs(G-J)<=E+1e-9 && J<=L+1e-9);
     printf("%d,%d,%.12f",n,w,B);
     for(auto x:{G,J,E,V,A,L,T,A-V,R})printf(",%.12f",double(x/B));
     puts("");
   }
 }
}
