// g++ -O3 -std=c++17 check_signed.cpp -o check_signed
#include <cmath>
#include <cstdio>
#include <vector>
int main(){
 constexpr int M=120000000;
 std::vector<unsigned short> f(M+1);
 for(int i=2;i*i<=M;++i) if(!f[i])
   for(int j=i*i;j<=M;j+=i) if(!f[j]) f[j]=i;
 puts("N,C,A,L,R,S,T,U,C_theta,A_C,L_theta,lower_theta,R_theta");
 auto test=[&](int n){
   int z=1;
   while(1LL*(z+1)*(z+1)*(z+1)*(z+1)*(z+1)<=n) ++z;
   int c=0,a=0,l=0,kcnt[5]={},r=0;
   for(int p=(n+3)/4;p<=3*n/4;++p) if(!f[p]){
     int m=n-p;
     if(!f[m]) ++r;
     if(f[m] && f[m]<=z) continue;
     int k=0;
     while(m>1){
       int d=f[m]?f[m]:m;
       m/=d;
       if(m%d==0){k=0;break;}
       ++k;
     }
     if(!k)continue;
     if(k>4)return false;
     ++kcnt[k];++c;a+=k;l+=k%2?-1:1;
   }
   if(kcnt[1]!=r || 4*r!=5*c-2*a-l+4*kcnt[4]) return false;
   double h=.6601618158468696*n/(log(n)*log(n));
   for(int j=n;j>1;){
     int d=f[j]?f[j]:j;
     if(d>2)h*=double(d-1)/(d-2);
     while(j%d==0)j/=d;
   }
   printf("%d,%d,%d,%d,%d,%d,%d,%d,%.9f,%.9f,%.9f,%.9f,%.9f\n",
     n,c,a,l,r,kcnt[2],kcnt[3],kcnt[4],c/h,double(a)/c,l/h,(5*c-2*a-l)/(4*h),r/h);
   return true;
 };
 for(int j=1;j<=120;++j) if(!test(6*(j*1000000/6)))return 1;
}
