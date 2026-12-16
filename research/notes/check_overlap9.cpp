// g++ -O3 -std=c++17 check_overlap9.cpp -o check_overlap9
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>
using namespace std;
int main(){
 const int M=100000004;
 vector<bool> composite(M+1);
 for(int p=2;p<=M/p;p++) if(!composite[p])
   for(int j=p*p;j<=M;j+=p)composite[j]=true;
 puts("N,X,points,odd,even,mixed,cancel,high_odd,weighted_odd,weighted_even,weighted_cancel");
 for(int b:{1000000,10000000,50000000,100000000})for(int N:{b,b+2,b+4}){
   long double y=powl(N,.410000001L);
   int X=floorl(y);
   assert(min(y-X,X+1-y)>1e-8L);
   vector<int> P;
   for(int r=3;1LL*r*r*r*r*r<=N;r+=2)if(!composite[r] && N%r)P.push_back(r);
   long long points=0,O=0,E=0,mixed=0,C=0,H=0;
   long double ow=0,ew=0,cw=0;
   for(int p=(N+3)/4;p<=3*N/4;p++)if(!composite[p]){
     int n=N-p,f[24],k=0;
     for(int r:P)if(n%r==0)f[k++]=r;
     if(k<3)continue;
     int s=f[0],o=0,e=0,direct=0;
     for(int mask=0;mask<(1<<k);mask++){
       int d=1;
       for(int m=mask;m;m&=m-1)d*=f[__builtin_ctz(m)];
       if(d<=X)continue;
       int sign=__builtin_popcount(mask)%2?1:-1;
       direct+=sign;
       if((mask&1)&&d/s<=X)(sign>0?o:e)++;
     }
     assert(direct==o-e);
     if(o+e==0)continue;
     points++;O+=o;E+=e;C+=min(o,e);
     if(o&&e){mixed++;assert(k>=5);}
     if(s*s*s>X){assert(e==0);H+=o;}
     long double w=logl(p);
     ow+=o*w;ew+=e*w;cw+=min(o,e)*w;
   }
   printf("%d,%d,%lld,%lld,%lld,%lld,%lld,%lld,%.12Lf,%.12Lf,%.12Lf\n",
     N,X,points,O,E,mixed,C,H,ow,ew,cw);
 }
}
