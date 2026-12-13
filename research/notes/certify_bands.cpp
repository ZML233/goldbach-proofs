// Lower sums in bins ((i-1)/M,i/M]. Each bin may supply one core
// and one optional prime (distinct primes; diagonals vanish in the limit).
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using Big=__uint128_t;
constexpr U Q=10000000000000000ULL;
constexpr int H[]={50,60,65,70,72,74,75,76,78,80,85,90,100};
constexpr int K=sizeof(H)/sizeof(*H);
void run(int M,int nmax,int first){
 assert(M>=20 && M%20==0 && M<10000000 && first>=2 && nmax%2==1);
 int D=5*M/2,L=5*M;
 vector<vector<U>> a(nmax+1,vector<U>(D));
 a[0][0]=Q;
 vector<U> b(L+1,Q); // cumulative optional subsets
 U sums[K]={};
 auto add=[](U &x,U y){assert(UINT64_MAX-x>=y);x+=y;};
 for(int i=M;i>=first;--i){
   for(int n=min(nmax,M-i);n>=0;--n){
     int lo=n*(i+1),hi=min(D-1,n*M);
     if(n%2){
       for(int u=max(lo,D+n+3-3*i);u<=hi;u++){
         U w=a[n][u]/i;
         if(!w)continue;
         for(int h=0;h<K;h++){
           int t=M*H[h]/20-u-i;
           if(t>=0)add(sums[h],U(Big(w)*b[t]/Q));
         }
       }
     }
     if(n<nmax){
       hi=min(hi,D-1-(n%2?3:1)*i);
       for(int u=lo;u<=hi;u++)add(a[n+1][u+i],a[n][u]/i);
     }
   }
   if(i>first)for(int j=L;j>=i;j--)add(b[j],b[j-i]/i);
 }
 printf("%d,%d,%d",M,nmax,first);
 for(U x:sums)printf(",%llu",(unsigned long long)x);
 puts("");fflush(stdout);
}
int main(int argc,char**argv){
 printf("bins,odd_limit,first");for(int h:H)printf(",b%d",h);puts("");
 for(int j=1;j<argc;j++)run(atoi(argv[j]),15,max(2,atoi(argv[j])/500));
}
