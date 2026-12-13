// g++ -O3 -std=c++17 core_grid.cpp -o core_grid
// Deterministic finite quadrature for the positive boundary expansion.
// t=log_z(p). One possible factor in cell i, odds 1/i, coordinate i/M.
// Prefix states indexed by chosen core sum and total (including extra factors).
#include <vector>
#include <cstdio>
#include <cmath>
#include <algorithm>
using namespace std;
void run(int M,int start,int offset){
 int S=ceil(2.4999999*M)+offset,L=4*M,W=L+1;
 // Marginal without truncation and joint weights below 4 log z.
 vector<double> A[2],J[2],mass(W);
 for(int c=0;c<2;c++){A[c].resize(S);J[c].resize(size_t(S)*W);}
 A[0][0]=J[0][0]=1;
 double total=0;
 for(int i=M;i>=start;--i){
   double w=1./i;
   for(int u=S-1;u>=0;--u)for(int c=0;c<2;c++){
     double old=A[c][u];
     if(!old)continue;
     double *src=&J[c][size_t(u)*W];
     bool reject=(u+(c?3:1)*i>=S);
     if(reject && c){
       total+=w*old;
       for(int j=u;j<=L-i;++j)mass[j+i]+=w*src[j];
     }
     if(!reject){
       A[1-c][u+i]+=w*old;
       double *dst=&J[1-c][size_t(u+i)*W];
       for(int j=u;j<=L-i;++j)dst[j+i]+=w*src[j];
     }
     A[c][u]+=w*old;
     for(int j=L-i;j>=u;--j)src[j+i]+=w*src[j];
   }
 }
 printf("%d,%d,%d,%.10f",M,start,offset,total);
 double a=0;int j=0;
 for(int h:{50,55,60,65,70,75,80}){
   while(j<=M*h/20)a+=mass[j++];
   printf(",%.9f",a/total);
 }
 puts("");fflush(stdout);
}
int main(){
 puts("grid,first,shift,loss_over_zero,r50,r55,r60,r65,r70,r75,r80");
 for(int M:{40,80,160,320,640}){
   run(M,1,0);run(M,1,1);
   run(M,M/20+1,0);
 }
}
