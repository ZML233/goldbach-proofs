#include <bits/stdc++.h>
using namespace std;
int main(){
 const int M=120000000;
 vector<unsigned short> fac(M+1);
 for(int i=2;i*i<=M;i++)if(!fac[i])for(int j=i*i;j<=M;j+=i)if(!fac[j])fac[j]=i;
 double c=1;
 for(int p=3;p<=M;p+=2)if(!fac[p])c*=1-1./(p-1)/(p-1);
 for(int n:{60000,600000,6000000,60000000,120000000}){
 double theta=c*n/log(n)/log(n); int t=n;
 for(int p=2;p<=t;p++)if(t%p==0){if(p>2)theta*=double(p-1)/(p-2);while(t%p==0)t/=p;}
 int C=0,R=0,B=0,S=0,I=0;
 for(int p=(n+3)/4;p<=3*n/4;p++)if(!fac[p]){
 int m=n-p,q=fac[m];
 if(q && pow(q,5)<=n)continue;
 ++C;bool inner=n<3*p&&3*p<2*n;I+=inner;
 if(!q){++R;continue;}
 bool bad=false;
 for(int j=m;fac[j];j/=fac[j])if(j/fac[j]%fac[j]==0){bad=true;break;}
 if(bad){++B;continue;}
 S+=inner&&!fac[m/q]&&100*log(q)<=21*log(n);
 }
 printf("%d C=%d R=%d bad=%d marked=%d rest=%d ratios %.6f %.6f %.6f %.6f\n",n,C,R,B,S,C-R-B-S,C/theta,S/theta,(C-R-B-S)/theta,(I/10.-S)/theta);
 }}
