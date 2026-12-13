// g++ -std=c++17 -O3 check_v3.cpp -o check_v3

#include <cmath>
#include <cstdio>
#include <vector>
int main(){
    const int M=120000000;
    std::vector<unsigned short> f(M+1);
    for(int p=2;p*p<=M;++p) if(!f[p])
        for(int j=p*p;j<=M;j+=p) if(!f[j]) f[j]=p;
    puts("N,C5,R,bad,inner,outer,P2,near49,far49,P3,P4,excess,excess_over_theta,R_over_theta");
    // Exact floor roots checked with integer powers: v^b <= n^a < (v+1)^b.
    // Columns n, n^(1/5), n^(21/100), n^(49/100).
    const int inputs[][4]={
        {60000,9,10,219},
        {600000,14,16,678},
        {6000000,22,26,2095},
        {60000000,35,42,6475},
        {120000000,41,49,9094}
    };
    for(auto const& [n,z,t,w]:inputs){
        int E=0,C=0,R=0,B=0,S=0,O=0,H=0,P[5]={};
        for(int p=(n+3)/4;p<=3*n/4;++p) if(!f[p]){
            int m=n-p,q=f[m];
            if(q && q<=z)continue;
            ++C;
            if(!q){++R;continue;}
            bool bad=false;
            int k=1;
            for(int j=m;f[j];j/=f[j]){
                ++k;
                if((j/f[j])%f[j]==0){bad=true;break;}
            }
            if(bad){++B;continue;}
            if(k<2||k>4) return 1;
            if(k==2 && n<3*p && 3*p<2*n && q<=t){++S;continue;}
            if(k==2 && q<=t){++O;continue;}
            int r=m/q;
            while(f[r]) { ++E; r/=f[r]; }
            ++P[k];
            if(k==2 && m/q-q<=w)++H;
        }
        if(C!=R+B+S+O+P[2]+P[3]+P[4]) return 2;
        if(E!=P[3]+2*P[4])return 3;
        double theta=.6601618158468696*n/(log(n)*log(n));
        for(int j=n;j>1;){
            int d=f[j]?f[j]:j;
            if(d>2)theta*=double(d-1)/(d-2);
            while(j%d==0)j/=d;
        }
        printf("%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%.6f,%.6f\n",n,C,R,B,S,O,P[2],H,P[2]-H,P[3],P[4],E,E/theta,R/theta);
    }
}
