"""Run with Python 3.10+ and assertions enabled. Standard library only."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import prod, gcd, exp

b=Q('0.410000001')
assert Q('.57')/Q('.5602')/Q('.2499')<Q('4.072')
# log R = sum x^k/k where x = 1-1/R. The polynomial decreases on (0,1).
for tau in [Q('.16'), Q('.15'), Q('.14'), b/3]:
    R=Q('.2')/tau
    x=1-1/R
    l=sum(x**i/i for i in range(1,35))
    assert 0<l<R-1<1
    mass=R*(1-l+l*l/2)-1
    print(float(tau),"model upper",float(mass),"loss upper",float(mass*Q('3.072')))
    assert mass*Q('3.072')<Q('.0378')
# omega <= .57 on [2,3] by maximizing 1+log(u-1)-.57u.
from math import factorial
assert sum(Q('.57')**i/factorial(i) for i in range(7))>1/Q('.57')
M=2000
cap=int(b*M)
W=10**18
dp=[[0]*(cap+1) for _ in range(6)]
dp[0][0]=1
even=Q(0)
for i in range(399,179,-1):
    v=(W+i-1)//i
    for k in range(1,6):
        for j in range(k*i,cap+1):
            dp[k][j]+=dp[k-1][j-i]*v
    if i<200:
        for k in (3,5):
            even+=Q(sum(dp[k][max(k*i,cap-i-k):])*v*400,i*W**(k+1))
print("even model upper",float(even))
assert even<Q('.0068')
assert sum(map(Q,['.0378','.0068','.0017','.00338998']))==Q('.04968998')

def test(N):
    # Compare direct d,m with v=q*a*m grouped by permissible s intervals.
    P=[p for p in range(2,101) if p**5<=N and all(p%r for r in range(2,p))]
    # At these N the distance from the threshold is checked with integers.
    S=[p for p in P if p**300>N**41 and N%p]
    assert all(p**300*10**7>N**41*(10**7+1) for p in S) and N<10**9
    lo,hi=(N+3)//4,3*N//4
    direct,group=Counter(),Counter()
    for s,q,a in combinations(S,3):
        d=s*q*a
        for m in range((lo+d-1)//d,hi//d+1):
            if all(m%r for r in P if r<s):
                direct[m*d]+=1
    intervals=Counter()
    for q,a in combinations(S[1:],2):
        for m in range(1,hi//(S[0]*q*a)+1):
            v=q*a*m
            least=next((p for p in P if m%p==0),q)
            l=max(2,(lo+v-1)//v)
            h=min(q-1,least,hi//v)
            if l<=h: intervals[v,l,h]+=1
    for (v,l,h),count in intervals.items():
        for s in S:
            if l<=s<=h:group[v*s]+=count
    assert direct==group and direct
    for mod in range(3,101):
        if gcd(mod,N)!=1: continue
        x=sum(c for n,c in direct.items() if (n-N)%mod==0)
        y=sum(c for (v,l,h),c in intervals.items() for s in S if l<=s<=h and s*v%mod==N%mod)
        assert x==y
    print(N,len(group),"distinct",sum(group.values()),"tuples",max(group.values()),"peak")
for n in (10**6,10**7,10**8):
    test(n)
