"""V9.3. Python 3.10+, standard library, assertions enabled."""
from fractions import Fraction as F
from math import prod, comb
from itertools import combinations
from collections import Counter, defaultdict

# Upper rectangular sums. Sorted parent bins with repetition.
M=10000
W=10**18
C=4100
top=M//5
dp=[[0]*(C+1) for _ in range(6)]
dp[0][0]=1
even=odd=F(0)
for i in range(top-1,799,-1):
    w=(W+i-1)//i
    for k in range(1,6):
        for j in range(k*i,C+1):
            dp[k][j]+=w*dp[k-1][j-i]
        if k>=3:
            z=F(sum(dp[k][max(k*i,C-i-k):])*w*top,i*W**(k+1))
            if k==4: odd+=z
            elif i<1000: even+=z
print('even [0.08,0.10)',float(even),'odd deep >=0.08',float(odd),'odd cost',float(odd*F('3.072')))
# Six distinct small primes and a final prime. Units 1/1000.
box=[(80,85),(85,90),(90,95),(95,100),(100,110),(140,190)]
lo,hi=zip(*box)
for ix in [(1,2,3,4),(3,4,5)]:
    assert sum(hi[j] for j in ix)<=410
    assert lo[0]+sum(lo[j] for j in ix)>410
assert sum(hi)<800
saving=F(20,100)/F('.2499')/F('.57')*F(1000,1000-sum(lo))*prod(F(h-l,h) for l,h in box)
print('overlap saving lower',float(saving))
# Disjoint sorted boxes, last prime bin summed by prefix sums.
from itertools import combinations_with_replacement
from math import factorial
scale=400
weight=[W//(i+1) for i in range(80)]
prefix=[0]
for w in weight: prefix.append(prefix[-1]+w)
total=count=0
for s,a,b,c,d in combinations_with_replacement(range(32,65),5):
    if a+b+c+d+4>164 or s>=40: continue
    if s+a+b+c+d<=164: continue
    L=max(d+1,165-s-c-d)
    R=min(80,164-c-d-2,320-(s+a+b+c+d+5))
    if R<=L: continue
    bins=(s,a,b,c,d)
    t=prod(weight[i] for i in bins)*(prefix[R]-prefix[L])
    t//=prod(factorial(r) for r in Counter(bins).values())
    total+=t*scale//(scale-s-a-b-c-d-L)
    count+=R-L
grid=F(total,W**6)*F('.2')/F('.2499')/F('.57')
print('boxes',count,'grid saving',float(grid),'net',float(even+odd*F('3.072')-grid))
assert grid>F('.000076')
assert even+odd*F('3.072')-grid<F('.020725')
assert F('.00674')+F('.020725')+F('.02222498')==F('.04968998')

# Independently compare direct divisibility with an interval sweep at fixed v.
from math import isqrt
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def nextp(n):
    while not prime(n): n+=1
    return n
N=10**30
X=1995262452798
# Enclose 10^12.30000003 using a wider interval. No tested product may fall inside.
low,high=1995262000000,1995263000000
assert low**10<10**123 and high**10*10**6>10**123*1000001
# 10^(.0000003)<1.000001 by Bernoulli applied in blocks
assert sum(comb(10**7,j)*F(1,10**6)**j for j in range(7))>1000
assert low<X<high
S=[s for s in range(2,1000) if s**5>=10**12 and prime(s)]
mixed=0
for start in [(360,540,750,1150,22000),(310,350,520,920,26000),(300,300,610,1100,32000)]:
    f=list(map(nextp,start))
    m=nextp(N//(2*257*prod(f)))
    assert m>10**6
    v=m*prod(f)
    events=defaultdict(lambda:[0,0])
    for k in (3,4,5):
        for H in combinations(sorted(set(f)),k):
            h=prod(H)
            assert h<low or h>high
            if h>X: continue
            l=max(X//h+1,(N+4*v-1)//(4*v))
            r=min(min(H)-1,min(f),3*N//(4*v))
            if l<=r:
                events[l][k%2]+=1
                events[r+1][k%2]-=1
    o=e=0
    for s in sorted(set(S)|set(events)):
        x,y=events[s]
        o+=x
        e+=y
        if s not in S: continue
        cnt=[0,0]
        if N<=4*s*v<=3*N and s<=min(f):
            for k in (4,5,6):
                for D in combinations(sorted(set(f+[s])),k):
                    d=prod(D)
                    assert all(u<low or u>high for u in (d,d//min(D)))
                    if min(D)==s and d//s<=X<d: cnt[k%2]+=1
        assert [o,e]==[cnt[1],cnt[0]]
        mixed+=min(o,e)
        assert max(o-e,0)==o-min(o,e)
    assert o==e==0
assert mixed>0
print('fixed v tests',3*len(S),'overlap multiplicity',mixed)
