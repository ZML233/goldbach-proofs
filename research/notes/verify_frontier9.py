"""V9.4. Python 3.10+, standard library, assertions enabled."""
from fractions import Fraction as F
from math import prod
from collections import Counter

# Upper rectangular sums. Sorted parent bins with repetition.
M=10000
W=10**18
C=4100
top=M//5
dp=[[0]*(C+1) for _ in range(6)]
dp[0][0]=1
even=odd=F(0)
high_even=F(0)
costs={}
for i in range(top-1,699,-1):
    w=(W+i-1)//i
    for k in range(1,6):
        for j in range(k*i,C+1):
            dp[k][j]+=w*dp[k-1][j-i]
        if k>=3:
            z=F(sum(dp[k][max(k*i,C-i-k):])*w*top,i*W**(k+1))
            if k==4: odd+=z
            elif i<1000: even+=z
            else: high_even+=z
    if i<=800: costs[i]=even+odd*F('3.072')

# Overlap certificate. The smallest four of the five parent candidates
# have sum of upper endpoints <=164 in units 1/400.
from itertools import combinations_with_replacement
from math import factorial
scale=400
weight=[W//(i+1) for i in range(80)]
prefix=[0]
for w in weight: prefix.append(prefix[-1]+w)
totals=Counter(); counts=Counter()
for s,a,b,c,d in combinations_with_replacement(range(28,80),5):
    if a+b+c+d+4>164 or s>=40: continue
    if s+a+b+c+d<=164: continue
    L=max(d+1,165-s-c-d)
    R=min(80,164-c-d-2,320-(s+a+b+c+d+5))
    if R<=L: continue
    bins=(s,a,b,c,d)
    t=prod(weight[i] for i in bins)*(prefix[R]-prefix[L])
    t//=prod(factorial(r) for r in Counter(bins).values())
    totals[s]+=t*scale//(scale-s-a-b-c-d-L)
    counts[s]+=R-L
def saving(i):
    return F(sum(t for s,t in totals.items() if 25*s>=i),W**6)*F('.2')/F('.2499')/F('.57')
for i in range(800,699,-25):
    print(i,sum(t for s,t in counts.items() if 25*s>=i),float(saving(i)),float(costs[i]-saving(i)))

# Triple model lower sum using distinct ordered bins i<j<k.
def model_floor(m):
    top=m//5
    cap=(410000001*m)//10**9
    p=[0]
    for k in range(top): p.append(p[-1]+W//(k+1))
    num=0
    for i in range(m//10,176*m//1000):
        row=0
        for j in range(i+1,top):
            k=max(j+1,cap+1-i-j)
            if k<top: row+=(p[top]-p[k])*(W//(j+1))
        num+=row*(W//(i+1))*top//(i+1)
    return F(num,W**3)
floor=model_floor(10000)
print('triple mass lower',float(floor))
for u in (F('.2499'),F('.5')):
    print('u',float(u),'floor',float(floor*(F('.55')/u/F('.57')-1)))
# L=log(1.4) and log(2) via the positive series -log(1-x)
def log_lower(r):
    x=1-1/r
    return sum(x**k/k for k in range(1,35))
assert 1+log_lower(F('1.4'))>F('.55')*F('2.4')
assert 1+log_lower(F(2))>F('.55')*3
assert F('.4')+F('3.4')*F('.176')<1
budget=F('.04968998')
def triple(i):
    r=F(2000,i)
    l=log_lower(r)
    assert 0<l<r-1<1 and 3*i*10**9>410000001*10000
    return F('3.072')*(r*(1-l+l*l/2)-1)
for i,j in [(1600,800),(1550,775),(1500,750),(1600,725)]:
    high=triple(i)
    joint=costs[j]-saving(j)
    print(i,j,'high',float(high),'joint',float(joint),'room',float(budget-high-joint))
    assert high+joint<budget
assert triple(1500)<F('.015149')
assert costs[750]-saving(750)<F('.032554')
assert budget-F('.015149')-F('.032554')==F('.00198698')
assert counts[30]+counts[31]>0 and saving(750)>F('.000209')
assert floor>F('.05873')
assert F('.05873')*(F('.55')/F('.5')/F('.57')-1)>F('.05460')>budget
assert F('.05873')*(F('.55')/F('.2499')/F('.57')-1)>F('.168')
# gamma >= H_63 - log(64), log(2) upper via geometric tail
g=sum(F(1,k) for k in range(1,64))-6*(log_lower(F(2))+F(1,35*2**34))
assert g>0 and sum(g**k/factorial(k) for k in range(7))*F('.57')>1
print('All rational checks passed')
assert high_even<F('.002912')
def combined(u):
    return (F('.55')*F('.05873')-F('.57')*F('.002912'))/(u*F('.57'))-F('.05873')+F('.002912')
assert combined(F('.5'))>F('.05169')>budget
print('high even upper',float(high_even),'ideal joint floor',float(combined(F('.5'))))
