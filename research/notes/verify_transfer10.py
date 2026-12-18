"""Python 3.10+, integer outward rounding. Run with assertions enabled."""
from fractions import Fraction as Q

W=10**20
def up(a,b):
    return (a+b-1)//b

# Dickman upper grid from x rho(x) = integral over [x-1,x].
M=1000
rho=[W]*(M+1)
window=M*W
for i in range(M+1,10*M+1):
    rho.append(up(window,i))
    window+=rho[i]-rho[i-M]
assert all(x>=y for x,y in zip(rho,rho[1:]))
def excess(i,absolute=False):
    # i/M is a lower bound for log(level)/log(s)
    assert i>=M
    if i<=3*M and not absolute:
        return up(20000*M*W,5602*i)-W
    assert i>=2*M
    i=min(i,10*M)
    return up(20000*M*rho[i-M],5602*i)

# m is the exponent scale. For t beyond alpha, keep only u>=theta.
def profile(m,limit):
    top=m//5
    cap=41*m//100
    bv=4999*m//10000
    # h=j+k, 1/(jk)=(1/j+1/k)/h
    pref=[0]
    for j in range(1,top):
        pref.append(pref[-1]+up(W,j))
    def pair(h):
        return up(pref[top-1]-pref[h-top],h)
    pairs=[0]*top+[pair(h) for h in range(top,2*top-1)]
    for i in range(m//100,limit):
        for h in range(cap-i-2,2*top-1):
            assert h-top+1>i
            u=(bv-i-h-3)*M//(i+1)
            yield i,h,u,up(top*pairs[h],i*i)
def cost(u):
    if u<=1000:
        return up(20000*M*W,5602*u)-W
    if u>3000:
        return min(excess(u),excess(3000))
    return excess(u)

# 0.06<t<0.09, u<1.2. v=t+log_N(q*a). Model column
# weight (K/u-1) M_d at y=(N^0.4999/d)^(1/K).
def bounds(m):
    bv=m*4999//10000
    cap=m*41//100
    top=m//5
    p=[0]
    for j in range(1,top+1):
        p.append(p[-1]+W//j)
    lo=hi=lo_inv=hi_inv=loss=0
    for i,h,_,mass in profile(m,9*m//100):
        if i<6*m//100: continue
        a=bv-i-h-3
        b=bv-i-h
        if 5*a>=6*(i+1): continue
        assert a>0
        hi+=mass
        hi_inv+=up(mass*(i+1),a)
        loss+=up(mass*min(3072*W//1000,up(20000*W*(i+1),5602*a)-W),W)
        if i+h>cap and 5*b<6*i:
            l=top*((p[top]-p[h-top+1])//(h+2))//((i+1)**2)
            lo+=l
            lo_inv+=l*i//b
    print(m,'M',lo/W,hi/W,'M/u',lo_inv/W,hi_inv/W,'hybrid loss',loss/W)
    for k in (6,8,10):
        err=up(k*hi_inv*excess(k*M),W)
        child_lo=k*lo_inv-hi
        child_hi=k*hi_inv-lo
        print(k,'child',child_lo/W,child_hi/W,'error',err/W,
              'proved ratio',1-(loss+err)/child_lo,
              'sufficient if full plan B allowance',1-(.00102799*W-err)/child_hi)
        yield tuple(Q(x,W) for x in (child_lo,child_hi,err,loss))
for n in (10000,20000):
    rows=list(bounds(n))
low,high,error,loss=rows[1]
assert low>Q('.27320') and high<Q('.27644')
assert error<Q('.000000122') and loss<Q('.084956')
assert Q('.084956')+Q('.000000122')<Q('.311')*Q('.27320')
assert Q('.0037')*Q('.27644')+Q('.000000122')<Q('.00102799')
assert Q('.00102799')-Q('.000000122')==Q('.001027868')

# Exact finite Buchstab test with variable cutoffs and rational weights.
# This tests the algebra only, not asymptotic exponent sizes.
from itertools import combinations
from math import prod
from collections import Counter
X=350
primes=[3,5,7,11,13,17,19,23]
N=100000
active=[p for p in primes if N%p]
hits=Counter()
def mass(d,y):
    return Q(N//2,prod(p-1 for p in active if d%p==0))*prod(
        Q(p-2,p-1) for p in active if p<y)
def count(d,y):
    return sum((n%13)+1 for n in range(((N//4+d-1)//d)*d,3*N//4+1,d)
               if all(n%p for p in active if p<y))
tested=nonempty=0
for s,q,a in combinations(active,3):
    d=s*q*a
    if not q*a<=X<d: continue
    for y in range(2,s+1):
        children=[r for r in active if y<=r<s]
        for f in (mass,count):
            assert f(d,y)-f(d,s)==sum(f(d*r,r) for r in children)
        for r in children:
            assert (d*r)//r>X
            hits[d*r]+=1
        tested+=1
        nonempty+=bool(children)
assert nonempty and tested>nonempty
print('finite identities',tested,'nonempty child sets',nonempty,'distinct children',len(hits))
print('all checks passed')
