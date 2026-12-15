"""Stage 1: rational grid and finite divisor/cofactor cross-checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from collections import Counter
from sympy import primerange, isprime, integer_nthroot

def grid(M):
    bound=Q(0)
    for i in range(18*M//100,M//5):
        for j in range(i,M//5):
            u=(Q("0.499")-Q(i+j+2,M))/2
            assert 0<u<Q(".18")
            bound+=Q(1,5)/Q(".56")/u/(i*j)/(2 if i==j else 1)
    return bound

for M in (1000,2000):
    upper=grid(M)
    print("grid",M,"half coefficient",float(upper/2))
assert upper/2<Q(".01681")
assert Q(".017")+Q(".03168998")==Q(".04868998")
assert Q(".18")*6>1 and Q(".18")*3>Q(".46")
for k in range(6):
    assert 2*comb(max(0,k-1),2)<=comb(k,2)+2*(k==5)

def check(N):
    z=int(integer_nthroot(N,5)[0])
    primes=list(primerange(2,z+1))
    band=[p for p in primes if p**50>=N**9 and N%p]
    D=[(prod(t),t[0]) for t in combinations(band,3)]
    lo,hi=(N+3)//4,3*N//4
    mmax=int(integer_nthroot(N**23,50)[0])
    direct=Counter()
    for d,s in D:
        for m in range((lo+d-1)//d,hi//d+1):
            if any(m%p==0 for p in primes if p<s):continue
            if isprime(N-m*d):direct[m*d]+=1
    # Independently generate admissible cofactors and switch loop order.
    cand=list(primerange(2,mmax+1))
    ms=[p for p in cand if p>z]
    for i,p in enumerate(cand):
        if p*p>mmax:break
        if p**50<N**9:continue
        for j in range(i,len(cand)):
            if p*cand[j]>mmax:break
            ms.append(p*cand[j])
    switched=Counter()
    for m in ms:
        for d,s in D:
            n=m*d
            if lo<=n<=hi and all(m%p for p in primes if p<s) and isprime(N-n):
                switched[n]+=1
    assert direct==switched and direct
    counts=Counter()
    for n,hits in direct.items():
        k=sum(n%p==0 for p in band)
        assert hits==comb(k-1,2) and 3<=k<=5
        if k==5:assert all(4*p*z**4>=N for p in band if n%p==0)
        counts[k]+=1
    print(N,"triples counted",sum(direct.values()),"distinct n by k",dict(sorted(counts.items())))
    return counts[5]

edge=sum(check(n) for n in [10**8,10**9,10**10])
assert edge>0
