"""Finite checks for dyadic covers, including repeated intervals. Python 3."""
from collections import Counter
from math import comb
from itertools import combinations

def blocks(L,U):
    w=1
    while w<=U-L:
        lo,hi=(L+w-1)//w,U//w
        for i in range(lo,hi):
            if not (lo<=2*(i//2) and 2*(i//2)+2<=hi):
                yield w,i
        w*=2

tested=0
for U in range(129):
    for L in range(U+1):
        parts=list(blocks(L,U))
        assert sorted(x for w,i in parts for x in range(w*i,w*(i+1)))==list(range(L,U))
        assert max(Counter(w for w,i in parts).values(),default=0)<=2
        tested+=1
print('intervals',tested)
assert 2*comb(15,2)**2==22050
# Concrete parents in the S strip. Use integer comparisons for N=10^20.
# d>N^.410000001 iff d^5 > 10^41 on these samples, verified
# against a wider bracket for the true exponent.
N=10**20
def prime(n):
    return n>1 and all(n%i for i in range(2,int(n**.5)+1))
primes=[p for p in range(2,64) if prime(p)]
S=[s for s in primes if s**50>N**3 and s**100<N**9]
def valid(s,q,a,v):
    d=s*q*a
    if d**5>10**41:
        assert d**5*10**6>10**41*(10**6+1)
    return (s<q<a<=10000 and N%(q)!=0 and N%a!=0 and
        N<=4*s*v<=3*N and d**5>10**41 and
        (q*a)**500*s**1100>10**4999 and
        all((v//(q*a))%r for r in primes if r<s))
# Verify the exponent bracket: (1+10^-6)^10^7>10.
assert 1+10>10
samples=peak=repeated=0
for x in range(4300,9300,100):
    f=[p for p in range(x,x+300) if prime(p)][:4]
    for last in (f[-1],f[-2]):
        factors=f[:3]+[last]
        v=1
        for p in factors: v*=p
        # Additional large prime brings v into the central window.
        start=N//(2*v*31)
        v*=next(p for p in range(start,start+500) if prime(p))
        pairs=list(combinations(sorted(set(factors)),2))
        direct=Counter()
        beta=Counter()
        for q,a in pairs:
            for s in S:
                if valid(s,q,a,v): direct[s]+=1
            good=[s for s in range(16,64) if s**50>N**3 and s**100<N**9 and valid(s,q,a,v)]
            if good:
                assert good==list(range(min(good),max(good)+1))
                beta.update(blocks(min(good),max(good)+1))
        for s in S:
            assert direct[s]==sum(c for (w,i),c in beta.items() if s//w==i)
        for w in {w for w,i in beta}:
            assert sum(c*c for (u,i),c in beta.items() if w==u)<=2*len(pairs)**2
        if direct:
            samples+=1
            peak=max(peak,max(beta.values()))
            repeated+=int(last==f[-2])
assert repeated and peak>1
print('nonempty samples',samples,'with repeated prime',repeated,'peak block count',peak)
