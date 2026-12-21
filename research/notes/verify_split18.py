"""Finite split tests with artificial radii, including the boundary p=r."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, factorial, comb, prod
from itertools import permutations


def factors(m):
    a = []
    p = 2
    while p*p <= m:
        while m % p == 0:
            a.append(p)
            m //= p
        p += 1
    if m > 1:
        a.append(m)
    return a


def check(N, r, hits):
    assert 3*N < 4*(r+1)**5
    D = [d for d in range(1,r+1) if gcd(N,d)==1 and prod(set(factors(d)))==d]
    u = {d:F(1,prod(p-2 for p in factors(d))) for d in D}
    c = {d:(-1)**len(factors(d))*prod(p-1 for p in factors(d))*
         sum(u[k] for k in D if k%d==0)/sum(u.values()) for d in D}
    total = F(0)
    parts = Counter()
    for m in range((N+3)//4,3*N//4+1):
        n = N-m
        f = factors(m)
        if len(f)<2 or prod(set(f))!=m or gcd(m,N)!=1 or prod(set(factors(n)))!=n:
            continue
        H = sum(c[d] for d in D if m%d==0)**2
        w = n%13-6
        total += w*H
        if f[0]<=r:
            parts['mid'] += w*H
            hits['boundary' if f[0]==r else 'mid'] += 1
        else:
            k = len(f)
            assert k in (2,3,4) and H==1
            parts[k] += w
            hits[k] += 1
            if k==4:
                assert len({(prod(t[:3]),t[3]) for t in permutations(f)})==4
                assert len(set(permutations(f)))==factorial(4)
    assert total==sum(parts.values())


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    hits = Counter()
    for r in (3,5,7):
        for N in range(800,1200,10):
            check(N,r,hits)
    for N in (1807*2, 2003*2, 3001*2, 4001*2):
        check(N,5,hits)
    check(2*13*17*19*23+2,11,hits)
    assert all(hits[k] for k in ('mid','boundary',2,3,4)), hits
    g = F('.249')
    cap = comb(12,3)*(1-4*g)**3/(factorial(4)*factorial(3)*g**4*F('.06')*F('2.8'))
    assert cap < F('.000152')
    assert F('.139478')+F('.000152')==F('.13963')
    print('125 split tests passed', dict(hits))
    print('four-factor coefficient upper bound', cap, float(cap))

