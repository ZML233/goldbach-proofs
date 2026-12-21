"""Exact finite tests for the squared sieve and weighted row identities."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def test(n,b):
    ps = [p for p in (2,3,5,7,11) if b%p]
    bad = {p:{x for x in range(p) if (x*(n-b*x))%p==0} for p in ps}
    w = {p:F(len(bad[p]),p-len(bad[p])) for p in ps}
    subsets = [s for k in range(len(ps)+1) for s in combinations(ps,k) if prod(s)<=12]
    G = sum(prod(w[p] for p in s) for s in subsets)
    length = prod(ps)
    total = 0
    for x in range(length):
        t = {p:-1 if x%p in bad[p] else w[p] for p in ps}
        v = sum(prod(t[p] for p in s) for s in subsets)
        if all(t[p]>0 for p in ps):
            assert v==G
        total += v*v
    assert total==length*G

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    for n in (30,44,98,202):
        for b in (1,3,7,13):
            test(n,b)
    h=[F(3,2),F(9,4),F(2)]
    r=[2,-3,5]
    c=F(sum(r),sum(h))
    assert sum((x-c*y)**2/y for x,y in zip(r,h)) == sum(x*x/y for x,y in zip(r,h))-c*c*sum(h)
    print("16 CRT checks and weighted dispersion passed")
