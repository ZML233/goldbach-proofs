"""Exact exponent-grid regression. Distinct coordinates model distinct primes."""
from itertools import combinations
from random import Random
from collections import Counter

L = 10**9
B = 410000001
T = 200000000


def weights(row,u):
    factors = sorted(set(row + [u]))
    s = factors[0]
    small = [x for x in factors if x<=T]
    if not 60000000<s<90000000 or not small or u != max(small) or u<=s:
        return (0,0)
    parents = small[1:]
    odd = sum(x>120000000 and s+x+y>B and 11*s+5*(x+y)>2499500000
              for x,y in combinations(parents,2))
    even = sum(x+y+z<=B<s+x+y+z for x,y,z in combinations(parents,3))
    return odd,even


def cuts(row):
    s=min(row)
    yield from row
    yield from (60000000,90000000,120000000,T)
    for x in row:
        yield B-s-x
        yield (2499500000-11*s-5*x)//5
    for x,y in combinations(row,2):
        yield B-x-y
        yield B-s-x-y


def check(row,width,c):
    a=L-sum(row)
    lo,hi=a-width,a
    if lo<=0:
        return
    pts={lo,hi}
    for t in cuts(row):
        pts.update(v for v in (t-1,t,t+1) if lo<=v<=hi)
    vals=[weights(row,v) for v in sorted(pts)]
    assert all(v==vals[0] for v in vals) or any(lo<=t<=hi for t in cuts(row))
    z=[x-y for x,y in vals]
    c['tested']+=1
    c['changes']+=len(set(vals))>1
    c['sign changes']+=min(z)<0<max(z)
    if not any(lo<=t<=hi for t in cuts(row)):
        assert sum(map(abs,z))==abs(sum(z))
        c['flat active']+=vals[0]!=(0,0)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    r=Random(20261224)
    c=Counter()
    for _ in range(25000):
        row=[r.randrange(60000001,90000000)]
        row.extend(r.randrange(91000000,200000001) for _ in range(r.randrange(1,5)))
        row.append(L-sum(row)-r.randrange(110000000,205000001))
        if row[-1]>row[0]:
            check(row,5000000,c)
    assert c['flat active'] and c['changes']
    print(dict(c))
