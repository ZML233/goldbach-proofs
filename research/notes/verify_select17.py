"""Exact integer-grid check of canonical rows, including repeated factors."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def counts(xs):
    s=min(xs)
    ps=sorted(set(xs)-{s})
    # Units are 1/1000. Integer h > 410 is equivalent to h > 410.000001.
    O=sum(s+x+y>410 and 22*s+10*(x+y)>4999
          for x,y in combinations(ps,2))
    E=sum(sum(c)<=410<s+sum(c) for c in combinations(ps,3))
    return O,E

def run():
    stats=Counter()
    for s in [61,75,89]:
        grid=[x for x in (90,100,106,107,110,120,121,135,144,155,170,190,200) if x>s]
        for k in range(2,6):
            for xs in combinations_with_replacement(grid,k):
                O,E=counts((s,)+xs)
                if not (O or E):
                    continue
                q=xs[-1]
                b=(s,)+xs[:-1]
                assert q>=107
                pre=counts(b)
                got=pre if q in b else (
                    pre[0]+sum(s+x+q>410 and 22*s+10*(x+q)>4999 for x in set(b)-{s}),
                    pre[1]+sum(x+y+q<=410<s+x+y+q for x,y in combinations(set(b)-{s},2)))
                assert got==(O,E)
                stats['active']+=1
                stats['overlap']+=int(min(O,E)>0)
                stats['repeated maximum']+=int(q in b)
    assert min(stats.values())>0
    print(stats)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    run()
