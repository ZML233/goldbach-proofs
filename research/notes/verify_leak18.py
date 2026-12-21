"""Exact marked quadratic forms. Radii are small test inputs, not asymptotics."""
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt
from collections import Counter

def check(N,r):
    ps=[p for p in range(2,r+1) if all(p%i for i in range(2,isqrt(p)+1))]
    fac=lambda a:[p for p in ps if a%p==0]
    D=[d for d in range(1,r+1) if gcd(d,N)==1 and prod(fac(d))==d]
    w={d:F(1,prod(p-2 for p in fac(d))) for d in D}
    Z=sum(w.values())
    c={d:(-1)**len(fac(d))*prod(p-1 for p in fac(d))*sum(w[k] for k in D if k%d==0)/Z for d in D}
    H=lambda t:sum(c[d] for d in D if t%d==0)**2
    marks=[p for p in ps if N%p]
    ts=list(range(N//4,3*N//4+1))
    hits=[sum(t%p==0 for p in marks) for t in ts]
    total=sum(H(t)*k for t,k in zip(ts,hits))
    assert sum(H(t) for t,k in zip(ts,hits) if k)<=total
    multiplicity=Counter()
    count=Counter()
    expected=error=F(0)
    for p in marks:
        main=F(0)
        for d in D:
            for e in D:
                m=lcm(d,e,p)
                multiplicity[m]+=1
                if m not in count:
                    count[m]=sum(t%m==0 for t in ts)
                den=prod(q-1 for q in fac(m))
                main+=c[d]*c[e]/den
                error+=c[d]*c[e]*(count[m]-F(len(ts),den))
        assert main==sum(w[d] for d in D if d%p and p*d>r)/((p-1)*Z**2)
        expected+=len(ts)*main
    assert expected+error==total
    for m,v in multiplicity.items():
        k=len(fac(m))
        assert v<=4*k*3**(k-1)<=12*4**k

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(80,160,2):
        for r in (7,13,21):
            check(n,r)
    assert F('.07712')*F('.001')/F('.249')**2+F('.000001')<F('.001245')
    assert F('.001245')+F('.000005')+F('.13963')==F('.14088')
    print('120 marked-form tests and rational budgets passed')
