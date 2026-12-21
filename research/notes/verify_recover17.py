"""Exact checks of Selberg main term, signed error and prime/composite split."""
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt

def primes(x):
    return [p for p in range(2,x+1) if all(p%d for d in range(2,isqrt(p)+1))]

def run(n,r):
    ps=primes(n)
    fac=lambda d:[p for p in ps if d%p==0]
    phi=lambda d:prod(p-1 for p in fac(d))
    ds=[d for d in range(1,r+1) if gcd(n,d)==1 and prod(fac(d))==d]
    w={d:F(1,prod(p-2 for p in fac(d))) for d in ds}
    Z=sum(w.values())
    lam={d:(-1)**len(fac(d))*phi(d)*sum(w[k] for k in ds if k%d==0)/Z for d in ds}
    assert lam[1]==1 and max(map(abs,lam.values()))<=1
    rows=[n-b*q for b in range(2,15) for q in ps if n<=4*b*q<=3*n]
    H=lambda t:sum(lam[d] for d in ds if t%d==0)**2
    total=sum(map(H,rows))
    error=bill=main=F(0)
    for a in ds:
        for b in ds:
            m=lcm(a,b)
            v=F(len(rows),phi(m))
            rem=sum(t%m==0 for t in rows)-v
            main+=lam[a]*lam[b]*v
            error+=lam[a]*lam[b]*rem
            bill+=abs(rem)
    assert main==len(rows)/Z and total==main+error and abs(error)<=bill
    assert total==sum(t in ps for t in rows)+sum(H(t) for t in rows if t not in ps)
    return (error>0)-(error<0)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    signs=[run(n,r) for n in range(120,200,2) for r in (5,11,19)]
    assert min(signs)==-1 and max(signs)==1
    x=F('.04634')-F('.044787')/F('.249')+F('.14088')+F('.00001')
    assert x<F('.00736699')
    print(len(signs),signs.count(-1),signs.count(1),float(x))
