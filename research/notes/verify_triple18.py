"""Exact coefficient enclosure and finite marked sieve identities."""
from fractions import Fraction as F
from math import gcd, prod, lcm
from itertools import combinations_with_replacement


def log_interval(x, n=36):
    y=(x-1)/(x+1)
    v=2*sum(y**(2*j+1)/(2*j+1) for j in range(n))
    tail=2*abs(y)**(2*n+1)/((2*n+1)*(1-y*y))
    return v-tail,v+tail


def rates():
    a,g,H=map(F,('.405','.249','.5'))
    x,y=log_interval(a/g),log_interval((H-a)/(H-g))
    J=[4*(a*u+(H-a)*v) for u,v in zip(x,y)]
    assert F('.41882445')<J[0]<J[1]<F('.41882446')
    assert F('5.83204')<4*(x[0]-y[1])<4*(x[1]-y[0])<F('5.83205')
    assert J[1]/(3*a-1)*F('1.000001')<F('1.94803')
    assert F('.41882445')-F('1.948')*(3*a-1)-F('.012')**2/64>0
    d=F('1.0011')*F('.077029430')-F('.9989')*F('.03069')
    assert d*F('1.94803')+F('.0000005')<F('.090502')
    assert F('.090502')+F('.048976')==F('.139478')
    print('continuous rate ~',float(J[0]/(3*a-1)), 'paired cost ceiling',float(d*F('1.94803')))


def marked(N,r):
    # Toy radii. Test large marks outside the Selberg support.
    primes=[2,3,5,7,11,13,17,19,23,29,31]
    factors=lambda d:[p for p in primes if d%p==0]
    phi=lambda d:prod(p-1 for p in factors(d))
    D=[d for d in range(1,r+1) if gcd(N,d)==1 and prod(factors(d))==d]
    w={d:F(1,prod(p-2 for p in factors(d))) for d in D}
    Z=sum(w.values())
    c={d:(-1)**len(factors(d))*phi(d)*sum(w[k] for k in D if k%d==0)/Z for d in D}
    I=range(N//4,3*N//4+1)
    for p in primes:
        if p<=r or N%p==0:
            continue
        total=sum(sum(c[d] for d in D if m%d==0)**2 for m in I if m%p==0)
        main=rem=F(0)
        for d in D:
            for e in D:
                t=lcm(d,e,p)
                assert t==p*lcm(d,e)
                v=F(len(I),phi(t))
                main+=c[d]*c[e]*v
                rem+=c[d]*c[e]*(sum(m%t==0 for m in I)-v)
        assert main==len(I)/((p-1)*Z) and total==main+rem


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rates()
    count=0
    for t in combinations_with_replacement(range(25,51),3):
        if sum(t)<=100:
            assert sum(max(405-10*x,0) for x in t)>=215
            count+=1
    for N in range(100,180,2):
        for r in (5,9,13):
            marked(N,r)
    print(count,'triples and 120 marked-form tests passed')
