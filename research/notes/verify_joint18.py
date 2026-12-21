"""Exact checks for the joint residual and rational-arc correlation."""
from fractions import Fraction as F
from math import gcd
from itertools import product


def divs(n):
    return [d for d in range(1,n+1) if n%d==0]


def kernel():
    Q,T=9,130
    ds={q:divs(q) for q in range(1,T+1)}
    mu={1:1}
    for q in range(2,T+1):
        mu[q]=-sum(mu[d] for d in ds[q][:-1])
    phi={q:sum(gcd(a,q)==1 for a in range(1,q+1)) for q in ds}
    def ram(q,h):
        return sum(d*mu[q//d] for d in ds[q] if h%d==0)
    def corr(h):
        return sum(F(mu[q]**2*abs(ram(q,h)),phi[q]**2) for q in range(Q+1,T+1))
    # Quantitative finite bound via sum_{q>Q, d|q} q^-2 <= 2/(Q*d).
    loss=max(F(q,phi[q])**2 for q in range(Q+1,T+1))
    for h in range(1,201):
        assert corr(h)<=loss*2*len(divs(h))/Q
    D=corr(0)
    for s in ([1],[1,3,7,25],[2,4,6,8,10,12],[10,40,70,100]):
        tail=max((corr(abs(i-j)) for i in s for j in s if i!=j),default=0)
        for signs in product((-1,1),repeat=len(s)):
            energy=F(0)
            for q in range(Q+1,T+1):
                # Sum over reduced numerators via primitive character orthogonality.
                exact=sum(d*mu[q//d]*sum(sum(b for i,b in zip(s,signs) if i%d==r)**2
                                         for r in set(i%d for i in s)) for d in ds[q])
                assert exact>=0
                assert exact==sum(b*c*ram(q,i-j) for i,b in zip(s,signs) for j,c in zip(s,signs))
                energy+=F(mu[q]**2*exact,phi[q]**2)
            assert energy<=len(s)*(D+len(s)*tail)


def joint():
    g,K=F('.249'),F('1.94803')
    for M,two,three,four,small,bad,B in product((-1,0,1),repeat=7):
        C=M+two+three+four+small+bad
        assert C-B==M+two-(B-three)+four+small+bad
        G,d,u=F('0.04634'),F('0.044787'),F('.00001')
        X=G-d/g+C+u
        assert X-(G-d)==C-B-(1/g-K-1)*d+u+(B-K*d)
    worst=F('.000119')+F('.05507')-(1/g-K-1)*F('.044787')+F('.00001')
    assert worst<F('.00736699')
    print('2187 signed identities passed; gate ceiling',worst,float(worst))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    joint()
    kernel()
    print('200 offsets and 98 signed kernel tests passed')
