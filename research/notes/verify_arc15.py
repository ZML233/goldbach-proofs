"""Exact tests for the divisor kernel, including non-unit target residues."""
from fractions import Fraction as F
from math import gcd, prod

def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%i for i in range(2,p))]

def verify(limit=180):
    checked = 0
    for q in range(1,limit+1):
        primes = factors(q)
        if prod(primes) != q:
            continue
        ds = [d for d in range(1,q+1) if q%d==0]
        mu = {d:(-1)**len(factors(d)) for d in ds}
        phi = {d:prod(p-1 for p in factors(d)) for d in ds}
        def ram(m):
            return prod(p-1 if m%p==0 else -1 for p in primes)
        units = [i for i in range(1,q+1) if gcd(i,q)==1]
        weights = {i:(i*i+3*i+7)%17 for i in units}
        W = sum(weights.values())
        for N in range(q):
            mass = {d:sum(w for i,w in weights.items() if (N-i)%d==0) for d in ds}
            r = {d:F(int(gcd(N,d)==1),phi[d]) for d in ds}
            actual = sum(w*ram(N-i) for i,w in weights.items())
            assert actual == sum(d*mu[q//d]*mass[d] for d in ds)
            main = F(mu[q]*ram(N),phi[q])
            assert main == sum(d*mu[q//d]*r[d] for d in ds)
            assert sum(ram(N-i) for i in units) == phi[q]*main
            err = max(abs(mass[d]-r[d]*W) for d in ds)
            assert abs(actual-W*main) <= len(ds)*q*err
            checked += 1
    print(checked, "squarefree modulus/residue tests passed")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify()
