"""Numerical check of moving prime intervals on signed synthetic rows."""
from cmath import exp
from math import pi, isqrt

def e(x):
    return exp(2j*pi*x)

def trial(A, alpha):
    M = 2*A+1
    primes = [p for p in range(A+1,M) if all(p%d for d in range(2,isqrt(p)+1))]
    rows = [(b,j,(-1)**j) for b in range(1,19) for j in range(4)]
    def interval(b,j):
        l,r = (b*j+3)%M,(2*b+j)%M
        return range(l,r+1)
    def base(p,b):
        return e(alpha*p*b) if 2*A < p*b <= 19*A else 0j
    direct = sum(sign*base(p,b) for b,j,sign in rows for p in primes if p in interval(b,j))
    total = 0j
    for k in range(M):
        scale = 1/max(1,min(k,M-k))
        v = [0j]*19
        for b,j,sign in rows:
            coeff = sum(e(-k*t/M) for t in interval(b,j))/M
            assert abs(coeff) <= scale+1e-10
            v[b] += sign*coeff/(4*scale)
        assert max(map(abs,v)) <= 1+1e-10
        total += 4*scale*sum(e(k*p/M)*v[b]*base(p,b) for p in primes for b in range(1,19))
    assert abs(total-direct)<1e-9
    return abs(total-direct)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(max(trial(a,t) for a in (4,8,16,32) for t in (0,0.125,0.392181)))
