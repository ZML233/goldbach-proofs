"""Finite information-loss test. Weights are synthetic, not O,E of V15."""
from math import isqrt, gcd
from itertools import count


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def check(N):
    Q = int(N**.49)
    assert Q**100 <= N**49 < (Q+1)**100
    p = next(i for i in count(Q+1) if prime(i))
    q = next(i for i in count(p+1) if prime(i))
    u = next(i for i in count(p*q+2, 2) if prime(i))
    assert N <= 4*p*q < 4*u <= 3*N
    assert gcd(N, p*q*u) == 1 and not prime(p*q)
    # Coordinates indexed by complementary integers m. Include unchanged
    # coordinates with nonzero small-divisor observations.
    ms = [u, p*q, N//2+1, N//2+3]
    O = [1, 0, 3, 0]
    E = [4, 1, 1, 2]
    new = [1, 4, 1, 2]
    assert [min(x,y) for x,y in zip(O,E)] == [min(x,y) for x,y in zip(O,new)]
    assert sum(t*t for t in E)==sum(t*t for t in new)
    for d in range(1,Q+1):
        assert sum((x-y) for x,y,m in zip(E,new,ms) if m%d==0)==0
    assert sum(x-y for x,y,m in zip(E,new,ms) if prime(m))==3
    return Q


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(sum(check(10**10*2**i) for i in range(4)), 'target divisor comparisons passed in four synthetic cases')
