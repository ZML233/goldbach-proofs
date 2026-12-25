"""Same-row information loss, using exact powers and trial division."""
from math import isqrt, gcd


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def check():
    N, r, u, v = 9286594398, 210031, 80207, 80209
    b = 5*11*13*r
    assert all(map(prime, [5, 11, 13, r, u, v]))
    assert N % 2 == 0 and N**3 < 5**50 and 5**100 < N**9
    assert gcd(b,N) == 1 and r**5>N
    grid = [q for q in range(14,3*N//(4*b)+1)
            if prime(q) and N <= 4*b*q and q**5 <= N and (5*11*13*q)**1000 > N**411]
    old, new = {}, {}
    for q in grid:
        # Sufficient strict margins around beta = 0.410000001.
        assert (11*13*q)**100 <= N**41 < (5*11*13*q)**100
        assert (5*11*13*q)**1000 > N**411
        assert (5*13*q)**100 < N**41 and gcd(q,N)==1
        old[q] = 1
        new[q] = 1 + (q==19) - (q==37)
    assert N-b*19 == u*v and u**100>N**49
    assert prime(N-b*37) and (N-b*37)**100>N**49
    Q = isqrt(N)
    while Q**100 > N**49:
        Q -= 1
    for d in range(1,Q+1):
        assert sum(old[q]-new[q] for q in grid if (N-b*q)%d==0)==0
    assert sum(old[q]-new[q] for q in grid if prime(N-b*q))==1
    assert sum(new.values())==sum(old.values())
    print('N, b, Q:', N,b,Q)
    print('prime grid:',grid)
    print('old, new:',list(old.values()),list(new.values()))
    print('prime count loss: 1; weighted loss: log(%d)'%(N-b*37))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()

