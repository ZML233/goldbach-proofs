"""Exact finite checks. The small examples do not implement the real E and O."""
from fractions import Fraction as F
from math import comb, isqrt, prod, gcd, lcm
from itertools import combinations, product
from collections import Counter

r = F(265,1000)
a = 1-2*r
# log(a/r) via atanh with geometric remainder
z = (a-r)/(a+r)
upper = 2*(sum(z**(2*j+1)/(2*j+1) for j in range(8))
           + z**17/(17*(1-z*z)))
assert upper < F(574,1000)
# log((1-r-t)/r) >= 2(a-t)/(1-t)
# t(1-t) is increasing on the interval, take right endpoints.
lower = sum(2*(a-t)/(3*t*(1-t)**2*10000)
            for t in (F(i,10000) for i in range(2651,4701)))
assert lower > F(95,1000)
assert F(7712,100000)*upper < F(44787,10**6)
assert F(44787,10**6)*lower > F(42,10000)
print('log upper (millionths, ceiling)', -(-upper*10**6//1))
print('B3 lower (millionths, floor)', lower*10**6//1)
for k in range(10,13):
    for t in (F(6,100),F(9,100)):
        assert comb(k-1,2)*(1-(k+1)*t) <= 84*(F(41,100)-4*t)

# Independent third-stage multiplicity test on squarefree moduli.
primes = [2,3,5,7,11,13,17,19]
for k in range(1,9):
    c = Counter()
    for roles in product(range(4), repeat=k):
        l,d,e = (prod(p for p,s in zip(primes,roles) if s in group)
                 for group in ((0,), (1,3), (2,3)))
        assert gcd(l,d*e)==1 and l*lcm(d,e)==prod(primes[:k])
        c[sum(s==0 for s in roles)] += 1
    assert sum(c.values()) == (2**k)**2
    for j in range(k+1):
        assert c[j] == comb(k,j)*3**(k-j)
print('squarefree assignments checked:',sum(4**i for i in range(1,9)))

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

cases = 0
for N in range(4000,12001,100):
    ps = [p for p in primes+[23,29,31,37,41,43,47] if p**200>N**53]
    central = [q for q in range(N//4,3*N//4+1) if prime(q)]
    for triple in combinations(ps,3):
        m = prod(triple)
        if not N//4 <= m <= 3*N//4:
            continue
        new = [p*next(q for q in range(N//(4*p)+1,3*N//(4*p)+1)
                      if prime(q) and q*q>N) for p in triple]
        old = [m,central[0],central[1]]
        assert all(sum(x%d==0 for x in old)==sum(x%d==0 for x in new)
                   for d in range(1,isqrt(N)+1))
        cases += 1
assert cases>0
print('synthetic central exchanges through sqrt(N):',cases)
