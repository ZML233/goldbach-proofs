"""An exact lower witness for any uniform cap on the V14 parent multiplicity."""
from itertools import combinations
from math import gcd, isqrt, prod


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


s = 101
pool = [p for p in range(15_000, 15_100) if prime(p)][:5]
v = prod(pool)
n = s * v
N = 2 * n + 2
assert len(pool) == 5 and prime(s) and gcd(s * v, N) == 1
assert N**3 < s**50 and s**100 < N**9
assert N <= 4 * n <= 3 * N
assert all(s < p and p**5 <= N and N**12 < p**100 for p in pool)
assert 410000001 * 1000 < 411 * 1000000000
for a, b in combinations(pool, 2):
    # The stronger exponent 0.411 avoids evaluating the floor with floats.
    assert (s * a * b)**1000 > N**411
    assert N**4999 < s**22000 * (a * b)**10000
    assert v // (a * b) == prod(p for p in pool if p not in (a, b))
print(f"N={N}, n={n}, s={s}, pool={pool}, multiplicity=10")

# All perfect matchings of six labelled vertices. Each missing edge blocks
# three matchings. An eligible graph has to block every matching.
edges = list(combinations(range(6), 2))
matchings = [m for m in combinations(edges, 3) if len(set().union(*m)) == 6]
assert len(matchings) == 15
assert all(sum(e in m for m in matchings) == 3 for e in edges)
assert 3 * 41 > 100 + 2 * 9
assert all(any(set(m) <= set(g) for m in matchings) for g in combinations(edges, 11))
print("All 1365 graphs with 11 edges contain a perfect matching.")
