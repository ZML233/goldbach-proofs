"""Exact constant checks and a finite ordered-product multiplicity test."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod

d = F("0.075664712") * F(".9989") - F(".03076") * F("1.0011")
# log(5) = 2 atanh(2/3)
a = 2 * sum(F(2, 3)**j / j for j in range(1, 41, 2))
assert d > F(".044787") and a > F("1.6094")
low = F(".044787") * F("1.6094")
assert low - F(".00003") > F(".07205")
assert low - F(".00006") > F(".07202") > F(".04661")
assert F(".000119") + F(".00001") + F(".00723") < F(".00736699")
print("mass floor", d, "semiprime main term >", low)
primes = (5, 7, 11, 13, 17, 19, 23)
for k in range(2, 6):
    counts = {}
    for factors in product(primes, repeat=k):
        m = prod(factors)
        counts[m] = counts.get(m, 0) + 1
    for m, n in counts.items():
        assert 0 < n <= factorial(k)
        assert (n == factorial(k)) == all(m % (p*p) for p in primes)
    print("k", k, "distinct products", len(counts))
