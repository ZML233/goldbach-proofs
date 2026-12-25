"""Rational budgets and finite signed partition checks. No asymptotic tests."""
from fractions import Fraction as F
from math import isqrt

g, eta, theta = map(F, (".249", ".0001", ".49999999"))
small = eta * F(".07712") / g**2
edge = 220 * (1-2*theta) / (theta * F(".06") * F("2.8"))
assert small < F(".000125") and edge < F(".000053")
assert F(".00736699")-F(".000119")-F(".000187") > F(".00706")
print("small, edge upper constants", small, edge)
# Integer cutoffs illustrate all bins, including equality and squares.
checked = 0
for N in range(400, 1200, 2):
    a, r, t = 3, 5, isqrt(N//3)
    sums = [F(0)] * 5
    total = F(0)
    for m in range((N+3)//4, 3*N//4+1):
        p = next((j for j in range(2, isqrt(m)+1) if m % j == 0), m)
        # Synthetic squared divisor sum with lambda_1 = 1
        h = (1 + sum((F((-1)**j, j) for j in range(2, r+1) if m%j == 0), F(0)))**2
        w = (N-m)%11 - 5
        total += w*h
        if p > r:
            assert h == 1
        if p != m and p > t:
            assert p**3 > m
        i = 0 if p == m else 1 if p < a else 2 if p <= r else 3 if p <= t else 4
        sums[i] += w*h
        checked += 1
    assert total == sum(sums)
print("signed partition cases", checked)
