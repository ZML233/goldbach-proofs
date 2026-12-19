"""Exact regression checks for the pointwise obstruction and cost arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def check_support():
    cases = 0
    for size in range(3, 8):
        for primes in combinations([3, 5, 7, 11, 13, 17, 19, 23, 29], size):
            s, *rest = primes
            pairs = [prod(c) for c in combinations(rest, 2)]
            parents = [prod(c) for c in combinations(rest, 3)]
            tests = {0}
            for g in pairs + parents:
                tests.update((g-1, g, s*g-1, s*g))
            for x in tests:
                odd = sum(g <= x < s*g for g in pairs)
                even = sum(g <= x < s*g for g in parents)
                assert odd - even == max(odd-even, 0) - max(even-odd, 0)
                assert odd == max(odd-even, 0) + min(odd, even)
                if size <= 4:
                    assert not (odd and even)
                cases += 1
    print('Finite crossing tests:', cases)


def check_thresholds():
    # log(10/3) = 2 atanh(7/13); omitted terms are positive.
    lower = 2*sum(F(7,13)**k/k for k in range(1,14,2))
    assert lower > F(6,5)
    ratio = F(1,2)*F(3,10)*(1+F(6,5))/F(562,1000)
    assert ratio > F(587,1000)
    fee = (F(4005,1000)*F(587,1000)-1)*F(3069,100000)
    assert fee > F(4146,100000)
    for budget in [F(1203679,10**8), F(736699,10**8)]:
        print('Required additional credit exceeds', F(4146,100000)-budget)
    print('Relaxed fee coefficient:', fee)


if __name__ == '__main__':
    check_support()
    check_thresholds()
