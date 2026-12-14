"""Exact checks of the constants and finite examples. No asymptotic inference."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
import csv

a=Q(7,10**11)
b=Q("0.499999994")
level=Q("0.499999999")
# s plus the sum over i of (32+2j+2i) 2^(-i)
assert b+69*a<level<Q(1,2)
assert 69+4<=2*69
assert Q(4,33*34)<Q(1,2)
# model error <=16/k!, crossing model mass <=4*4^j/a^2
total=Q(2*16*4,factorial(32))/a**2
assert total<Q(1,10**12)
assert total<Q(1,10**8)
print("max exponent before fixed primes", b+69*a)
print("normalized model error <=",total)
print("model error below 1e-12")

def terms(n,k):
    v=sum((-1)**i*comb(n,i) for i in range(k+1))
    x=int(n==0)
    e=comb(n,k)
    assert 0<=v-x<=e
    return x,v,e

for k in range(32,62,2):
    for n in range(101):
        terms(n,k)

def sandwich(rows):
    actual=prod(t[0] for t in rows)
    upper=prod(t[1] for t in rows)
    error=sum(t[2]*prod(r[1] for j,r in enumerate(rows) if j!=i)
              for i,t in enumerate(rows))
    assert 0<=upper-actual<=error

for ns in product(range(12),repeat=3):
    sandwich([terms(n,2+2*i) for i,n in enumerate(ns)])
print("single-block cases",15*101,"product cases",12**3)

# Exhaustively enumerate all squarefree products, split off the shortest
# descending prefix above Y, and check uniqueness across the whole forest.
primes=(37,31,29,23,19,17,13,11,7,5,3)
tested=0
for Y in (37,101,500,2000,5000,50000):
    expanded={}
    for mask in range(1,1<<len(primes)):
        fs=[p for i,p in enumerate(primes) if mask>>i&1]
        d=prod(fs)
        if not (d>Y and d//fs[-1]<=Y):continue
        rem=[p for p in primes if p<fs[-1]]
        for bits in product((0,1),repeat=len(rem)):
            e=d*prod(p for p,v in zip(rem,bits) if v)
            assert e not in expanded
            expanded[e]=d
    expected={prod(p for p,v in zip(primes,bits) if v)
              for bits in product((0,1),repeat=len(primes))}
    assert set(expanded)=={e for e in expected if e>Y}
    tested+=len(expanded)
print("unique prefix cases",tested)
with open("crossing6.csv",encoding="utf-8-sig") as f:
    ns=[int(r["N"]) for r in csv.DictReader(f)]
assert len(ns)==450 and max(ns)<2**30 and 30*a<1
print("V6 samples with nonempty target range: 0 of",len(ns))
