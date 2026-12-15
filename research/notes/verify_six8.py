"""Rational charge certificates and exact finite arithmetic checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb,prod,factorial
from collections import Counter
from sympy import primerange,isprime,integer_nthroot,nextprime

for k in range(7):
    assert 6*comb(max(0,k-1),2)<=3*comb(k,2)+(k==6)*comb(k,2)+6*(k==5)
def grid(low):
    half=extra=Q(0)
    for i in range(low,400):
        for j in range(i,400):
            u=(Q(".4999")-Q(i+j+2,2000))/2
            assert 0<u<Q(low,2000)
            v=Q(1,5)/Q(".5602")/u/(i*j)/(2 if i==j else 1)
            half+=v/2
            if i+j<2000-4*low: extra+=v/6
    print("lower bin",low,"half",float(half),"extra",float(extra),"actual",float(half+extra))
    return half+extra
assert grid(332)<Q(".0469")
assert Q(17,100)**3/6>Q(".0008")
assert Q(".0469")-Q(".0008")+Q(".00358998")==Q(".04968998")
grid(340)
grid(360)
# A conservative floor, even using the limiting distribution level and
# the upper bound 0.57 for exp(-gamma). Lower bin endpoints in the kernel.
assert sum(Q(1,i) for i in range(1,101))>Q("5.187")
assert sum(Q("4.62")**i/factorial(i) for i in range(21))>101
assert sum(Q(".567")**i/factorial(i) for i in range(6))>1/Q(".57")
floor=sum(Q(1,5)/Q(".57")/(Q(".5")-Q(i+j,2000))/((i+1)*(j+1))
          for i in range(320,400) for j in range(320,400))/2
model_cap=Q(5,4)*Q(1,4)**3/6
assert floor-model_cap>Q(".04968998")
print("universal pair template floor after credit",float(floor-model_cap))
def check(N):
    z=int(integer_nthroot(N,5)[0])
    primes=list(primerange(2,z+1))
    band=[p for p in primes if p**500>=N**83 and N%p]
    D=[(prod(t),t[0]) for t in combinations(band,3)]
    lo,hi=(N+3)//4,3*N//4
    mmax=int(integer_nthroot(N**251,500)[0])
    direct=Counter()
    for d,s in D:
        for m in range((lo+d-1)//d,hi//d+1):
            if any(m%p==0 for p in primes if p<s):continue
            if isprime(N-m*d):direct[m*d]+=1
    # Sieve the small cofactor independently and iterate in reverse order.
    allowed=bytearray([1])*(mmax+1)
    for p in primes:
        if p>=band[0]:break
        allowed[::p]=bytes(mmax//p+1)
    ms=[m for m in range(1,mmax+1) if allowed[m]]
    switched=Counter()
    for m in ms:
        for d,s in D:
            n=m*d
            if lo<=n<=hi and all(m%p for p in primes if p<s) and isprime(N-n):
                switched[n]+=1
    assert direct==switched and direct
    counts=Counter()
    for n,hits in direct.items():
        k=sum(n%p==0 for p in band)
        assert hits==comb(k-1,2) and 3<=k<=6
        if k==6:
            assert all((a*b)**125<N**42 for a,b in combinations([p for p in band if n%p==0],2))
        counts[k]+=1
    print(N,"triples",sum(direct.values()),"by multiplicity",dict(sorted(counts.items())))
for N in (10**8,10**9,10**10):check(N)

# SymPy nextprime for six small factors.
# For the central prime use a Mersenne prime with Lucas-Lehmer certificate.

p=2**127-1
r=4
for _ in range(125):r=(r*r-2)%p
assert r==0
x=int(integer_nthroot(p*5//2,6)[0])
ps=[]
for _ in range(6):
    x=int(nextprime(x))
    ps.append(x)
n=prod(ps)
N=n+p
assert N<=4*n<=3*N and all(v**500>=N**83 and v**5<=N and N%v for v in ps)
assert all((a*b)**125<N**42 for a,b in combinations(ps,2))
assert sum(min(t)==ps[0] for t in combinations(ps,3))==10
print("six-factor example",N,ps)
