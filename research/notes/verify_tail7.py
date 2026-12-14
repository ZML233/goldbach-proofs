"""Rational upper certificates for the V7 stage 3 paper estimates."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
W=10**18
def ceildiv(a,b): return (a+b-1)//b
# F_i upper bound at log U/log s = i/100. Upward rounding.
F=[W]*101
for i in range(101,901):
    F.append(ceildiv(sum(F[i-100:i]),i))
assert all(x>=y for x,y in zip(F,F[1:]))
def inflation(i):
    return Q(F[i],W-F[i])

b=Q("0.410000001")
sigma=Q("0.49899")
assert b+Q("0.010")+2*Q("0.0394")<sigma
assert b+Q("0.005")+Q("0.002")+40*Q("0.002")<sigma
assert Q(128,factorial(18))/Q(".002")**2<Q("0.00000001")
assert 2*Q("0.0394")/Q("0.005")==Q("15.76")
basic=10000*inflation(788)
print("short terminal prime coefficient",float(basic))
assert basic<Q("0.000543342")
# 0.001 exponent bins. i is smallest, j <= k the other two.
total=Q(0)
count=0
for i in range(10,25):
    for j in range(185,200):
        for k in range(j,200):
            if i+j+k+3<=410: continue
            u=Q(499-i-j-k-3,2*(i+1))
            assert u>1
            # D*lcm(l,m) <= N^.499 ; use BV at .4995
            weight=Q(200,i*i*j*k*(2 if j==k else 1))
            total+=weight*inflation(int(100*u))
            count+=1
print("eligible cells",count,"triple coefficient",float(total))
assert count==372 and total<Q("0.002142")
assert sum(map(Q,[".00001",".00000001",".0031",".001",".00000001",".0006",".0022",".06458998"]))==Q(".0715")
# Finite independent Bernoulli check of the log-weight recurrence.
def prob(ws,ps,u):
    ans=Q(0)
    for bits in product((0,1),repeat=len(ws)):
        if sum(x*w for x,w in zip(bits,ws))>u:
            term=Q(1)
            for x,p in zip(bits,ps): term*=p if x else 1-p
            ans+=term
    return ans
ws=[3,5,7,9,10]
ps=[Q(1,p-1) for p in (3,5,7,11,13)]
for t in range(36):
    assert t*prob(ws,ps,t)<=sum(w*p*prob(ws,ps,t-w) for w,p in zip(ws,ps))
print("36 discrete probability checks passed")
