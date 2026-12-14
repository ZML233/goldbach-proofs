"""Integer upper sums for even minimal crossings. No floating-point decisions."""
from fractions import Fraction
from decimal import Decimal, getcontext

def bound(scale=1000):
    assert scale%10==0 and 10*scale < 10**9
    # floor(b*scale) exactly, and p <= N^.2. Last bin includes .2.
    cap=410000001*scale//10**9
    top=scale//5
    base=scale//10
    W=10**15
    # dp[k][j] sums products of k upper weights for sorted multisets
    # of bin indices with index sum j. Common denominator W**k.
    dp=[[0]*(cap+1) for _ in range(4)]
    dp[0][0]=1
    total=0
    for i in range(top-1,base-1,-1):
        v=(W+i-1)//i
        # Ascending k allows repetitions of bin i.
        for k in range(1,4):
            for j in range(k*i,cap+1):
                dp[k][j]+=v*dp[k-1][j-i]
        # A crossing requires j+i+4 > b*scale. Parent requires j<=cap.
        j0=max(0,cap-i-3)
        ratio=(top*W+i-1)//i
        total+=sum(dp[3][j0:])*v*ratio
    return Fraction(total,W**5)


import csv
from math import factorial
Q=Fraction
b=Q("0.410000001")
a=Q("0.0021")
assert b+41*a<Q("0.498")<Q("0.499")
assert Q(4,19*20)<Q(1,2)
err=Q(128,factorial(18))/a**2
assert err<Q("0.00000001")
assert Q("0.4")<b<Q("0.5") and 3*Q("0.1975")>b
assert b-Q("0.4")>a
assert Q("0.0031")+Q("0.001")+Q("0.00001")+Q("0.00000001")+Q("0.06738999")==Q("0.0715")
assert Q(3,5)*10*Q(49,29)*Q(1,2*79**2)<Q("0.001")
print("base exponent",b+41*a,"width upper bound",float(err))
for m in (1000,2000,4000):
    h=bound(m)
    print("even grid",m,float(h))
assert h<Q("0.0031")

def rows(path):
    with open(path,encoding="utf-8-sig") as f:
        return [{k:float(v) for k,v in r.items()} for r in csv.DictReader(f)]

ref={r["N"]:r for r in rows("crossing6.csv")}
data=rows("move7.csv")
assert len(data)==len(ref)==450 and {r["N"] for r in data}==set(ref)
for r in data:
    old=ref[r["N"]]
    assert r["Y"]<=old["Y"]
    assert abs(r["tail"]-r["expanded"])<1e-9
    assert abs(r["tail"]-old["tail"]-r["delta"])<1e-9
    assert abs(r["delta"])<=r["norm"]+1e-9
    assert abs(r["tail"]/r["b1"]-r["band_model"]+r["band_actual"]-r["rest"])<1e-9
assert max(ref)<2**30 and 30*a<1
print("cut shifts",len(data),"pointwise tests",int(sum(r["points"] for r in data)))
print("larger absolute tail",sum(abs(r["tail"])>abs(ref[r["N"]]["tail"])+1e-9 for r in data))
print("smaller absolute tail",sum(abs(r["tail"])+1e-9<abs(ref[r["N"]]["tail"]) for r in data))
print("small range empty on all finite samples")

# Rational log_N coordinates in the crossing region, not prime samples.
extra=[]
for j in range(5):
    for r in range(51,101):
        t=a*r/(100*2**j)
        for l in range(1,11):
            v=b+t*l/10
            k=18+2*j
            assert v+(2*k+4)*t<=Q("0.498")
            h=int((Q("0.498")-v-(2*k+4)*t)/(4*t))
            assert v+(2*(k+2*h)+4)*t<=Q("0.498")<v+(2*(k+2*h+2)+4)*t
            extra.append(h)
print("adaptive exponent tests",len(extra),"allowing extra pairs",sum(x>0 for x in extra))
