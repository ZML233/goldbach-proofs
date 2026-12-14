"""Integer upper sums for even minimal crossings. No floating-point decisions."""
from fractions import Fraction
from decimal import Decimal, getcontext

def bound(scale=1000):
    assert scale%10==0 and 10*scale < 10**9
    # floor(b*scale) exactly, and p <= N^.2. Last bin includes .2.
    cap=499999994*scale//10**9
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

if __name__=="__main__":
    getcontext().prec=22
    for scale in (1000,2000,4000):
        h=bound(scale)
        print(scale, Decimal(h.numerator)/Decimal(h.denominator))
    assert h<Fraction(13,1000)
    print("certified upper sum < 0.013 at scale 4000")

    assert h<Fraction(12,1000)
    # Largest-s triples. log(80/79) < 1/79.
    upper=Fraction(3,5)*10*Fraction(49,29)*Fraction(1,2*79**2)
    assert upper<Fraction(1,1000)
    assert all(5*((k-1)*(k-2)//2)<=3*(k*(k-1)//2) for k in range(1,6))
    assert 6*Fraction("0.1975")>1
    assert Fraction("0.4")+2*Fraction("0.049")<Fraction("0.499")
    print("even < 0.012 and large-s triple coefficient <=",upper,"< 0.001")
