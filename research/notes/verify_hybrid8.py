"""Rational checks for the hybrid sieve. Run with assertions enabled."""
from fractions import Fraction as Q
from math import factorial
W=10**20
def up(x):
    return -(-x.numerator//x.denominator)
def price(t,u):
    assert u>=t>0
    w=u*u-(u-t)**3/(3*t)
    assert w>0
    return Q(".4")/Q(".5602")/w

def triples():
    v=0
    for i in range(199,149,-1):
        for j in range(i,200):
            for k in range(j,200):
                den=i*j*k*(6 if i==k else 2 if i==j or j==k else 1)
                v+=up(W*price(Q(i,1000),Q(996-i-j-k,2000))/den)
        if i in (160,150):
            model=sum(Q(200-i,200)**r/r for r in range(1,7))**3/6
            print("triple",i,float(Q(v,W)),float(model),float(Q(v,W)-model))
            if i==160:assert Q(v,W)<Q(".0257") and model>Q(".0018")

def deep(M):
    b=Q(".410000001")
    cap=int(b*M)
    assert M%1000==0
    top=M//5
    dp=[[0]*(cap+1) for _ in range(6)]
    dp[0][0]=1
    five=0
    even={3:0,5:0}
    for i in range(top-1,8*M//100-1,-1):
        weight=up(Q(W,i))
        for k in range(1,6):
            for j in range(k*i,cap+1):
                dp[k][j]+=dp[k-1][j-i]*weight
        for j in range(max(4*i,cap-i-4),cap+1):
            u=(Q(".999")-Q(i+j+5,M))/2
            five+=dp[4][j]*weight*up(W*price(Q(i,M),u))
        if i<M//10:
            for k in even:
                even[k]+=sum(dp[k][max(k*i,cap-i-k):])*weight*up(Q(top*W,i))
    f=Q(five,W**6)
    e=sum(Q(v,W**(k+2)) for k,v in even.items())
    print("grid",M,"five",float(f),"even",float(e))
    return f,e
triples()
deep(1000)
f,e=deep(2000)
assert f<Q(".0017") and e<Q(".0214")
assert 6*Q(".08")>Q(".410000001")
assert Q(".4")<Q(".410000001")<3*Q(".14")
assert sum(map(Q,[".0239",".0017",".0214",".00268998"]))==Q(".04968998")
# -log(1-.3) > .356 ; gamma > H_100-log(101)
assert sum(Q(".3")**i/i for i in range(1,9))>Q(".356")
assert sum(Q(1,i) for i in range(1,101))>Q("5.187")
assert sum(Q("4.62")**i/factorial(i) for i in range(21))>101
assert sum(Q(".567")**i/factorial(i) for i in range(6))>1/Q(".57")
floor=(Q(".4")/Q(".57")/Q(".29")**2-Q(".2")/Q(".14"))*Q(".356")**3/6
assert floor>Q(".052")>Q(".04968998")
print("template floor",float(floor))

from math import gcd,prod
from sympy import isprime,primerange,integer_nthroot
def experiment(N,fs):
    d=prod(fs)
    y=min(fs)
    assert gcd(N,d)==1 and all(isprime(p) for p in fs)
    assert y**20>=N**3 and max(fs)**5<=N

    U=int(integer_nthroot(N**999//d**1000,2000)[0])
    ps=[p for p in primerange(2,U+1) if d%p]
    divisors={1:()}
    for p in ps:
        divisors.update({v*p:t+(p,) for v,t in divisors.items() if v*p<=U})
    rho={p:1 if N%p==0 or p>=y else 2 for p in ps}
    g={v:prod((Q(rho[p],p) for p in t),start=Q(1)) for v,t in divisors.items()}
    h={v:prod((Q(rho[p],p-rho[p]) for p in t),start=Q(1)) for v,t in divisors.items()}
    G=sum(h.values())
    lam={v:(-1)**len(t)*sum(h[r] for r in h if r%v==0)/G/g[v] for v,t in divisors.items()}
    assert lam[1]==1 and max(map(abs,lam.values()))<=1
    main=sum(lam[i]*lam[j]*g[i]*g[j]/g[gcd(i,j)] for i in lam for j in lam)
    assert main==1/G
    lo,hi=((N+3)//4+d-1)//d,3*N//4//d
    square=Q(0)
    actual=survive=0
    for m in range(lo,hi+1):
        p=N-d*m
        ok=all(m%r for r in primerange(2,y))
        actual+=int(ok and isprime(p))
        eligible=int(ok and all(p%r for r in ps))
        weight=sum(lam[v] for v in lam if all(p%r==0 or (r<y and m%r==0) for r in divisors[v]))**2
        assert eligible<=weight
        survive+=eligible
        square+=weight
    err=sum(prod(rho[p] for p in t) for t in divisors.values())**2
    assert 0<actual<=survive<=square<=(hi-lo+1)*main+err
    old=sum(h[v] for v,t in divisors.items() if all(p<y for p in t))
    assert old<G
    print("G gain",float(G/old))
    print(N,fs,"U",U,"prime hits",actual,"joint survivors",survive,"square",float(square))
experiment(10**8,(29,31,37))
experiment(10**9,(43,47,53))
experiment(10**10,(67,71,73))
