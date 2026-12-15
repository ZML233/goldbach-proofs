"""Exact grid bounds, local series and finite Selberg square checks."""
from fractions import Fraction as Q
from math import prod, gcd, lcm
from itertools import combinations
from sympy import primerange, isprime, integer_nthroot
W=10**17
def ceilq(q):
    return -(-q.numerator//q.denominator)
def grid():
    total=0
    cells=0
    for i in range(199,149,-1):
        for j in range(i,200):
            for k in range(j,200):
                u=Q(999-i-j-k-3,2000)
                t=Q(i,1000)
                assert u>t and 2*u+Q(i+j+k+3,1000)==Q(".999")
                width=u*u-2*(u-t)**3/(3*t)
                assert width>0
                den=i*j*k*(6 if i==k else 2 if i==j or j==k else 1)
                total+=ceilq(W*Q(".4")/Q(".5602")/width/den)
                cells+=1
        if i in (180,166,160,155,150):
            x=Q(200-i,200)
            # -log(1-x) is greater than the first six positive terms.
            model=sum(x**m/m for m in range(1,7))**3/6
            print(i,cells,"actual <=",float(Q(total,W)),"model >=",float(model),
                  "net <=",float(Q(total,W)-model))
            if i==150:
                assert Q(total,W)<Q(".0529") and model>Q(".0039")
            assert Q(total,W)-model < Q({180:".0030",166:".0146",160:".0243",155:".0350",150:".0490"}[i])
    assert cells==22100
    assert Q(".0529")-Q(".0039")+Q(".00068998")==Q(".04968998")
grid()
for p in primerange(3,100):
    assert (1+Q(2,p-2))*(1-Q(1,p))**2==1/(1-Q(1,(p-1)**2))
    assert (1+Q(1,p-1))/(1+Q(2,p-2))==Q(p-2,p-1)

def finite(N,fs):
    d=prod(fs)
    y=min(fs)
    assert gcd(N,d)==1 and all(isprime(p) for p in fs)
    assert y**20>=N**3 and max(fs)**5<=N
    ps=list(primerange(2,y))
    U=int(integer_nthroot(N**999//d**1000,2000)[0])
    divisors={1:()}
    for p in ps:
        divisors.update({v*p:t+(p,) for v,t in divisors.items() if v*p<=U})
    rho={p:1 if N%p==0 else 2 for p in ps}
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
        ok=all(m%r for r in ps)
        actual+=int(ok and isprime(p))
        eligible=int(ok and all(p%r for r in ps))
        weight=sum(lam[v] for v in lam if (m*p)%v==0)**2
        assert eligible<=weight
        survive+=eligible
        square+=weight
    err=sum(prod(rho[p] for p in t) for t in divisors.values())**2
    assert 0<actual<=survive<=square<=(hi-lo+1)*main+err
    print(N,fs,"U",U,"prime hits",actual,"joint survivors",survive,"square",float(square))
finite(10**8,(29,31,37))
finite(10**9,(43,47,53))
finite(10**10,(67,71,73))
