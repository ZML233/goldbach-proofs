"""Check the signed minor-arc rows against the original integral on synthetic rows."""
from math import gcd, isqrt, log, pi, sin
from cmath import exp

def trial(n, Q):
    e = lambda x: exp(2j*pi*x)
    g = {p: log(p) for p in range(n//8,2*n+1)
         if all(p%d for d in range(2,isqrt(p)+1))}
    arcs = [a/q for q in range(1,Q+1) for a in range(q) if gcd(a,q)==1]
    h = .2/n
    assert 2*h*Q**2 < 1
    def kernel(t):
        j = sin(2*pi*h*t)/(pi*t) if t else 2*h
        return int(t==0)-j*sum(e(t*x).real for x in arcs)
    rows = {b: {a:(a+b)%5-2 for a in (2,3,5,7,11,13,17)
                if n<=4*a*b<=3*n and (a+b)%5!=2} for b in range(1,n//3)}
    D = P = H = Z = E = 0
    for b,row in rows.items():
        if not row:
            continue
        v = [w*sum(y*kernel(p+a*b-n) for p,y in g.items()) for a,w in row.items()]
        r = len(v)+n**.10
        E += sum(x*x for x in v)
        D += sum(x*x for x in v)/r
        P += sum(x*y for i,x in enumerate(v) for j,y in enumerate(v) if i!=j)/r
        Z += sum(v)
        H += r
    assert D <= E/n**.10 + 1e-9
    assert Z**2 <= H*(D+P)+1e-8
    def f(x):
        return (sum(w*e((a*b-n)*x) for b,row in rows.items() for a,w in row.items())
                * sum(y*e(p*x) for p,y in g.items())).real
    full = sum(w*g.get(n-a*b,0) for b,row in rows.items() for a,w in row.items())
    m = 128
    major = sum((1 if i in (0,m) else 2 if i%2==0 else 4)*f(x-h+2*h*i/m)
                for x in arcs for i in range(m+1))*2*h/(3*m)
    assert abs(Z-full+major)<1e-7
    return abs(Z-full+major)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(max(trial(n,q) for n in (40,72,112) for q in (1,3,5)))
