"""Compare an exact arc integral formula with direct numerical quadrature."""
from math import pi, sin, gcd, log, isclose
from cmath import exp

def test(N,Q,h):
    centers = [a/q for q in range(1,Q+1) for a in range(q) if gcd(a,q)==1]
    assert 2*h*Q**2 < 1
    f = {n:n%5-2 for n in range((N+3)//4,3*N//4+1)}
    g = {p:log(p) for p in range(max(2,N//8),2*N+1)
         if all(p%d for d in range(2,p))}
    def e(x):
        return exp(2j*pi*x)
    def kernel(t):
        window = 2*h if t==0 else sin(2*pi*h*t)/(pi*t)
        return (t==0)-window*sum(e(t*a).real for a in centers)
    lhs = sum(w*v*kernel(n+p-N) for n,w in f.items() for p,v in g.items())
    def integrand(x):
        return (sum(w*e(n*x) for n,w in f.items()) *
                sum(v*e(p*x) for p,v in g.items()) * e(-N*x)).real
    m = 256
    major = sum((1 if i in (0,m) else 2 if i%2==0 else 4)*
                integrand(a-h+2*h*i/m) for a in centers for i in range(m+1))*2*h/(3*m)
    rhs = sum(w*g.get(N-n,0) for n,w in f.items())-major
    if not isclose(lhs,rhs,abs_tol=1e-8,rel_tol=0):
        raise ArithmeticError((N,lhs,rhs))
    return abs(lhs-rhs)

if __name__=='__main__':
    print('Maximum absolute difference:',max(test(n,q,h) for n in (32,54,86)
          for q,h in ((1,.003),(3,.002),(5,.001))))
