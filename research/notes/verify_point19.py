"""Exact signed divisor transfer and finite Fourier tail tests."""
from fractions import Fraction as F
from math import gcd, sin, pi

B=48
ds={q:[d for d in range(1,q+1) if q%d==0] for q in range(1,B+1)}
mu={1:1}
for q in range(2,B+1):
    mu[q]=-sum(mu[d] for d in ds[q][:-1])
phi={q:sum(gcd(i,q)==1 for i in range(q)) for q in ds}
def ram(q,h):
    return sum(d*mu[q//d] for d in ds[q] if h%d==0)

def check(N):
    # Include shared factors with N as well as negative coefficients.
    f={n:(n%7)-3 for n in range(N//4,3*N//4+1)}
    W=sum(f.values())
    err={d:sum(v for n,v in f.items() if (n-N)%d==0)-
         (F(W,phi[d]) if gcd(N,d)==1 else 0) for d in ds}
    direct=main=transfer=F(0)
    for q in ds:
        direct+=F(mu[q],phi[q])*sum(v*ram(q,N-n) for n,v in f.items())
        main+=F(W*mu[q]**2*ram(q,N),phi[q]**2)
        transfer+=F(mu[q],phi[q])*sum(d*mu[q//d]*err[d] for d in ds[q])
        assert direct==main+transfer
    for d in ds:
        cost=sum(F(d*abs(mu[q]*mu[q//d]),phi[q]) for q in ds if q%d==0)
        assert cost<=len(ds[d])*sum(F(1,phi[q]) for q in ds)

def tail(N,h):
    left,right=(N+7)//8,2*N
    def kernel(j):
        return sin(2*pi*h*j)/(pi*j) if j else 2*h
    for m in (N//4,N//2,3*N//4):
        v=sum(kernel(j-m) for j in range(left,right+1))
        assert abs(v-1)<=8/(N*h)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for N in range(100,300,2):
        check(N)
    for N in (1000,4000,16000):
        for h in (.005,.02,.11,.25):
            tail(N,h)
    print('4800 exact divisor identities, 36 floating-point Fourier tail checks passed')
