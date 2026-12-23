"""Check circle coverage by sweeping exact rational endpoints for sample Y."""
from fractions import Fraction as F
from math import gcd, isqrt

def check(Y):
    # Round the coverage radius DOWN to 1/(q floor(sqrt Y)).
    H=isqrt(Y)
    end=F(0)
    prev=None
    for x,q in sorted((F(a,q),q) for q in range(1,H+1)
                      for a in range(q+1) if gcd(a,q)==1):
        assert x-F(1,q*H)<=end
        end=max(end,x+F(1,q*H))
        if 8*q<=H:
            if prev:
                y,r=prev
                assert y+F(2,r*H)<x-F(2,q*H)
            prev=x,q
        else:
            phi=sum(gcd(a,q)==1 for a in range(1,q+1))
            assert 2*phi**2>=q and (8*q)**2>Y
    assert end>=1

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for h in range(8,81):
        for n in (h*h,(h+1)**2-1):
            check(n)
    print('146 exact circle coverage, separation and totient checks passed')
