"""Finite regression for column errors and for a complete-period covariance."""
from fractions import Fraction as F
from math import gcd,lcm
from itertools import product


def phi(d):
    return sum(gcd(j,d)==1 for j in range(d))


def centered(n,d,b,x):
    return (b*x-n)%d==0, F(int(gcd(x,d)==1),phi(d))


def period():
    count=0
    for d,e in product(range(1,16),repeat=2):
        for b,c in ((1,1),(1,7),(11,13)):
            if gcd(b,d)*gcd(c,e)!=1:
                continue
            n=17*19
            z=F()
            for x in range(lcm(d,e)):
                i,j=centered(n,d,b,x)
                k,h=centered(n,e,c,x)
                z+=(i-j)*(k-h)
            g=gcd(d,e)
            assert z==int((b-c)%g==0)-F(1,phi(g))
            count+=1
    return count


def columns():
    # Toy factors include s | c and q | c, and q | d columns are not discarded.
    count=0
    for N in range(4000,4400,2):
        total=lhs=rhs=F()
        for q in (11,13,17,19):
            if N%q==0:
                continue
            terms=[(s,c,(c%5)-2) for s in (3,5,7) for c in (7,11,13,17,19,23,29,31,37,41,43,49)
                   if N<=4*q*s*c<=3*N]
            W=sum(w for s,c,w in terms)
            col=F()
            for d in range(1,41):
                if gcd(d,N)>1:
                    continue
                r=sum(w for s,c,w in terms if (N-q*s*c)%d==0)-F(W,phi(d))
                if d%q==0:
                    assert r==-F(W,phi(d))
                else:
                    a=N*pow(q,-1,d)%d
                    assert r==sum(w for s,c,w in terms if s*c%d==a)-F(W,phi(d))
                col+=(-1)**(q//2+d)*r
                rhs+=abs(r)
                count+=1
            total+=col
            lhs+=abs(col)
        assert abs(total)<=lhs<=rhs
    return count


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(period(),'periods and',columns(),'column comparisons passed')
