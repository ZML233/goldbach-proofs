"""Cross-check the convolution with independent endpoint enumeration."""
from itertools import product
from fractions import Fraction as F
from certify_even15 import model_bounds


def direct(g, scale, upper):
    beta = F(410000001, 10**9)
    def rounded(x):
        return -(-x // 1) if upper else x // 1
    total = 0
    c = int(upper)
    indices = range(6*g//100, g//5)
    weights = {i: rounded(F(scale,i+1-c)) for i in indices}
    for i in range(6*g//100,9*g//100):
        wt = rounded(F(g*scale,(i+1-c)**2))
        for j,k,l in product(indices, repeat=3):
            if (min(j,k,l)+1 <= i if upper else min(j,k,l) < i+1):
                continue
            if F(j+k+l+3*(1-c),g) <= beta < F(i+j+k+l+4*c,g):
                total += wt*weights[j]*weights[k]*weights[l]
    return F(total,30*scale**4)


if __name__ == '__main__':
    for g in [100,200]:
        a,b=model_bounds(g)
        assert (a,b)==(direct(g,10**15,False),direct(g,10**15,True))
    print('Direct grid agreement at G = 100, 200')
    width = F(7,100)/4/5/6
    assert width/F(5602,10000) < F(11,10000)
    e=F(11,10000)
    lo,hi,odd=F(7566,100000),F(7703,100000),F(3076,100000)
    assert lo*(1-e)-odd*(1+e)>F(4478,100000)
    assert hi*e<F(85,1000000)
    assert (hi+odd)*e<F(119,1000000)
    print('Oscillation and budget constants checked')
