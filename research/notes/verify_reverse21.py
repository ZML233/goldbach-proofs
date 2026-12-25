"""Integer upper sums for the reverse sieve. No samples of asymptotic claims."""
from fractions import Fraction as F
from itertools import product

G = 10000
S = 10**10
WIDTH = 16

def up(a, b):
    return (a+b-1)//b

def cube(weights):
    # Little-endian base 2^128, no carry between coefficients.
    assert sum(weights)**3 < 1 << (8*WIDTH)
    packed = int.from_bytes(b''.join(w.to_bytes(WIDTH,'little') for w in weights),'little')
    data = (packed**3).to_bytes((3*len(weights)-2)*WIDTH,'little')
    return [int.from_bytes(data[j:j+WIDTH],'little') for j in range(0,len(data),WIDTH)]

def certify():
    small = [2,3,5,7]
    direct = [0]*10
    for i,j,k in product(range(4),repeat=3):
        direct[i+j+k] += small[i]*small[j]*small[k]
    assert direct == cube(small)
    w = [0]+[up(S,i) for i in range(1,2001)]
    regular = corner = 0
    for i in range(600,900):
        coeff = cube(w[i:2000])
        for h in range(4100-i-3,4101):
            u = i+h+4
            if u >= 5000:
                assert i >= 896 and h >= 4097
                continue
            # radius = (.499999 - u/G)/2
            inverse = up(2*10**6*S,499999-100*u)
            regular += w[i]*coeff[h-3*i]*inverse
        if i >= 896:
            # smallest two parents, both orders. c >= .4097/3.
            for a in range(i,2000):
                for b in range(max(i,2096-a),min(2000,2734-a)):
                    corner += w[i]*w[a]*w[b]
    r = F(regular,6*S**5)*F(5,14)
    e = F(corner,2*S**3)*5*F(1000,67)*F(5,14)
    print('regular, corner, total (rounded up in millionths):',
          *[up(x.numerator*10**6,x.denominator) for x in (r,e,r+e)])

    assert r < F(507971,10**6) and e < F(16067,10**6)
    assert r+e < F(525,1000)
    assert F(9,100)+F(273334,10**6)+F(134,1000) < F(499999,10**6)
    assert 3*896+2*4097 > G
    for i in range(600,900):
        for h in range(4100-i-3,4101):
            u = i+h+4
            if u < 5000:
                assert 0 < 499999-100*u < 2*100*i
            else:
                assert i >= 896 and h >= 4097
    print('grid, radius, corner and coefficient checks passed')

if __name__ == '__main__':
    certify()

