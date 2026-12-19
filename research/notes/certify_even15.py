"""Four-factor model integral, integer convolution with outward rounding."""
from fractions import Fraction as F


def model_bounds(g=10000, scale=10**15):
    assert g % 100 == 0
    beta = 410000001*g//10**9
    def bound(up):
        shift = int(up)
        def w(i):
            return (scale+shift*(i-1))//i
        total = 0
        for i in range(6*g//100,9*g//100):
            # Three ordered parent exponents. In a lower cell each exceeds t.
            j0 = i+1-shift
            j1 = g//5
            ws = [w(j+1-shift) for j in range(j0,j1)]
            size = 24
            assert sum(ws)**3 < 1 << (8*size)
            poly = int.from_bytes(b''.join(x.to_bytes(size,'little') for x in ws),'little')
            cube = (poly**3).to_bytes(size*(3*len(ws)-2),'little')
            # h <= beta < h+t. Upper test h_lo, (h+t)_hi; lower test reversed.
            lo = max(0,beta+1-i-4*shift-3*j0)
            hi = min(3*(len(ws)-1),beta-3*(1-shift)-3*j0)
            mass = sum(int.from_bytes(cube[k*size:(k+1)*size],'little') for k in range(lo,hi+1))
            d = (i+1-shift)**2
            total += ((g*scale+shift*(d-1))//d)*mass
        return F(total,30*scale**4)
    return bound(False),bound(True)


if __name__ == '__main__':
    lo,hi = model_bounds()
    assert F(7566,100000) < lo < hi < F(7703,100000)
    print("Model integral between", lo*10**9//1, "and", -(-hi*10**9//1), "in billionths")
