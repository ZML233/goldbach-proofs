# Enclose F(u) = u * omega(u) for the Buchstab delay model only.
# F = 1 on [1,2], F'(u) = F(u-1)/(u-1) for u > 2.
from array import array
def bounds(n=100000, scale=10**12):
    lo = array("Q", [scale]) * (2*n+1)
    hi = array("Q", [scale]) * (2*n+1)
    for i in range(2*n, 6*n):
        j = i-n
        # On [j/n,(j+1)/n] use monotonicity of F and of 1/x separately.
        lo.append(lo[-1] + lo[j]//(j+1))
        hi.append(hi[-1] + (hi[j+1]+j-1)//j)
    return [(lo[k*n], hi[k*n]) for k in range(2,7)]
if __name__ == "__main__":
    for k, (a,b) in enumerate(bounds(), 2):
        print(k, a, b, "units of 10^-12")

from math import isqrt, log, prod

def samples(ns=(60000,600000,6000000,60000000,120000000)):
    # Finite diagnostic only. The Euler product for theta is truncated.
    limit = max(ns)
    prime = bytearray([1]) * (limit+1)
    prime[0:2] = bytes(2)
    for q in range(2,isqrt(limit)+1):
        if prime[q]:
            prime[q*q::q] = bytes((limit-q*q)//q+1)
    C = prod(1 - 1/(q-1)**2 for q in range(3,min(limit,1000000)+1,2) if prime[q])
    for n in ns:
        correction = 1.0
        d = n
        for q in range(2,isqrt(n)+1):
            if d%q == 0:
                if q > 2:
                    correction *= (q-1)/(q-2)
                while d%q == 0:
                    d //= q
        if d > 2:
            correction *= (d-1)/(d-2)
        theta = C*correction*n/log(n)**2
        small = [q for q in range(2,isqrt(n)+1) if q**5<=n and prime[q]]
        layers = {q:0 for q in small if q**6>n}
        r = c5 = c6 = 0
        p = prime.find(b'\x01',(n+3)//4)
        while p != -1 and 4*p<=3*n:
            m = n-p
            r += prime[m]
            for q in small:
                if m%q == 0:
                    if q in layers:
                        layers[q] += 1
                        c6 += 1
                    break
            else:
                c5 += 1
                c6 += 1
            p = prime.find(b'\x01',p+1)
        assert c6 == c5+sum(layers.values())
        print(n, c6, layers, c5, r, [round(x/theta,6) for x in (c6,c6-c5,c5,c5-2*r,r)])

if __name__ == "__main__":
    samples()
