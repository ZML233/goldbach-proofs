"""Upper sums only. Each integer rounding in the certificate is upwards."""
from fractions import Fraction as Q

SCALE = 10**15


def certify(L, step):
    # Exponents in (i/1000,(i+step)/1000], with 0.09 excluded for s.
    assert L >= 500 and 30 % step == 0 and 80 % step == 0
    def weight(i):
        # theta(x) <= 1.39 x, partial summation of (log p)/p.
        num = SCALE * 139 * (1000 + step*L)
        den = 100 * L * i
        return (num + den - 1) // den
    parents = range(120, 200, step)
    w = {j: weight(j) for j in parents}
    ordered = surviving = 0
    for i in range(60, 90, step):
        for j in parents:
            for k in parents:
                # Both tests use upper endpoints. Ordered cells include j=k.
                si, pair = i + step, j + k + 2*step
                if 10*(si+pair) <= 4100 or 22*si + 10*pair <= 4999:
                    continue
                ordered += weight(i)*w[j]*w[k]
                surviving += 1
    return surviving, Q(231*ordered, 20*SCALE**3)


if __name__ == '__main__':
    for L, step, budget in [(500,10,2275), (10000,2,970), (100000,1,809)]:
        num, bound = certify(L, step)
        upper = -(-bound.numerator*10**6 // bound.denominator)
        print(f"log N >= {L}, step={step}/1000, cells={num}, W log N/N <= {upper}/1000000")
        assert bound < Q(budget,1000)
