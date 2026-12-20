"""Independent convolution by exact packed integer multiplication."""
from bisect import bisect_right
from fractions import Fraction as F
from certify_model14 import G, S, integral


def check(g, upper):
    shift = int(upper)
    w = [(S + shift*(i-shift))//(i+1-shift) for i in range(12*g//100, g//5)]
    size = 20
    assert len(w)*max(w)**2 < 1 << (8*size)
    packed = int.from_bytes(b''.join(x.to_bytes(size, 'little') for x in w), 'little')
    square = (packed**2).to_bytes((2*len(w)-1)*size, 'little')
    sums = [int.from_bytes(square[i:i+size], 'little') for i in range(0, len(square), size)]
    assert sum(sums) == sum(w)**2
    u = [F(r+24*g//100+2*shift, g) for r in range(len(sums))]
    tail = [0]*(len(sums)+1)
    for j in reversed(range(len(sums))):
        tail[j] = tail[j+1] + sums[j]
    result = 0
    for i in range(6*g//100, 9*g//100):
        t = F(i+shift,g)
        j = bisect_right(u, max(F(410000001,10**9)-t,(F(4999,1000)-22*t)/10))
        v = (g*S + shift*((i+1-shift)**2-1))//(i+1-shift)**2
        result += v*tail[j]
    return F(result,10*S**3)


if __name__ == '__main__':
    for direction in [False, True]:
        assert check(G,direction) == integral(direction)
    print('Exact convolution agrees on both bounds at grid', G)
