"""Rational Darboux bounds on V14's three-prime model. No floats."""
from fractions import Fraction as F
G = 100000
S = 10**18
def up(a,b):
    return (a+b-1)//b

def integral(upper):
    # t in [.06,.09], x,y in [.12,.20]. Ordered parents, diagonal is null.
    a,b = 12*G//100, G//5
    off = 0 if upper else 1
    rnd = up if upper else int.__floordiv__
    w = [rnd(S,j+off) for j in range(a,b)]
    tail = [0]*(b+1)
    for j in range(b-1,a-1,-1):
        tail[j] = tail[j+1]+w[j-a]
    total = 0
    for i in range(6*G//100,9*G//100):
        # Upper cells test the upper corner, lower cells the lower corner.
        h = 1-off
        need = max((410000001*G)//10**9 - (i+h),
                   (4999*G-22000*(i+h))//10000) + 1 - 2*h
        inner = sum(w[j-a]*tail[max(a,need-j)] for j in range(max(a,need-b+1),b))
        total += rnd(G*S,(i+off)**2)*inner
    return F(total,10*S**3)

if __name__ == '__main__':
    lo,hi = integral(False),integral(True)
    for label,x in [('lower',lo),('upper',hi),('W upper',hi*F(57,40)),
                    ('A upper',hi*F(4005,1000)*5700/5602),
                    ('net upper',(F(4005,1000)*5700/5602-1)*hi)]:
        print(label, (int if label=='lower' else lambda y: -(-y//1))(x*10**9),'/10^9')
    assert F(30699489,10**9) <= lo <= hi <= F(30750939,10**9)
    assert (F(4005,1000)*500/562-1)*lo > F(7858,100000)
    assert (F(4005,1000)*5700/5602-1)*hi < F(94562,10**6)
