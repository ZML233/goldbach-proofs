"""Python 3.10+, integer outward rounding. Run with assertions enabled."""
from fractions import Fraction as Q

W=10**20
def up(a,b):
    return (a+b-1)//b

# Dickman upper grid from x rho(x) = integral over [x-1,x].
M=1000
rho=[W]*(M+1)
window=M*W
for i in range(M+1,10*M+1):
    rho.append(up(window,i))
    window+=rho[i]-rho[i-M]
assert all(x>=y for x,y in zip(rho,rho[1:]))
def excess(i,absolute=False):
    # i/M is a lower bound for log(level)/log(s)
    assert i>=M
    if i<=3*M and not absolute:
        return up(20000*M*W,5602*i)-W
    assert i>=2*M
    i=min(i,10*M)
    return up(20000*M*rho[i-M],5602*i)

# m is the exponent scale. For t beyond alpha, keep only u>=theta.
def profile(m,limit):
    top=m//5
    cap=41*m//100
    bv=4999*m//10000
    # h=j+k, 1/(jk)=(1/j+1/k)/h
    pref=[0]
    for j in range(1,top):
        pref.append(pref[-1]+up(W,j))
    def pair(h):
        return up(pref[top-1]-pref[h-top],h)
    pairs=[0]*top+[pair(h) for h in range(top,2*top-1)]
    for i in range(m//100,limit):
        for h in range(cap-i-2,2*top-1):
            assert h-top+1>i
            u=(bv-i-h-3)*M//(i+1)
            yield i,h,u,up(top*pairs[h],i*i)
def cost(u):
    if u<=1000:
        return up(20000*M*W,5602*u)-W
    if u>3000:
        return min(excess(u),excess(3000))
    return excess(u)
def certify(m):
    assert m in (10000,20000)
    top=m//5
    bv=4999*m//10000
    cap=41*m//100
    low=[0]
    for j in range(1,top+1):
        low.append(low[-1]+W//j)
    rows=[(490,2000),(520,1500),(600,1200)]
    for a,theta in rows:
        cut=a*(m//10000)
        assert (bv-cap)*M<theta*(8*m//100)
        acc=thin=extra=old=0
        min_u=10000
        for i,h,u,v in profile(m,8*m//100):
            # necessary for intersection, using the lower corners
            if i>=cut and (bv-i-h)*M<i*theta: continue
            assert u>0
            min_u=min(min_u,u)
            acc+=up(v*cost(u),W)
            if i<cut: old+=up(v*cost(u),W)
            # lower bound on model mass from wholly included boxes
            if i+h<=cap: continue
            pairlo=(low[top]-low[h-top+1])//(h+2)
            mass=top*pairlo//((i+1)**2)
            if i>=cut and u>=theta: extra+=mass
            if i<cut and bv-i-h<i: thin+=mass
        print(m,a,theta,'cost',acc,'flat',old,'extra floor',extra,'u<1 floor',thin,'min',min_u)
        yield Q(acc,W),Q(extra,W),Q(thin,W)
for m in (10000,20000): result=list(certify(m))
assert result[0][0]<Q('.012662')
assert result[1][0]<Q('.019168') and result[1][1]>Q('.001929') and result[1][2]>Q('.0000049')
assert result[2][0]<Q('.039457') and result[2][1]>Q('.004942') and result[2][2]>Q('.000529')
for mid,high,joint,room in [('.019168','.015149','.032554','.00107899'),
                            ('.039457','.00674','.020725','.00102799')]:
    assert sum(map(Q,[mid,high,joint,room,'.00044']))==Q('.06838999')

# Direct ordered-pair check of both harmonic bounds on every relevant diagonal.
for top in (2000,4000):
    for h in range(2*top-3*top//10-2,2*top-1):
        p=range(h-top+1,top)
        assert sum(W//(j+1) for j in p)//(h+2)<=sum(W//(2*(j+1)*(h-j+1)) for j in p)+len(p)
        assert sum(W//(2*j*(h-j)) for j in p)<=up(sum(up(W,j) for j in p),h)
# Boxes with .060<t<.090, u<1.2, not paid for by either plan.
m=10000
total=0
for i,h,u,v in profile(m,900):
    if i<=600 or i+h<=4100 or (4999-i-h)*5>=6*i: continue
    # Each j+1 and k+1 is at most 2000.
    total+=(3999-h)*W//(4000*(i+1)**2)
print('remaining strip model lower',float(Q(total,W)))
assert Q(total,W)>Q('.0238')
assert Q('.0238')*(Q(2)/Q('1.2')-1)>Q('.01586')
print("All rational checks passed")
