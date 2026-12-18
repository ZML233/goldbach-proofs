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

# Marked-parent estimate. Exponents in units of 1/100000.
def small(end):
    tot=0
    for i in range(210,end):
        u=(49990-41001-i-1)*M//(i+1)
        tot+=up(20000**2*excess(u,True),(41000-i-1)*i*i)
    return Q(tot,W)

# Triple mass using ordered pairs j,k and dividing by two.
# Grid 1/10000. Precompute convolution for j+k.
def triple(end):
    top=2000
    weights=[0]*(2*top)
    for j in range(4100-end-top,top):
        for k in range(j,top):
            weights[j+k]+=up(W*(1 if j==k else 2),2*j*k)
    tot=0
    for i in range(100,end):
        for h in range(4100-i-2,2*top-1):
            u=(4999-i-h-3)*M//(i+1)
            tot+=up(top*weights[h]*excess(u),W*i*i)
    return Q(tot,W)

for i in (1000,1100,1200,1300,1400,1500):
    print('deep',i,float(small(i)))
for i in (450,460,470,480,490):
    print('triple',i,float(triple(i)))

# Independent direct triple enumeration, including same-bin factorial.
def direct(end):
    acc=0
    for i in range(100,end):
        for j in range(4100-i-2-1999,2000):
            for k in range(max(j,4100-i-2-j),2000):
                u=(4999-i-j-k-3)*M//(i+1)
                acc+=up(2000*excess(u),i*i*j*k*(1+(j==k)))
    return Q(acc,W)
for i in (450,490):
    v=triple(i)
    assert abs(v-direct(i))<Q(1,10**11)
for i in range(M+1,10*M+1):
    assert rho[i]==up(sum(rho[i-M:i]),i)
assert small(1000)<Q('.0000002') and small(1400)<Q('.00044')
assert triple(450)<Q('.00865') and triple(490)<Q('.01288')
base=Q('.04968998')+Q('.0036')+Q('.0013')+Q('.00000001')+Q('.0138')
assert base==Q('.06838999')
for a,b,c in [('.0000002','.00865','.01203679'),('.00044','.01288','.00736699')]:
    assert base-Q(a)-Q(b)-Q('.015149')-Q('.032554')==Q(c)
    print('remaining allowance',c)
print('All checks passed')
