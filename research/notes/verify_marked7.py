"""Integer and rational bounds for the stage 4 grids. Run without -O."""
from fractions import Fraction as Q
from math import factorial

W=10**18
F=[W-i*W*56//10000 for i in range(101)]
for i in range(101,901):
    F.append(min(F[-1],(sum(F[-100:])+i-1)//i))
assert all(a>=b>0 for a,b in zip(F,F[1:]))

def cost(index):
    i=min(index,900)
    assert i>0
    return Q(F[i],W-F[i])

b=Q("0.410000001")
assert b+Q(".01")+41*Q(".0019")<Q(".499")
assert Q(128,factorial(18))/Q(".0019")**2<Q(".00000001")
assert b+Q(".0889")<Q(".4995")
odd=even=Q(0)
cells=0
for i in range(21,100):
    # 10^-4 bins. t is the upper endpoint in units of 10^-4.
    t=i+1
    mass=Q(2000,4100-t)/i
    odd+=mass*Q(2000,i)*cost((889-t)*50//t)
    for j in range(19,i+1):
        r=j+1
        even+=mass*Q(2000,j*j)*cost((889-t-r)*50//r)
        cells+=1
print("odd",float(odd),"even",float(even),"child cells",cells)
assert odd<Q(".0036") and even<Q(".0013")

triple=Q(0)
count=0
for i in range(10,45):
    for j in range(165,200):
        for k in range(j,200):
            if i+j+k+3<=410:continue
            index=(499-i-j-k-3)*50//(i+1)
            triple+=Q(200,i*i*j*k*(2 if j==k else 1))*cost(index)
            count+=1
print("triples",float(triple),"cells",count)
assert count==4047 and triple<Q(".0138")
assert sum(map(Q,[".00000001",".0036",".0013",".0138",".04868998"]))==Q(".06738999")
assert Q("0.18")*3>Q(".5") and Q(".19")*2<b
print("width, budgets and barrier checked")

# Check h = (1/n) * g and the local Euler factor algebra on small odd primes.
from math import prod
primes=(3,5,7,11,13)
for p in primes:
    g1=Q(1,p-2)-Q(1,p)
    g2=-Q(1,p*(p-2))
    assert (1+g1+g2)*(1-Q(1,p-1))==1-Q(1,p)
    for k in range(1,10):
        assert Q(1,p**k)+g1*Q(1,p**(k-1))+(g2*Q(1,p**(k-2)) if k>=2 else 0)==(Q(1,p-2) if k==1 else 0)
print("local convolution identities checked")
