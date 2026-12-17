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
# H_10000 - log(10000) > gamma. Lower log(10) by atanh series.
x=Q(9,11)
g=sum(Q(1,k) for k in range(1,10001))-8*sum(x**k/k for k in range(1,124,2))
from math import factorial
assert 0<g<1
assert sum(g**k/factorial(k) for k in range(13))+2*g**13/factorial(13)<Q(10000,5614)
# omega(w) <= exp(-gamma) + rho(w-1)/w, w>=17/3.
assert (1+Q(rho[4666],W)*Q(3,17)*Q(10000,5614))/Q('.2499')<Q('4.003')
assert Q(2)/Q('.5614')<Q('3.563')
print("constants",float(g),rho[4666]/W)
def bounds(m):
    bv=m*4999//10000
    cap=m*41//100
    top=m//5
    p=[0]
    for j in range(1,top+1):
        p.append(p[-1]+W//j)
    P=J=D=A=loss=old=CL=CH=0
    for i,h,_,mass in profile(m,9*m//100):
        if i<6*m//100: continue
        a=bv-i-h-3
        b=bv-i-h
        if 5*a>=6*(i+1): continue
        assert a>0 and 8*i>b
        CH+=up(mass*(8*(i+1)-a),a)
        # Bound parent loss by bin, then use the transfer error only once.
        loss+=up(mass*min(3003*a,3563*(i+1)-1000*a),1000*a)
        old+=up(mass*min(3072*W//1000,up(20000*W*(i+1),5602*a)-W),W)
        if i+h>cap and 5*b<6*i:
            l=top*((p[top]-p[h-top+1])//(h+2))//((i+1)**2)
            P+=l
            J+=l*i//b
            CL+=l*(8*i-b)//b
            D+=l*4437*i//(1000*b)
            A+=l*max(4437*i,8000*i-4003*b)//(1000*b)
    print(m,'P J direct hybrid loss old childLo childHi',*[v/W for v in (P,J,D,A,loss,old,CL,CH)])
    print('direct ratio',D/CH,'hybrid ratio',1-(loss/W+.000000122)/(CL/W))
    return [Q(v,W) for v in (P,J,D,A,loss,old,CL,CH)]
for n in (10000,20000,40000):
    z=bounds(n)
P,J,D,A,loss,old,CL,CH=z
assert D>Q('.16907') and CH<Q('.27556') and D>Q('.6135')*CH
assert CL>Q('.27419') and A>Q('.19084')
assert loss<Q('.083709') and old-loss>Q('.00108')
assert Q('.083709122')<Q('.3053')*Q('.27419')
# Plan B. Use a uniform pooled bound on each selected low triple box.
assert sum(Q('.568')**j/factorial(j) for j in range(9))>1/Q('.568')
assert Q('.568')/Q('.5614')/Q('.2499')<Q('4.049')
assert (1+Q(rho[3750],W)/Q('4.75')/Q('.5614'))/Q('.2499')<Q('4.016')
assert (1-Q('.410000001')*Q('1.25'))>Q('4.75')*Q('.410000001')/4
def lowcost(m):
    acc=0
    for i,h,u,v in profile(m,8*m//100):
        if i>=6*m//100 and (4999*m//10000-i-h)*5<i*6: continue
        assert u>0
        c=up(3563*M*W,1000*u)-W if u<=3000 else min(excess(u),up(3563*W,3000)-W)
        acc+=up(v*min(c,3003*W//1000),W)
    return Q(acc,W)
r=Q('1.25')
l=sum(Q(1,5)**j/j for j in range(1,35))
high=Q('3.049')*(r*(1-l+l*l/2)-1)
# Inputs from verify_deep9.py, rounded outwards.
joint=Q('.02028538')+Q('.00016783')*Q('3.016')-Q('.000076')
low=lowcost(20000)
print('low, high, joint',float(low),float(high),float(joint))
assert low<Q('.039261') and high<Q('.006682') and joint<Q('.020716')
room=Q('.06838999')-sum(map(Q,['.00044','.039261','.006682','.020716']))
assert room==Q('.00129099')
assert Q('.00468')*Q('.27556')+Q('.000000122')<room
assert Q('.6135')*Q('.27556')<Q('.16907')
print('Plan B remaining',float(room),'all checks passed')
