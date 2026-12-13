"""Integer lower sums for the selected terms of the loss expansion.
The proof of the asymptotic reduction is in QuarterV4Stage3.md.
No finite N or random sampling enters this calculation.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import accumulate
from sys import stdout
import csv

def check(m):
    assert m%2==0
    scale=10**12
    # bin j means ((j-1)/m,j/m] in units log_{N^(1/5)} p
    a=[0]+[scale//j for j in range(1,m+1)]
    prefix=list(accumulate(a))
    pair=triple=wide=0
    for i in range(m//2+1,m+1):
        # q in i. r>q in j. 3(i-1)+(j-1) >= 2.5m.
        start=max(i+1,5*m//2-3*(i-1)+1)
        for j in range(start,m+1):
            w=a[i]*a[j]
            pair+=w
            top=min(m,5*m//2-i-j)
            # x may share r's bin. The diagonal x=r is o(1).
            triple+=w*max(0,prefix[top]-prefix[i])
            wide+=w*(prefix[m]-prefix[i])
    return Q(pair,scale**2),Q(triple,scale**3),Q(wide,scale**3)

def quadruple(m):
    scale=10**12
    a=[0]+[scale//i for i in range(1,m+1)]
    pref=list(accumulate(a))
    total=narrow=wide=0
    for i in range(4,m+1):
        for j in range(3,min(i-1,(5*m//2-1-i)//3)+1):
            for k in range(2,j):
                # i>j>k>l, (i-1)+(j-1)+(k-1)+3(l-1) >= 5m/2
                lo=(5*m//2+6-i-j-k+2)//3
                if lo<k:
                    unit=a[i]*a[j]*a[k]*(pref[k-1]-pref[lo-1])
                    total+=unit
                    # For any l<k, admit an extra prime in a bin strictly above
                    # k and at most cutoff-i-j-2*k. Remove diagonals in the limit.
                    narrow+=unit*max(0,pref[min(m,5*m//2-i-j-2*k)]-pref[k])
                    wide+=unit*max(0,pref[min(m,3*m-i-j-2*k)]-pref[k])
    return Q(total,scale**4),Q(narrow,scale**5),Q(wide,scale**5)

def log_upper(x):
    t=(x-1)/(x+1)
    return 2*(sum(t**(2*i+1)/(2*i+1) for i in range(12))+t**25/(25*(1-t*t)))
assert sum(Q(1,i) for i in range(1,101))-6*log_upper(Q(2))-log_upper(Q(101,64))>Q(57,100)
assert sum(Q(57,100)**i/factorial(i) for i in range(7))>Q(1768,1000)
cap=1-Q(162186,100000)*Q(1768,1000)/5
q,v,y=quadruple(800)
w=csv.writer(stdout,lineterminator='\n')
w.writerow(['bins','pair','triple50','triple60','quad800','five50','five60','ratio50','ratio60'])
for m in [100,500,1000,2000,4000]:
    p,t,u=check(m)
    w.writerow([m,*map(float,(p,t,u,q,v,y,(p+t+q+v)/cap,(p+u+q+y)/cap))])
print('cap',float(cap),file=__import__('sys').stderr)
assert cap == Q(426510304,10**9)
assert p+t+q+v > Q(5606,10000)*cap
assert p+u+q+y > Q(6251,10000)*cap
