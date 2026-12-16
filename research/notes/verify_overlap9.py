"""Run after check_overlap9.cpp. Only the Python standard library is needed."""
import csv
from fractions import Fraction as Q
from math import factorial
with open("overlap9.csv") as stream:
    rows=list(csv.DictReader(stream))
assert len(rows)==12
for r in rows:
    x,n=int(r['X']),int(r['N'])
    # b=.41+10^-9; exp(log(N)*10^-9)<1+10^-7 for this range
    assert 1<n<10**9 and x**100<=n**41
    assert n**41*(10**7+1)**100 < ((x+1)*10**7)**100
    assert 0<=int(r['mixed'])<=int(r['cancel'])<=min(int(r['even']),int(r['odd'])-int(r['high_odd']))
def total(key):
    return sum(Q(r[key]) for r in rows)
for k in ('points','odd','even','mixed','cancel','high_odd'):
    print(k,total(k))
print("weighted cancellation / odd",float(total('weighted_cancel')/total('weighted_odd')))
assert 3*Q('.14')>Q('.410000001')>2*Q('.2')
assert sum(Q('.3')**i/i for i in range(1,9))>Q('.356')
assert sum(Q(1,i) for i in range(1,101))>Q('5.187')
assert sum(Q('4.62')**i/factorial(i) for i in range(21))>101
assert sum(Q('.567')**i/factorial(i) for i in range(6))>1/Q('.57')
floor=(Q('.4')/Q('.57')/Q('.29')**2-Q('.2')/Q('.14'))*Q('.356')**3/6
assert floor>Q('.052')>Q('.04968998')
print("V8 template floor",float(floor))
for t in [Q('.137'),Q('.136667')]:
    assert 3*t>Q('.410000001')
    log_lb=sum((1-5*t)**i/i for i in range(1,17))
    c=(Q('.4')/Q('.57')/((1-3*t)/2)**2-Q('.2')/t)*log_lb**3/6
    assert c>(Q('.05985') if t==Q('.137') else Q('.06073'))
    print("cut",float(t),"template floor",float(c))
