import csv,statistics
def read(name, size=450):
    with open(name,encoding="utf-8-sig") as f: a=list(csv.DictReader(f))
    d={int(r['N']):{k:float(x) for k,x in r.items()} for r in a}
    assert len(a)==len(d)==size
    return d
def report(a,keys):
    for k in keys.split():
        v=[r[k] for r in a.values()]
        print(k,min(v),statistics.median(v),max(v))
tol=1e-9
from fractions import Fraction as F
from itertools import accumulate
def blocked(m,h):
    assert m%20==0 and 50<=h<=80
    scale=10**18
    pref=list(accumulate([0]+[scale//(j+1) for j in range(1,m+1)]))
    total=0
    for i in range(2,m):
        j0=max(i+1,h*m//20-3*(i-1)+1)
        if j0<=m:total+=(m+1)*(pref[m]-pref[j0-1])//(i*(i+1))
    return F(total,scale)
cap=F(422942212,10**9)
for m in [1000,5000,20000,100000]:
    x=blocked(m,60)
    print(m,float(x),float(x/cap))
assert x>F(1705,10000)*cap and x>F(7212,100000)
a,b=read('prefix.csv'),read('first.csv')
assert a.keys()==b.keys()
for n,r in a.items():
    for k in ['B','group']:assert abs(r[k]-b[n][k])<tol
    assert r['group']<=r['prefix_deficit']+tol
    v=[r['open'+str(h)] for h in range(50,71,5)]
    assert v==sorted(v) and 0<=v[0]<=v[-1]<=1
report(a,'group prefix_deficit pair_mass open50 open55 open60 open65 open70')
for m in [20,40,80]:
    direct=F(0)
    for i in range(2,m+1):
        for j in range(i+1,m+1):
            if 3*(i-1)+(j-1)<3*m:continue
            term=F(1,i*j)
            for h in range(i+1,m+1):
                if h!=j:term*=F(h+1,h)
            direct+=term
    assert 0<=direct-blocked(m,60)<F(1,10**12)
print('Small direct products and rational thresholds passed')
