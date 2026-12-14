"""Independent prime sieve and subset transform. Run from research/notes."""
import csv, math
from math import prod, log
def rows(name):
    with open(name,encoding="utf-8-sig") as f:return list(csv.DictReader(f))
data={int(r['N']):r for r in rows('group.csv')}
assert len(data)==450
for r in rows('discount.csv'):
    assert float(data[int(r['N'])]['actual'])+1e-9>=float(r['actual_over_B'])
for r in data.values():
    assert 1-float(r['actual'])<=float(r['group_deficit'])+1e-9
    assert float(r['group_deficit'])<=float(r['row_deficit'])+1e-9
    assert float(r['row_deficit'])<=float(r['energy_discount'])+1e-9
def check(n):
    z=2
    while z**5<=n:z+=1
    D=math.floor(z**2.4999999)
    prime=bytearray([1])*(n+1)
    prime[:2]=bytes(2)
    for i in range(2,math.isqrt(n)+1):
        if prime[i]:prime[i*i::i]=bytes((n-i*i)//i+1)
    P=[p for p in range(z-1,1,-1) if prime[p] and n%p]
    H=3*n//4-(n-1)//4
    L=1<<len(P)
    def factors(i):return [p for j,p in enumerate(P) if i>>j&1]
    def transform(a,sign=1):
        for j in range(len(P)):
            for i in range(L):
                if i>>j&1:a[i]+=sign*a[i^(1<<j)]
    c={q:[0]*L for q in P}
    loss=[0]*L
    rem=[0.]*L
    for i in range(L):
        s=factors(i)
        d=prod(s)
        rem[i]=math.fsum(log(n-m) for m in range(((n+3)//4+d-1)//d*d,3*n//4+1,d) if prime[n-m])-H/prod(p-1 for p in s)
        for j in range(1,len(s),2):
            if prod(s[:j])*s[j]**3>=D:
                c[s[j]][i]=(-1)**len(s)
                break
        else:
            assert d<D
            loss[i]=-(-1)**len(s)
    transform(loss)
    loss[0]+=1
    B=H*prod((p-2)/(p-1) for p in P)*sum(loss[i]/prod(p-2 for p in factors(i)) for i in range(L))
    g=small=large=0
    for q,a in c.items():
        direct=[loss[i] if i and min(factors(i))==q else 0 for i in range(L)]
        transform(direct,-1)
        assert a==direct
        g+=max(0,-math.fsum(x*y for x,y in zip(a,rem)))
        for i,x in enumerate(a):
            if prod(factors(i))<D:small+=abs(x*rem[i])
            else:large+=abs(x*rem[i])
    assert abs(g/B-float(data[n]['group_deficit']))<1e-9
    print(n,D,round(g/B,9),round(small/B,9),round(large/B,9),sep=',')
print('N,D,group_over_B,abs_below_D,abs_at_or_above_D')
for n in sorted(data)[:12]:check(n)
