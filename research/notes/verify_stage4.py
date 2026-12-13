"""Run from research/notes. No floating-point arithmetic in the certificate tests."""
import csv, subprocess, tempfile, math
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
Q=10**16
def read(path):
    with open(path) as f: return list(csv.DictReader(f))
rows=read('bands_raw.csv')
assert [int(r['bins']) for r in rows]==[400,1000,2000,4000,8000,16000,24000]
cap=F(422942212,10**9)
last=rows[-1]
for k,target in [(50,6209),(70,8882),(72,9030),(74,9159),(80,9458)]:
    assert F(int(last['b'+str(k)]),Q)>cap*F(target,10000)
for k,x,t,d in [(70,26260,37508,12),(72,26260,38190,17),(74,26250,38670,19)]:
    assert int(last['b50'])*100000>x*Q and int(last['b'+str(k)])*100000>t*Q
    assert (96*x+(100-d)*(t-x))>83*100000*cap
# Independent enumeration for M=20. Exact optional and core weights.
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'cert'
    subprocess.run(['g++','-O3','-std=c++17','certify_bands.cpp','-o',str(exe)],check=True)
    small=next(csv.DictReader(subprocess.check_output([str(exe),'20'],text=True).splitlines()))
H=[int(k[1:]) for k in small if k.startswith('b') and k!='bins']
tot={h:F() for h in H}
for q in range(2,21):
    bins=range(20,q,-1)
    # Multiplying all subset weights by prod(bins) makes them integers.
    den=math.prod(bins)
    option=[0]*101
    cores=[]
    for n in range(len(bins)+1):
        for s in combinations(bins,n):
            u=sum(s)
            if u>100:continue
            num=den//math.prod(s)
            option[u]+=num
            if n%2 and n<=15 and u<=49 and u-n+3*(q-1)>=50 and all(
                sum(s[:j])+2*s[j-1]<50 for j in range(2,n+1,2)):
                cores.append((u,num))
    for h in H:
        tot[h]+=F(sum(num*sum(option[:max(0,h-q-u+1)]) for u,num in cores),den*den*q)
for h in H:
    assert 0<=tot[h]-F(int(small['b'+str(h)]),Q)<F(1,10**10)
print('Certificate comparisons and 13 exhaustive small-grid tests passed.')
data=read('discount.csv')
assert len(data)==1800
for k,limit in [(70,.12),(72,.17),(74,.19)]:
    for rem in [0,2,4]:
        group=[r for r in data if int(r['cutoff'])==k and int(r['N'])%6==rem]
        assert len(group)==120
        bad=[r['N'] for r in group if float(r['delta_inner'])>.04 or float(r['delta_outer'])>limit]
        print(k,rem,'max inner',max(r['delta_inner'] for r in group),'max outer',max(r['delta_outer'] for r in group),'failures',len(bad),bad[:5])
    sample=[r for r in data if int(r['cutoff'])==k]
    for r in sample:
        x,t,u,v,a,y=[float(r[z]) for z in ['X_over_B','T_over_B','delta_inner','delta_outer','discounted','actual_over_B']]
        assert abs((1-u)*x+(1-v)*(t-x)-a)<1e-10 and .83<a<=y+1e-10
    print('minimum discounted',min(r['discounted'] for r in sample))
