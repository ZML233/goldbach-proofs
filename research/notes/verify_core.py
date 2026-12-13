"""Independent subset checks on the k=24 integer case and small lattices."""
from itertools import combinations
from math import prod, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output,run

def subsets(t):
    for k in range(len(t)+1):
        yield from combinations(t,k)

def test(t,D,grid=False):
    op=sum if grid else prod
    def ok(s):
        return op(s)<D and all(op(s[:j]+(s[j-1],)*2)<D for j in range(2,len(s)+1,2))
    totals=[0]*8
    for row in subsets(t):
        if not row: continue
        loss=-sum((-1)**len(s) for s in subsets(row) if ok(s))
        q=row[-1]
        count=sum(1 for s in subsets(row[:-1]) if len(s)%2 and ok(s) and op(s+(q,)*3)>=D)
        assert loss==count
        mass=loss*prod((i if grid else i-2) for i in t if i not in row)
        totals[0]+=mass
        for k,h in enumerate(range(50,81,5),1):
            if (20*sum(row)<=h*max(t) if grid else prod(row)**20<=100663296**(h//5)):
                totals[k]+=mass
    return totals

z=test((37,31,29,23,19,17,13,11,7,5),10119)
assert (z[0],z[1],z[3])==(30276435555,28664236152,29688740487)
with TemporaryDirectory() as d:
    src=Path(d)/'small.cpp'
    exe=Path(d)/'small'
    src.write_text(Path('core_grid.cpp').read_text().replace('{40,80,160,320,640}','{8,10,12}').replace('M/20+1','M/4+1'))
    run(['g++','-O2','-std=c++17',str(src),'-o',str(exe)],check=True)
    lines=check_output([str(exe)],text=True).splitlines()[1:]
    assert len(lines)==9
    for line in lines:
        m,start,offset,*vals=line.split(',')
        m=int(m)
        z=test(tuple(range(m,int(start)-1,-1)),5*m//2+int(offset),True)
        expected=[z[0]*factorial(int(start)-1)/factorial(m)]+[x/z[0] for x in z[1:]]
        assert len(vals)==8 and all(abs(float(a)-b)<1e-9 for a,b in zip(vals,expected))
print('k=24 and 9 small lattice runs passed')
