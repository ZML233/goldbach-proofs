"""Verify exact and simulated mass files, then analyze stage-one measurements."""
from pathlib import Path
from csv import DictReader,writer
from math import sqrt
from exact_mass import level
import sys
def rows(name):
    with Path(__file__).with_name(name).open(encoding="utf-8-sig") as f:
        return list(DictReader(f))
small=rows('tail.csv')
assert len(small)==120
samples={int(r['k']):r for r in rows('mass_sample.csv')}
for k,r in samples.items():
    z=int(r['z'])
    assert (z-1)**5<=6<<k<z**5
for f in ('exact_mass.csv','exact_wide.csv'):
    for r in rows(f):
        k,z,d,u,b=map(int,(r[x] for x in ['k','z','D','U_scaled','B_scaled']))
        assert level(z)==d and (z-1)**5 <= (6<<k) < z**5 and 0<u<=b
        assert (10*u>=9*b)==(r['ge90']=='True') and (100*u>=83*b)==(r['ge83']=='True')
        assert abs(u/b-float(r['ratio']))<6e-11
w=writer(sys.stdout,lineterminator='\n')
w.writerow(['cutoff','pass','max_inner_delta','max_outer_delta','fail_N'])
for j in ('60','70','80','90'):
    bad=[];du=[];dv=[]
    for r in small:
        u=1-float(r['tail_mass_50']); uv=1-float(r['tail_mass_'+j])
        eu=float(r['delta'])**2-float(r['tail_energy_50'])
        ev=float(r['tail_energy_50'])-float(r['tail_energy_'+j])
        assert eu>=-2e-10 and ev>=-2e-10
        du.append(sqrt(max(eu,0)/u))
        dv.append(sqrt(max(ev,0)/(uv-u)) if uv>u else 0)
        if not (u>=.70 and uv>=.90 and du[-1]<=.04 and dv[-1]<=.14): bad.append(r['N'])
    w.writerow([j,len(small)-len(bad),max(du),max(dv),' '.join(bad)])
