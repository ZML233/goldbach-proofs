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
a,b,ap=read('first.csv'),read('group.csv'),read('group_ap.csv',12)
assert a.keys()==b.keys() and ap.keys()<=a.keys()
for n,r in a.items():
    assert abs(r['B']-b[n]['B'])<tol
    assert abs(r['group']-b[n]['group_deficit'])<tol
    assert r['group']<=r['split']+tol
    assert r['large_pos']<=r['large_abs']+tol
    if n in ap:
        for k,t in [('small_abs','abs_below_D'),('large_abs','abs_at_or_above_D')]:
            assert abs(r[k]-ap[n][t])<1e-8
report(a,'group small_abs large_abs small_pos large_pos split above_sqrt_abs')
print('absolute total > .17',sum(r['small_abs']+r['large_abs']>.17 for r in a.values()))
