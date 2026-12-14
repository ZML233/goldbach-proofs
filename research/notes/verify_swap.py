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
a,b=read('swap.csv'),read('prefix.csv')
assert a.keys()==b.keys()
for n,r in a.items():
    for k in ('B','cores','group'):assert abs(r[k]-b[n][k])<tol
    assert abs(r['pair_B']-b[n]['pair_mass'])<tol
    assert abs(r['pair_direct']-r['pair_swap'])<tol
    assert abs(r['rough']-r['removed']-r['pair_swap'])<tol
    assert abs(r['rough_model']-r['removed_model']-r['pair_B'])<tol
    assert r['group']<=r['pair_loss']+r['rest_loss']+tol
    assert r['pair_loss']<=r['base_loss']+r['extra_loss']+tol
    assert abs(r['group']-r['all_excess'])<=r['all_base_abs']+tol
    assert r['all_excess']+tol>=r['removed_total']-r['removed_expected']
print('450 direct, switched and grouped comparisons passed')
report(a,'pair_loss rest_loss group all_excess all_base_abs removed_total removed_expected')
