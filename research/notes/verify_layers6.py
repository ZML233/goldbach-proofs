"""Run after check_layers6, from research/notes. Keep assertions enabled."""
import csv
from statistics import median
def read(path):
    with open(path,encoding="utf-8-sig") as f:
        return [{k:float(x) for k,x in r.items()} for r in csv.DictReader(f)]
a=read('layers6.csv')
b={r['N']:r for r in read('swap.csv')}
cuts=[7,11,17,23,31,43]
assert len(a)==2700 and len(b)==450
data={(r['N'],r['w']):r for r in a}
eps=1e-9
for n,s in b.items():
    last=float("inf")
    for w in cuts:
        r=data[n,w]
        assert abs(r['B']-s['B'])<eps and abs(r['G']-s['group'])<eps
        assert abs(r['J']-r['G'])<=r['pre_abs']+eps
        assert r['J']<=r['positive_by_t']+eps
        assert r['removed_model']<=last+eps
        last=r['removed_model']
        if w==7:
            for k,l in [('J','all_excess'),('pre_abs','all_base_abs'),('removed_model','removed_expected'),('removed_actual','removed_total')]:
                assert abs(r[k]-s[l])<eps
        if w==43:assert r['removed_actual']==r['removed_model']==r['J']==0
print('450 x 6 checks passed. Columns: cutoff, med J, max J, med pre_abs, med V, med positive_by_t')
for w in cuts:
    def col(k):return [data[n,w][k] for n in b]
    print(w,median(col('J')),max(col('J')),median(col('pre_abs')),median(col('removed_model')),median(col('positive_by_t')))
