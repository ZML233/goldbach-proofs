"""Run from research/notes with stage 3 and 4 CSVs."""
import csv
from statistics import median

def rows(name):
    with open(name,encoding="utf-8-sig") as f:
        return [{k:float(v) for k,v in r.items()} for r in csv.DictReader(f)]

data=rows("crossing6.csv")
ref={r["N"]:r for r in rows("block6.csv")}
assert len(data)==len(ref)==450 and {r["N"] for r in data}==set(ref)
for r in data:
    p=ref[r["N"]]
    assert p["Y"]==r["Y"] and p["leaves"]==r["leaves"]
    assert abs(r["tail"]-r["expanded"])<1e-9
    assert abs(r["tail"]-p["B"]*(p["direct"]+p["deep"]))<1e-9
    assert abs(r["tail"]/r["b1"]-r["band_model"]+r["band_actual"]-r["rest"])<1e-9
    assert 0<=r["mixed"]<=r["points"]
print("samples",len(data),"pointwise tests",int(sum(r["points"] for r in data)))
print("both parities",int(sum(r["mixed"] for r in data)))
for k in ("band_model","band_actual","rest"):
    print(k,"median",median(r[k] for r in data),"max",max(r[k] for r in data))
print("band populated",sum(r["band_model"]>0 for r in data))
print("deficit positive",sum(r["band_model"]>r["band_actual"] for r in data))
