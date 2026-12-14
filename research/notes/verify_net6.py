"""Run in research/notes after generating net6.csv."""
import csv
from statistics import median

def rows(name):
    with open(name, encoding="utf-8-sig") as f:
        return [{k: float(v) for k, v in row.items()} for row in csv.DictReader(f)]

groups = {r["N"]: r for r in rows("group.csv")}
data = rows("net6.csv")
old = rows("layers6.csv")
assert len(data) == len(old) == 2700
assert {(r["N"],r["w"]) for r in data} == {
    (n,w) for n in groups for w in (7,11,17,23,31,43)}
tol = 1e-9
for r,b in zip(data,old):
    for k,v in b.items():
        assert abs(r["positive_by_qt" if k=="positive_by_t" else k]-v)<tol
    g = groups[r["N"]]
    assert abs(r["net"]+g["actual"]-1)<tol
    assert abs(r["signed"]-r["removed_actual"]+r["removed_model"])<tol
    assert abs(r["net"]-r["signed"])<=r["pre_abs"]+tol
    for key in ("by_t","J"):
        assert max(r["signed"],0)<=r[key]+tol
        assert r[key]<=r["positive_by_qt"]+tol
print("w, median J/B, median T/B, median signed/B, T<J, T>J, J>signed")
for w in (7,11,17,23,31,43):
    a=[r for r in data if r["w"]==w]
    print(w, *(round(median(r[k] for r in a),9) for k in ("J","by_t","signed")),
          *(sum(r[x]+tol<r[y] for r in a) for x,y in
            (("by_t","J"),("J","by_t"),("signed","J"))))
