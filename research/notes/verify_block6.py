"""Cross-check first-crossing recursion against the direct row enumeration."""
import csv
from statistics import median

def rows(name):
    with open(name,encoding="utf-8-sig") as f:
        return [{k:float(v) for k,v in r.items()} for r in csv.DictReader(f)]

data=rows("block6.csv")
ref={r["N"]:r for r in rows("net6.csv") if r["w"]==7}
assert len(data)==len(ref)==450 and {r["N"] for r in data}==set(ref)
err=[]
for r in data:
    n=r["N"]
    assert 0<r["B"] and abs(r["B"]-ref[n]["B"])<1e-9
    assert r["max_m"]*(r["Y"]+1)<=n and r["Y"]==r["D"]
    assert min(r[k] for k in ("odd_model","odd_actual","even_model","even_actual"))>=0
    tail=r["direct"]+r["deep"]
    assert abs(tail-(r["odd_actual"]-r["odd_model"]+r["even_model"]-r["even_actual"]))<1e-9
    assert abs(r["net"]-r["small"]-tail)<1e-9
    err.append(abs(r["net"]-ref[n]["net"]))
assert max(err)<1e-9
print("rows",len(data),"max net discrepancy",max(err))
for k in ("small","direct","deep","net","odd_model","even_model","leaves"):
    v=[abs(r[k]) for r in data]
    print(k,"median abs",median(v),"max abs",max(v),"nonzero",sum(x>1e-9 for x in v))
print("opposite signs",sum(r["direct"]*r["deep"]<0 for r in data))
print("tail median abs",median(abs(r["direct"]+r["deep"]) for r in data))

# Exponent and constant checks only. log(1+u) <= u for u >= 0.
from fractions import Fraction as F
b=F("0.499999994")
alpha=b-F("0.4")
beta=F("0.1000001")
assert 5*(b-F("0.2")-beta)+alpha>1
assert 5*beta>1-b
assert beta+2*F("0.15")<F("0.41")
assert 36*(beta-alpha)/alpha<F("0.00004")
assert F("0.07145")+F("0.00004")<F("0.0715")
print("rational exponent and budget checks passed")
