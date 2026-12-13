"""Read check_tail.cpp output. All inequalities here are floating point diagnostics."""
import csv
from pathlib import Path
from math import sqrt

with Path(__file__).with_name("tail.csv").open(encoding="utf-8-sig") as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 120
for percent in (50, 60, 70, 80, 90):
    direct, cut, local, kept = [], [], [], []
    for r in rows:
        t = float(r[f"tail_mass_{percent}"])
        e = float(r["delta"])**2 - float(r[f"tail_energy_{percent}"])
        assert e >= -2e-10 and 0 <= t < 1
        e = max(0, e)
        direct.append(e + t)
        local.append(sqrt(e/(1-t)))
        kept.append(1-t)
        cut.append((1-local[-1]) * (1-t))
    print(f"N^{percent/100:.1f}  direct={sum(x<=0.17**2 for x in direct)}/120"
          f"  head={sum(x>=0.83 for x in cut)}/120"
          f"  min kept={min(kept):.6f}  max local={max(local):.6f}"
          f"  min discounted={min(cut):.6f}")
