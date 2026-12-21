
/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedGridDataPart00 -/
section
namespace SpectralChen.Intervals.Rows.Ordered.Grid

def scale : Nat := 10000000000
def update (n l : Nat) := l + (2*scale + (n-1))/n
def debit (n l : Nat) := (2*scale*scale)/(n*l)
def charge (n d : Nat) := if d = 0 then (scale + (n-1))/n else 0

def run (m a c n l b w : Nat) : Nat → Bool
  | 0 => decide (n=m ∧ l=a ∧ b=c)
  | k+1 =>
    let d := w % 1024
    let t := update n l
    let z := b + charge (n+2) d - debit (n+2) t
    decide (d = 0 ∨ 1 < d ∧ d < n+2 ∧ (n+2) % d = 0) &&
    decide (z ≤ 10000000) && run m a c (n+2) t z (w/1024) k

inductive Cert : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | part {m a c n l b : Nat} (w k : Nat) (h : run m a c n l b w k = true) :
      Cert n l b m a c
  | join {n l b m a c i t z : Nat} :
      Cert n l b i t z → Cert i t z m a c → Cert n l b m a c

end SpectralChen.Intervals.Rows.Ordered.Grid
end
