import Mathlib.Data.Nat.Factorial.Basic

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedAnchorDataPart00 -/
section
namespace SpectralChen.Intervals.Rows.Ordered.Anchor

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def scale : Nat := 1000000000000000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def threshold (p : Nat) := if p ≤ 1024 then 32 else 1024

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def step (p r : Nat) := (r*(p-2)+(p-2))/(p-1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def run (m a n r w : Nat) : Nat → Bool
  | 0 => decide (m=n ∧ a=r)
  | k+1 =>
    let p := w % 1048576
    let h := (w/1048576) % 1048576
    decide (n < p ∧ p ≤ threshold p*threshold p ∧ (Nat.factorial (threshold p)*h) % p = 1) &&
      run m a p (step p r) (w/1099511627776) k

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
inductive Cert : Nat → Nat → Nat → Nat → Prop where
  | part {m a n r : Nat} (w k : Nat) (h : run m a n r w k = true) :
      Cert n r m a
  | join {m a n r i z : Nat} :
      Cert n r i z → Cert i z m a → Cert n r m a

end SpectralChen.Intervals.Rows.Ordered.Anchor
end
