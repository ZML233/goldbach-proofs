import Conjectures.Erdos.P114.M0013
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
open Finset EHP
namespace EHP.Certificates
structure InterpolationRow where
  k : ℕ
  A : ℚ
  s : ℚ
  H : ℚ
  γ : ℚ
  r : ℚ
  v : ℚ
  denominator : ℕ
  numerators : Array ℕ
def InterpolationRow.low (w : InterpolationRow) (j : ℕ) : ℚ :=
  (w.numerators[j]?.getD 0:ℚ)/(w.denominator:ℚ)
def InterpolationRow.tail (w : InterpolationRow) (j : ℕ) : ℚ :=
  ∑ t∈range (w.k-1-j), (Nat.fast_choose (t+1+j) j:ℚ)*w.low (t+1+j)*w.H^(t+1)
def InterpolationRow.valid (w : InterpolationRow) (n : ℕ) : Prop :=
  let k := w.k
  let m := n-k
  let S := 1000*w.A/433
  let D := (S+w.A)/((m:ℚ)-1)
  let c := (2*S+4/5)/(157/50)
  let K := interpolationSliceBound n k w.A w.s w.H w.v
  let J := interpolationCoefficientBound n k w.A w.low
  28≤n ∧ 7≤k ∧ k+5≤n ∧ 0<w.A ∧ 0<w.H ∧ w.H≤w.s ∧ 0<w.γ ∧ w.γ<1 ∧ 0<w.r ∧ 0≤w.v ∧
  (4/5:ℚ)≤(2*(913/1000:ℚ)-(17/10:ℚ)*(m:ℚ)/(k:ℚ)^2)*w.A ∧
  0<(m:ℚ)*max (1/2:ℚ) (1-2*w.H/((157/50)*w.s))-k-1-S/w.s-c/((1-w.γ)*w.H) ∧
  w.s^2+w.H^2+(w.A^2+(S-w.A)*D)/(m:ℚ)≤w.v^2 ∧
  (∀ i : Fin (k-1), let j := (i:ℕ)
    K (j+1)+2*K j/(w.γ*w.H*(j+1:ℕ))+2*w.tail (j+1)≤w.low (j+1)) ∧
  (∑ j∈range (n-1), (j+1:ℕ)*J (j+1)*w.r^j)<(n:ℚ)*w.r^(n-1) ∧
  (∑ j∈range (n-1), (1-((j+1:ℕ):ℚ)/(n:ℚ))*J (j+1)*w.r^(j+1))<1
instance (w : InterpolationRow) (n : ℕ) : Decidable (w.valid n) := by
  unfold InterpolationRow.valid
  infer_instance
end EHP.Certificates
