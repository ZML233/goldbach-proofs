import Conjectures.Erdos.P114.M0013
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
open Finset
namespace EHP.Certificates
structure AveragedInterpolationRow where
  k : ℕ
  M : ℕ
  A : ℚ
  s : ℚ
  H : ℚ
  γ : ℚ
  r : ℚ
  v : ℚ
  B : ℚ
  denominator : ℕ
  upperRoots : Array ℕ
  upperLow : Array ℕ
  partitions : Array (List ℕ)
namespace AveragedInterpolationRow
def mass (w : AveragedInterpolationRow) : ℚ := 1000*w.A/433
def secondMoment (w : AveragedInterpolationRow) (n : ℕ) : ℚ :=
  w.A^2+(w.mass-w.A)*((w.mass+w.A)/(((n-w.k:ℕ):ℚ)-1))
def root (w : AveragedInterpolationRow) (i : ℕ) : ℚ :=
  (w.upperRoots[i]?.getD 0:ℚ)/(w.denominator:ℚ)
def low (w : AveragedInterpolationRow) (j : ℕ) : ℚ :=
  (w.upperLow[j]?.getD 0:ℚ)/(w.denominator:ℚ)
def blocks (w : AveragedInterpolationRow) (j : ℕ) : List ℕ :=
  w.partitions[j]?.getD []
def validBlocks (M j : ℕ) : List ℕ → Bool
  | [] => true
  | l::ls => decide (0<l ∧ l≤M+j) && validBlocks M (j+l) ls
def high (w : AveragedInterpolationRow) (n i : ℕ) : ℚ :=
  (Nat.fast_choose n i:ℚ)/(Nat.fast_choose (n-w.k) i:ℚ)*w.root i
def coeffBound (w : AveragedInterpolationRow) (n j : ℕ) : ℚ :=
  if j<w.k then w.low j else w.high n (n-j)
def sliceBound (w : AveragedInterpolationRow) (n j : ℕ) : ℚ :=
  let l := (w.blocks j).headD 0
  let bs := (w.blocks j).drop 1
  w.s^l*(2*w.s)^bs.sum/((l.factorial:ℚ)*((bs.map Nat.factorial).prod:ℚ))*
      ((n.descFactorial w.k:ℚ)*w.B)/(j.factorial:ℚ)+
    ∑ i∈range (n-w.k+1), w.high n i*(Nat.fast_choose (n-i) j:ℚ)*w.H^(n-i-j)
def tail (w : AveragedInterpolationRow) (j : ℕ) : ℚ :=
  ∑ t∈range (w.k-1-j), (Nat.fast_choose (t+1+j) j:ℚ)*w.low (t+1+j)*w.H^(t+1)
def validBounds (w : AveragedInterpolationRow) (n : ℕ) : Prop :=
  let m := n-w.k
  let S := 1000*w.A/433
  let D := (S+w.A)/((m:ℚ)-1)
  let P (t : ℕ) := if t=1 then 0 else w.A^t+(S-w.A)*D^(t-1)
  let cost := ((m:ℚ)*w.H^2/w.s+2*S+4/5)/(157/50)
  28≤n ∧ 7≤w.k ∧ w.k+5≤n ∧ 0<w.A ∧ 0<w.s ∧ 0<w.H ∧ 0<w.γ ∧ w.γ<1 ∧
  0<w.r ∧ 0≤w.v ∧ 0≤w.B ∧
  (4/5:ℚ)≤(2*(913/1000:ℚ)-(17/10:ℚ)*(m:ℚ)/(w.k:ℚ)^2)*w.A ∧
  (w.M:ℚ)-1<(m:ℚ)-w.k-1-cost/((1-w.γ)*w.H) ∧
  1≤w.root 0 ∧ 0≤w.root 1 ∧
  (∀ j : Fin (m-1), let i := (j:ℕ)+2
    min ((Nat.fast_choose m i:ℚ)*(S/(m:ℚ))^i)
      ((∑ l∈range i, w.root l*P (i-l))/(i:ℚ))≤w.root i) ∧
  w.s^2+w.H^2≤w.v^2 ∧
  ((∑ i∈range (m+1), w.root i*w.v^(m-i))≤w.B ∨
    (w.v+S/(m:ℚ))^m≤w.B ∨ (w.v^2+P 2/(m:ℚ))^m≤w.B^2) ∧
  (∀ j : Fin w.k, let b := w.blocks j
    b≠[] ∧ (j:ℕ)+b.sum=w.k ∧ validBlocks w.M j b=true) ∧
  (∀ i : Fin (w.k-1), let j := (i:ℕ)
    w.sliceBound n (j+1)+2*w.sliceBound n j/(w.γ*w.H*(j+1:ℕ))+
      2*w.tail (j+1)≤w.low (j+1))
def leadingDominates (w : AveragedInterpolationRow) (n : ℕ) : Prop :=
  (∑ j∈range (n-1), (j+1:ℕ)*w.coeffBound n (j+1)*w.r^j)<(n:ℚ)*w.r^(n-1)
def valueSumSmall (w : AveragedInterpolationRow) (n : ℕ) : Prop :=
  (∑ j∈range (n-1), (1-((j+1:ℕ):ℚ)/(n:ℚ))*w.coeffBound n (j+1)*w.r^(j+1))<1
def dilationError (w : AveragedInterpolationRow) (n : ℕ) (a : ℚ) (i : ℕ) : ℚ :=
  let f := ((n-i:ℕ):ℚ)/(n:ℚ)
  if i≤n-w.k then
    w.root i*|f*((Nat.fast_choose n i:ℚ)/(Nat.fast_choose (n-w.k) i:ℚ))-a^i|
  else f*w.coeffBound n (n-i)
def productDominates (w : AveragedInterpolationRow) (n : ℕ) (a : ℚ) : Prop :=
  let c := (a/w.r*w.A)^2
  let X := (a/w.r)^2*w.secondMoment n
  0<a ∧ c≤1 ∧ (∑ i∈range n, w.dilationError n a i/w.r^i)<(1-c)*(1+c-X)
instance (w : AveragedInterpolationRow) (n : ℕ) : Decidable (w.validBounds n) := by
  unfold validBounds
  infer_instance
instance (w : AveragedInterpolationRow) (n : ℕ) : Decidable (w.leadingDominates n) := by
  unfold leadingDominates
  infer_instance
instance (w : AveragedInterpolationRow) (n : ℕ) : Decidable (w.valueSumSmall n) := by
  unfold valueSumSmall
  infer_instance
instance (w : AveragedInterpolationRow) (n : ℕ) (a : ℚ) : Decidable (w.productDominates n a) := by
  unfold productDominates
  infer_instance
end AveragedInterpolationRow
end EHP.Certificates
