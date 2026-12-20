import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset
namespace EHP.Certificates
structure CollinearMomentRow where
  threshold : ℚ
  scale : ℚ
  radius : ℚ
  energy : ℚ
  denominator : ℕ
  coefficients : Array ℕ
  dilatedCoefficients : Array ℕ
  smallMoments : Array ℕ
  largeMoments : Array ℕ
namespace CollinearMomentRow
def entry (w : CollinearMomentRow) (a : Array ℕ) (j : ℕ) : ℚ :=
  (a[j]?.getD 0 : ℚ) / (w.denominator : ℚ)
def cap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  if j=1 then (if large then (n:ℚ) else w.threshold)
  else w.entry (if large then w.dilatedCoefficients else w.coefficients) j
def moment (w : CollinearMomentRow) (large : Bool) (j : ℕ) : ℚ :=
  w.entry (if large then w.largeMoments else w.smallMoments) j
def derivativeCap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  ((n-j:ℕ):ℚ) / (n:ℚ) * w.cap n large (n-j)
def amplitude (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  (1-(j:ℚ)/(n:ℚ)) * w.cap n large j
def newtonMajorizes (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) : Prop :=
  ∀ t : Fin N, let k := (t:ℕ)+1
    let D := w.derivativeCap n large
    let M := w.moment large
    (k:ℚ)*D k + (∑ j∈range (k-1), D (j+1)*M (k-(j+1))) ≤ M k
def valid (w : CollinearMomentRow) (n : ℕ) : Prop :=
  3≤n ∧ 0<w.denominator ∧ 0<w.threshold ∧ 0<w.scale ∧
  (n:ℚ)*w.scale^(n-1)≤w.threshold ∧ 0<w.radius ∧ 0≤w.energy ∧
  (∀ i : Fin (n-2), let j := (i:ℕ)+2
    w.cap n false j / w.scale^(n-j) ≤ w.cap n true j) ∧
  w.newtonMajorizes n false (2*n) ∧ w.newtonMajorizes n true n ∧
  (∑ i∈range (n-1), w.derivativeCap n true (n-1-i)*w.radius^i) < w.radius^(n-1) ∧
  (∑ j∈range (n-1-1), w.derivativeCap n true (n-1-(j+1))^2) ≤ w.energy^2 ∧
  ((∑ j∈Ico 1 n, ∑ k∈Ico 1 n,
    w.amplitude n false j * w.amplitude n false k * w.moment false (j+k)) +
    (∑ j∈Ico 1 n, w.amplitude n false j*w.moment false j)^2 / ((n:ℚ)-1) < 2) ∧
  (∑ j∈Ico 2 n, w.amplitude n true j *
    (w.moment true (j-1)+w.moment true (j+1)+
     w.energy*(1+(w.radius+1)^2*w.radius^(j-1)/4))) <
    ((n:ℚ)-1)*(((n:ℚ)-1)-w.moment true 2)
instance (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) :
    Decidable (w.newtonMajorizes n large N) := by unfold newtonMajorizes; infer_instance
instance (w : CollinearMomentRow) (n : ℕ) : Decidable (w.valid n) := by
  unfold valid
  infer_instance
end CollinearMomentRow
end EHP.Certificates
