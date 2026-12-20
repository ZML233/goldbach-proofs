import Mathlib.Data.Rat.Cast.Order
namespace EHP.Certificates
structure DiameterCell where
  upper : ℚ
  root : ℚ
  center : ℚ
def circleCoefficient (n : ℕ) : ℚ := (1-(n:ℚ)⁻¹)/2
def DiameterCell.valid (c : DiameterCell) (n : ℕ) (L K gap a : ℚ) : Prop :=
  0≤a ∧ a≤c.upper ∧ c.upper≤4/5 ∧ 0≤c.root ∧ c.root^n≤a ∧
  0≤c.center ∧ c.center^2+c.upper^2≤1 ∧
  gap≤L*c.root+(157/25:ℚ)*(circleCoefficient n)^2*
    (max 0 (circleCoefficient n*c.center-K*c.upper))^2
instance instDecidableDiameterCellValid (c : DiameterCell) (n : ℕ) (L K gap a : ℚ) :
    Decidable (c.valid n L K gap a) := by unfold DiameterCell.valid; infer_instance
structure FiniteCircleRow where
  line : ℚ
  slope : ℚ
  gap : ℚ
  cutoff : ℚ
  tailRoot : ℚ
  cells : List DiameterCell
namespace FiniteCircleRow
def validFrom (w : FiniteCircleRow) (n : ℕ) (a : ℚ) : List DiameterCell → Bool
  | [] => decide (0≤w.tailRoot ∧ w.tailRoot^n≤a ∧ w.gap≤w.line*w.tailRoot)
  | c::cs => decide (c.valid n w.line w.slope w.gap a) && w.validFrom n c.upper cs
def valid (w : FiniteCircleRow) (n : ℕ) : Prop :=
  2≤n ∧ 0≤w.line ∧ 0≤w.slope ∧ 0<w.cutoff ∧
  w.validFrom n w.cutoff w.cells=true
instance (w : FiniteCircleRow) (n : ℕ) : Decidable (w.valid n) := by unfold valid; infer_instance
end FiniteCircleRow
end EHP.Certificates
