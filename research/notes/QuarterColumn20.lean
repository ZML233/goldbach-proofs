import Conjectures.Goldbach.RoughCenteredUnitCovarianceAtOverlappingModuli

namespace QuarterFifth.Column20
open Finset
noncomputable section

def center (N D u v : ℕ) : ℝ :=
  (if u*v ≡ N [MOD D] then 1 else 0) -
  (if v.Coprime D then 1 / (D.totient : ℝ) else 0)

theorem coprimePeriod (D E N u w : ℕ) (hD : 0 < D) (hE : 0 < E)
    (hd : N.Coprime D) (he : N.Coprime E)
    (hu : u.Coprime D) (hw : w.Coprime E) (h : D.Coprime E) :
    ∑ v ∈ range (D.lcm E), center N D u v * center N E w v = 0 := by
  have H := (Conjectures.Goldbach.RoughCenteredUnitCovarianceAtOverlappingModuli
    D E N u w hD hE hd he hu hw).1
  have hone : u % 1 = w % 1 := by omega
  simpa [center, h.gcd_eq_one, Nat.ModEq, hone] using H

/-- The outer absolute value is taken separately for every column. -/
theorem adaptive (Q D : Finset ℕ) (r a t : ℕ → ℕ → ℝ)
    (ha : ∀ q ∈ Q, ∀ d ∈ D, |a q d| ≤ t q d) :
    ∑ q ∈ Q, |∑ d ∈ D, a q d * r q d| ≤
      ∑ q ∈ Q, ∑ d ∈ D, t q d * |r q d| := by
  apply sum_le_sum
  intro q hq
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha q hq d hd) (abs_nonneg _)

theorem powerRoom : (0.39 : ℝ) < (1-0.2)*0.49 ∧
    2*(0.194 : ℝ) < 0.39 ∧ (0.09 : ℝ) < 0.8*0.98 := by norm_num

#print axioms coprimePeriod
#print axioms adaptive
#print axioms powerRoom
end
end QuarterFifth.Column20

