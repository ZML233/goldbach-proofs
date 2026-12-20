import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Parameters

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


variable {m X : ℕ}

def flip_sum (X : ℕ) (a : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m,
    (((T m (Real.log X) i).filter (fun p =>
      side X (mult a) * side X (mult (Function.update a i p)) = -1)).card:ℝ) /
      ((T m (Real.log X) i).card:ℝ)

lemma flip_le (a : Fin m → ℕ) (X : ℕ) : flip_sum X a ≤ (m:ℝ) := by
  have hu : (m:ℝ) = ∑ _ : Fin m, (1:ℝ) := by simp
  rw [hu]
  apply sum_le_sum
  intro i _
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)

lemma flip_zero {a : Fin m → ℕ} (h1 : 0.01 ≤ score X (mult a) true)
    (h2 : 0.01 ≤ score X (mult a) false) : flip_sum X a = 0 := by
  have hz : side X (mult a) = 0 := by simp [side,h1,h2]
  simp [flip_sum,hz]

lemma flip_total (m X : ℕ) :
    (∑ a ∈ box m (Real.log X), flip_sum X a) ≤
      (((bad m X true).card:ℝ) + ((bad m X false).card:ℝ)) * (m:ℝ) := by
  rw [add_mul,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,bad,bad,
    sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hu := flip_le a X
  split_ifs with h1 h2 h3
  · linarith [Nat.cast_nonneg (α:=ℝ) m]
  · simpa using hu
  · simpa using hu
  · rw [flip_zero (le_of_not_gt h1) (le_of_not_gt h3),add_zero]

lemma flip_avg {ε : ℝ} (hε : 0 < ε)
    (ht : 20 * ((bad m X true).card:ℝ) ≤ ((box m (Real.log X)).card:ℝ))
    (hf : 20 * ((bad m X false).card:ℝ) ≤ ((box m (Real.log X)).card:ℝ)) :
    (∑ a ∈ box m (Real.log X), flip_sum X a) /
      (((box m (Real.log X)).card:ℝ) * (m:ℝ)) ≤ 0.10 + ε := by
  have hnn : 0 ≤ ((box m (Real.log X)).card:ℝ) * (m:ℝ) := by positivity
  rcases hnn.eq_or_lt with h|h
  · rw [← h,div_zero]
    positivity
  · apply le_trans _ (le_add_of_nonneg_right hε.le)
    rw [div_le_iff₀ h, ← mul_assoc]
    exact (flip_total m X).trans (mul_le_mul_of_nonneg_right
      (by linarith only [ht,hf]) (Nat.cast_nonneg _))

end ProductiveT70
