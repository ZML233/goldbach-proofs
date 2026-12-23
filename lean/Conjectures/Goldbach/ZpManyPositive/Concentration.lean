import Mathlib

namespace ZpMass
open Finset

lemma density (T : Finset ℕ) (b l : ℕ → ℝ) (X a d : ℝ)
    (hX : 0 ≤ X) (ht : (T.card : ℝ) ≤ X) (ha : 0 < a) (hd : 0 < d)
    (hl : ∀ n ∈ T, 0 ≤ l n)
    (hfirst : a * X ≤ ∑ n ∈ T, (b n - l n))
    (hsecond : (∑ n ∈ T, (b n)^2) ≤ d * X) :
    let c := min (a/2) (a^2/(4*d))
    c * X ≤ ((T.filter (fun n => c ≤ b n - l n)).card : ℝ) := by
  intro c
  have hc : 0 ≤ c := by unfold c; positivity
  have hhalf : c ≤ a / 2 := min_le_left _ _
  have hsmall : c * (4*d) ≤ a^2 :=
    (le_div_iff₀ (by positivity : 0 < 4*d)).mp (min_le_right _ _)
  have hpoint (n : ℕ) (hn : n ∈ T) :
      4*d*a * (b n - l n) ≤ 4*d*a*c + a^2 * (b n)^2 +
        (if c ≤ b n - l n then 4*d^2 else 0) := by
    split
    · linarith only [sq_nonneg (a*b n - 2*d),
        mul_nonneg (by positivity : 0 ≤ 4*d*a) (hl n hn),
        show 0 ≤ 4*d*a*c by positivity]
    · rename_i h
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity : 0 ≤ 4*d*a),
        show 0 ≤ a^2 * (b n)^2 by positivity]
  have hsum := sum_le_sum hpoint
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_const, sum_const, ← mul_sum, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hcost : (T.card : ℝ) * (4*d*a*c) ≤ X * (4*d*a*(a/2)) :=
    mul_le_mul ht (mul_le_mul_of_nonneg_left hhalf (by positivity)) (by positivity) hX
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*d^2)
  linarith only [hsum, hcost, mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 4*d*a),
    mul_le_mul_of_nonneg_left hsecond (sq_nonneg a),
    mul_le_mul_of_nonneg_right hsmall (mul_nonneg hd.le hX)]

end ZpMass
