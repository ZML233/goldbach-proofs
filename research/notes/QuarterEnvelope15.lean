import QuarterMoment15
namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

/-- A bad signed value forces at least one large envelope error.
The deterministic bracket width is paid before squaring. -/
theorem envelope15 (J : Finset ℕ) (x a b d e : ℕ → ℝ)
    {c r τ : ℝ} (hr : |c| + r ≤ τ)
    (hl : ∀ n ∈ J, c - r + a n - e n ≤ x n)
    (hu : ∀ n ∈ J, x n ≤ c + r + b n - d n) :
    ((J.filter fun n => τ ≤ |x n|).card : ℝ) * (τ - (|c| + r))^2 ≤
      2 * (energy15 J a + energy15 J b + energy15 J d + energy15 J e) := by
  let E := J.filter fun n => τ ≤ |x n|
  let f := fun n => 2 * (a n ^ 2 + b n ^ 2 + d n ^ 2 + e n ^ 2)
  calc
    _ = ∑ _n ∈ E, (τ - (|c| + r))^2 := by simp [E]
    _ ≤ ∑ n ∈ E, f n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hj,h⟩ := mem_filter.mp hn
      unfold f
      rcases le_abs.mp h with h|h
      · have h' : τ - (|c| + r) ≤ b n - d n := by
          linarith [hu n hj,le_abs_self c]
        have hh := pow_le_pow_left₀ (sub_nonneg.mpr hr) h' 2
        nlinarith [sq_nonneg (b n + d n),sq_nonneg (a n),sq_nonneg (e n)]
      · have h' : τ - (|c| + r) ≤ e n - a n := by
          linarith [hl n hj,neg_le_abs c]
        have hh := pow_le_pow_left₀ (sub_nonneg.mpr hr) h' 2
        nlinarith [sq_nonneg (e n + a n),sq_nonneg (b n),sq_nonneg (d n)]
    _ ≤ ∑ n ∈ J, f n := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      unfold f
      positivity
    _ = _ := by simp only [f,energy15,sum_add_distrib,← mul_sum]

/-- Mean-square domination by a nonnegative divisor expansion. -/
theorem divisorEnergy15 (J D : Finset ℕ) (w t : ℕ → ℝ) {K : ℝ}
    (hw : ∀ d ∈ D, 0 ≤ w d)
    (ht : ∀ n ∈ J, (t n)^2 ≤ ∑ d ∈ D, if d ∣ n then w d else 0)
    (hc : ∀ d ∈ D, ((J.filter fun n => d ∣ n).card : ℝ) ≤ K / d) :
    energy15 J t ≤ K * ∑ d ∈ D, w d / d := by
  unfold energy15
  refine (sum_le_sum ht).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc d hd) (hw d hd)).trans_eq (by ring)

end
end QuarterFifth.Dyadic11
