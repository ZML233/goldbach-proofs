import QuarterSigned15
namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

def residual15 (N n : ℕ) := max (even15 N n - odd15 N n) 0
def aThree15 (N : ℕ) := logPrime14 N
def aFour15 (N : ℕ) := actual15 N (even15 N)
def aRest15 (N : ℕ) := actual15 N (residual15 N)
def aMatch15 (N : ℕ) := actual15 N (matched15 N (even15 N))

theorem monotoneActual15 (N : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    actual15 N f ≤ actual15 N g := by
  apply sum_le_sum
  intro n hn
  exact mul_le_mul_of_nonneg_right (h n) (Real.log_nonneg (by
    exact_mod_cast (mem_filter.mp hn).2.one_le))

theorem matchSplit15 (N : ℕ) : aRest15 N + aMatch15 N = aFour15 N := by
  unfold aRest15 aMatch15 aFour15 actual15
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [← add_mul]
  unfold residual15 matched15
  rcases le_total (odd15 N n) (even15 N n) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h),sub_add_cancel]
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),zero_add]

theorem residualBounds15 (N : ℕ) :
    aFour15 N - aThree15 N ≤ aRest15 N ∧ aRest15 N ≤ aFour15 N := by
  have h : aMatch15 N ≤ aThree15 N :=
    monotoneActual15 N (f := matched15 N (even15 N)) (g := odd15 N)
      (fun n => min_le_left _ _)
  refine ⟨by linarith only [h,matchSplit15 N],?_⟩
  apply monotoneActual15
  intro n
  apply max_le
  · exact sub_le_self _ (nonneg13 _ _ _)
  · unfold even15
    split <;> positivity

theorem meanCredit15 (J : Finset ℕ) (M₃ M₄ b : ℕ → ℝ)
    (hb : 0 < ∑ n ∈ J, b n)
    (hm : ∑ n ∈ J, M₃ n ≤ 0.03076 * ∑ n ∈ J, b n)
    (hl : 0.07566 * ∑ n ∈ J, b n ≤ ∑ n ∈ J, M₄ n)
    (hu : ∑ n ∈ J, M₄ n ≤ 0.07703 * ∑ n ∈ J, b n)
    (ha : |(∑ n ∈ J, aThree15 n) - ∑ n ∈ J, M₃ n| ≤ 0.0011 * ∑ n ∈ J, M₃ n)
    (he : |(∑ n ∈ J, aFour15 n) - ∑ n ∈ J, M₄ n| ≤ 0.0011 * ∑ n ∈ J, M₄ n) :
    0.04478 * ∑ n ∈ J, b n < ∑ n ∈ J, aRest15 n ∧
    (∑ n ∈ J, (aRest15 n - M₄ n)) < 0.000085 * ∑ n ∈ J, b n ∧
    |∑ n ∈ J, ((aThree15 n - M₃ n) - (aFour15 n - M₄ n))| <
      0.000119 * ∑ n ∈ J, b n := by
  have hr := sum_le_sum (s := J) (fun n _ => (residualBounds15 n).1)
  rw [sum_sub_distrib] at hr
  have ht := sum_le_sum (s := J) (fun n _ => (residualBounds15 n).2)
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨he1,he2⟩ := abs_le.mp he
  simp only [sum_sub_distrib]
  refine ⟨?_,?_,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith

theorem insufficient15 (J : Finset ℕ) (M₄ b : ℕ → ℝ)
    (hb : 0 < ∑ n ∈ J, b n)
    (hc : (∑ n ∈ J, (aRest15 n - M₄ n)) < 0.000085 * ∑ n ∈ J, b n) :
    ∃ n ∈ J, aRest15 n - M₄ n < 0.02942321 * b n := by
  by_contra! h
  have hh := sum_le_sum h
  rw [← mul_sum] at hh
  linarith

end
end QuarterFifth.Dyadic11
