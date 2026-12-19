import QuarterMean15
namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

def energy15 (J : Finset ℕ) (x : ℕ → ℝ) := ∑ n ∈ J, (x n)^2

theorem cross15 (J : Finset ℕ) (x y : ℕ → ℝ) :
    energy15 J (fun n => x n - y n) =
      energy15 J x + energy15 J y - 2 * ∑ n ∈ J, x n * y n := by
  unfold energy15
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

def row15 (N : ℕ) (n : ℕ) :=
  (odd15 N n - even15 N n) * Real.log (N-n : ℕ)

theorem diagonal15 (N : ℕ) (m : ℝ) :
    let I := (Icc 1 N).filter fun n => (N-n).Prime
    (actual15 N (odd15 N) - actual15 N (even15 N) - m)^2 =
      (∑ n ∈ I, (row15 N n)^2) +
      (∑ n ∈ I, ∑ j ∈ I.erase n, row15 N n * row15 N j)
      - 2*m*(∑ n ∈ I, row15 N n) + m^2 := by
  intro I
  have hs : actual15 N (odd15 N) - actual15 N (even15 N) =
      ∑ n ∈ I, row15 N n := by
    unfold actual15
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun n _ => (sub_mul _ _ _).symm
  have h : (∑ n ∈ I, (row15 N n)^2) +
      (∑ n ∈ I, ∑ j ∈ I.erase n, row15 N n * row15 N j) =
      (∑ n ∈ I, row15 N n)^2 := by
    rw [← sum_add_distrib, pow_two, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum, pow_two]
    exact add_sum_erase I (fun j => row15 N i * row15 N j) hi
  rw [hs,h]
  ring

theorem squeeze15 {l u x c δ a b : ℝ}
    (hl : l ≤ x) (hu : x ≤ u) (ha : c - δ ≤ l - a) (hb : u - b ≤ c + δ) :
    (x-c)^2 ≤ 2*δ^2 + 2*(a^2+b^2) := by
  rcases le_total x c with h|h
  · have ht : 0 ≤ (δ-a-(c-x))*(δ-a+(c-x)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (δ+a),sq_nonneg b]
  · have ht : 0 ≤ (δ+b-(x-c))*(δ+b+(x-c)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (δ-b),sq_nonneg a]

theorem exceptions15 (J : Finset ℕ) (x : ℕ → ℝ) {c ε τ : ℝ}
    (hc : |c| ≤ ε) (ht : ε ≤ τ) :
    ((J.filter fun n => τ ≤ |x n|).card : ℝ) * (τ-ε)^2 ≤
      energy15 J (fun n => x n - c) := by
  let E := J.filter fun n => τ ≤ |x n|
  calc
    _ = ∑ _n ∈ E, (τ-ε)^2 := by simp [E]
    _ ≤ ∑ n ∈ E, (x n - c)^2 := by
      apply sum_le_sum
      intro n hn
      have h : τ ≤ |x n| := (mem_filter.mp hn).2
      have hs : τ-ε ≤ |x n-c| := by linarith [abs_sub_abs_le_abs_sub (x n) c]
      simpa only [sq_abs] using pow_le_pow_left₀ (sub_nonneg.mpr ht) hs 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem gaps15 :
    (0.01203679 - 0.000119 : ℝ)^2 > 0.00014203 ∧
    (0.00736699 - 0.000119 : ℝ)^2 > 0.00005253 ∧
    (0.0011 : ℝ)*(0.03076+0.077029430) < 0.000119 := by norm_num

end
end QuarterFifth.Dyadic11
