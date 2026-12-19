import QuarterEnvelope15
namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

/-- Divisor form of a rational-frequency sum. The input u is the
Möbius sign on the complementary divisor. -/
def arcCoeff15 (D : Finset ℕ) (u : ℕ → ℝ) (m : ℕ) :=
  ∑ d ∈ D, if d ∣ m then u d * d else 0

theorem arcSwap15 (I D : Finset ℕ) (u f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ I, f n * arcCoeff15 D u (N-n) =
      ∑ d ∈ D, u d * d * ∑ n ∈ I with d ∣ N-n, f n := by
  unfold arcCoeff15
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  split <;> ring

/-- r d is the expected mass fraction in the single class N mod d.
No loss of a factor phi(q) from bounding frequencies separately. -/
theorem arcBound15 (I D : Finset ℕ) (u f r : ℕ → ℝ) (N : ℕ)
    {W E Q : ℝ}
    (hu : ∀ d ∈ D, |u d| ≤ 1) (hd : ∀ d ∈ D, (d : ℝ) ≤ Q)
    (hap : ∀ d ∈ D, |(∑ n ∈ I with d ∣ N-n, f n) - r d * W| ≤ E) :
    |(∑ n ∈ I, f n * arcCoeff15 D u (N-n)) -
      (∑ d ∈ D, u d * d * r d) * W| ≤ D.card * (Q * E) := by
  rw [arcSwap15, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro d h
  rw [mul_assoc (u d * d) (r d) W, ← mul_sub,abs_mul,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d)]
  apply mul_le_mul _ (hap d h) (abs_nonneg _) ((Nat.cast_nonneg d).trans (hd d h))
  exact (mul_le_of_le_one_left (Nat.cast_nonneg d) (hu d h)).trans (hd d h)

theorem parentGap15 (t x y z δ : ℝ) (hs : t ≤ 0.09 + δ)
    (h : 0.410000001 - δ ≤ t+x+y+z) (hx : x ≤ z) (hy : y ≤ z)
    (hd : δ ≤ 0.0000000001) : 2*(4/75 + 0.0000000001) ≤ z := by
  linarith

theorem arcPowers15 :
    let k : ℝ := 4/75
    let w : ℝ := 0.12
    2*k+w < 1 ∧ 1/2 + 3*k + 2*w < 1 ∧ k < w/2 ∧
    0.05 < k ∧ k < 0.06 - 0.0000000001 ∧
    3-k-2 = 71/75 ∧ (13/5 : ℝ)-2 < 71/75 := by
  norm_num

end
end QuarterFifth.Dyadic11
