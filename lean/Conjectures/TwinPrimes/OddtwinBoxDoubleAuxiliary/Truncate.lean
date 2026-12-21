import Conjectures.TwinPrimes.OddtwinBoxDoubleAuxiliary.Group
import Conjectures.TwinPrimes.OddtwinBoxDoubleAuxiliary.Tail

namespace BoxDual

open scoped Classical

private lemma powers_le_tail (K : ℝ) (x y : Multiset ℕ)
    (h : ¬ ((8 : ℝ) ^ x.card ≤ K ∧ (8 : ℝ) ^ y.card ≤ K)) :
    (2 : ℝ) ^ x.card * 8 ^ y.card ≤ tail K x y := by
  unfold tail
  by_cases hy : (8 : ℝ) ^ y.card ≤ K
  · have hx : K < (8 : ℝ) ^ x.card := lt_of_not_ge fun hx => h ⟨hx, hy⟩
    rw [if_pos hx, if_neg (not_lt.mpr hy), add_zero]
    have hyx : y.card ≤ x.card := by
      by_contra! hxy
      exact (not_le.mpr hx) ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hxy.le).trans hy)
    calc
      (2 : ℝ) ^ x.card * 8 ^ y.card =
          2 ^ x.card * 2 ^ y.card * 4 ^ y.card := by
            rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, mul_assoc]
      _ ≤ 2 ^ x.card * 2 ^ y.card * 4 ^ x.card :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hyx) (by positivity)
      _ = 8 ^ x.card * 2 ^ y.card := by
            rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, mul_right_comm]
  · rw [if_pos (lt_of_not_ge hy), mul_comm ((2 : ℝ) ^ x.card)]
    exact le_add_of_nonneg_left (by split <;> positivity)

theorem abs_sub_le (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (K : ℝ)
    (f : Multiset ℕ → ℝ) (hl : 0 < l) (he : e < 1 / 2)
    (hb : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    (hf : ∀ m, |f m| ≤ 6 * (2 : ℝ) ^ m.card) (x y : Multiset ℕ) :
    |f x * piece l e dY R lam n y -
      (if (8 : ℝ) ^ x.card ≤ K then f x else 0) * clipped l e dY R lam n K y| ≤
      12 * tail K x y := by
  by_cases h : (8 : ℝ) ^ x.card ≤ K ∧ (8 : ℝ) ^ y.card ≤ K
  · rw [if_pos h.1, piece_eq l e dY R lam n K y h.2, sub_self, abs_zero]
    simp [tail, not_lt.mpr h.1, not_lt.mpr h.2]
  have hp : |piece l e dY R lam n y| ≤ (8 : ℝ) ^ y.card := by
    rw [piece_eq l e dY R lam n ((8 : ℝ) ^ y.card) y le_rfl]
    exact clipped_bound l e dY R lam n _ y hl he hb
  have hc := clipped_bound l e dY R lam n K y hl he hb
  have hfx : |if (8 : ℝ) ^ x.card ≤ K then f x else 0| ≤ 6 * (2 : ℝ) ^ x.card := by
    split
    · exact hf x
    · rw [abs_zero]
      positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hf x) hp (abs_nonneg _) (by positivity))
    (mul_le_mul hfx hc (abs_nonneg _) (by positivity))).trans ?_
  calc
    6 * (2 : ℝ) ^ x.card * 8 ^ y.card + 6 * 2 ^ x.card * 8 ^ y.card =
        12 * (2 ^ x.card * 8 ^ y.card) := by ring
    _ ≤ 12 * tail K x y := mul_le_mul_of_nonneg_left (powers_le_tail K x y h) (by positivity)

end BoxDual
