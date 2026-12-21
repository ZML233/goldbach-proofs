import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs
import Conjectures.TwinPrimes.OddtwinBoxDoubleAuxiliary.Tail

namespace Hat
open EightSecondProof Finset

open scoped Classical

private lemma powers_le_tail (K : ℝ) (x y : Multiset ℕ)
    (h : ¬ ((8 : ℝ) ^ x.card ≤ K ∧ (8 : ℝ) ^ y.card ≤ K)) :
    (2 : ℝ) ^ x.card * 8 ^ y.card ≤ BoxDual.tail K x y := by
  unfold BoxDual.tail
  by_cases hy : (8 : ℝ) ^ y.card ≤ K
  · have hx : K < (8 : ℝ) ^ x.card := lt_of_not_ge fun hx => h ⟨hx, hy⟩
    rw [ite_eq_left hx, ite_eq_right (not_lt.mpr hy), add_zero]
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
  · rw [ite_eq_left (lt_of_not_ge hy), mul_comm ((2 : ℝ) ^ x.card)]
    exact le_add_of_nonneg_left (by split <;> positivity)


private lemma powers_rev_le_tail (K : ℝ) (x y : Multiset ℕ)
    (h : ¬ ((8 : ℝ) ^ x.card ≤ K ∧ (8 : ℝ) ^ y.card ≤ K)) :
    (8 : ℝ) ^ x.card * 2 ^ y.card ≤ BoxDual.tail K x y := by
  rw [mul_comm]
  have ht : BoxDual.tail K x y = BoxDual.tail K y x := by unfold BoxDual.tail; rw [add_comm]
  rw [ht]
  exact powers_le_tail K y x (fun h' => h ⟨h'.2,h'.1⟩)

lemma Growth.f_bound {f : ℕ → Multiset ℕ → ℝ} {W : Mark} (hb : Growth f W)
    (n : ℕ) (m : Multiset ℕ) : |f n m| ≤ 6 * (8 : ℝ)^m.card := by
  rcases hb with h | h
  · exact (h.1 n m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) _) (by norm_num))
  · exact h.1 n m

lemma Growth.W_bound {f : ℕ → Multiset ℕ → ℝ} {W : Mark} (hb : Growth f W)
    (n : ℕ) {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |W n deg S| ≤ (8 : ℝ)^S.card := by
  rcases hb with h | h
  · exact h.2.1 n deg S
  · exact (h.2 n deg S).trans (one_le_pow₀ (by norm_num))

lemma Z_clip_eq (W : Mark) (K : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hm : (8 : ℝ)^m.card ≤ K) : Z (clip W K) n m = Z W n m := by
  have hle (S : Finset ↥(mLabels m)) : (8 : ℝ)^S.card ≤ K := by
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) ?_).trans hm
    simpa only [Fintype.card_coe, card_mLabels] using card_le_univ S
  simp only [Z, clip, hle, ↓reduceIte]

private lemma Z_unit_bound (W : Mark) (n : ℕ) (m : Multiset ℕ)
    (h : ∀ S : Finset ↥(mLabels m), |W n (fun x : ↥(mLabels m) => x.1.1) S| ≤ 1) :
    |Z W n m| ≤ (2 : ℝ)^m.card := by
  unfold Z
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S : Finset ↥(mLabels m), (1 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] using h S
    _ = (2 : ℝ)^m.card := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
        nsmul_eq_mul, mul_one]
      norm_cast

theorem abs_sub_le (f : ℕ → Multiset ℕ → ℝ) (W : Mark) (hb : Growth f W)
    (n : ℕ) (K : ℝ) (x y : Multiset ℕ) :
    |f n x * Z W n y - (if (8 : ℝ)^x.card ≤ K then f n x else 0) * Z (clip W K) n y| ≤
      12 * BoxDual.tail K x y := by
  by_cases h : (8 : ℝ)^x.card ≤ K ∧ (8 : ℝ)^y.card ≤ K
  · rw [ite_eq_left h.1, Z_clip_eq W K n y h.2, sub_self, abs_zero]
    simp [BoxDual.tail, not_lt.mpr h.1, not_lt.mpr h.2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have aux (A B : ℝ) (hA : 0 ≤ A)
      (hf : |f n x| ≤ 6 * A) (hz : |Z W n y| ≤ B) (hc : |Z (clip W K) n y| ≤ B)
      (ht : A * B ≤ BoxDual.tail K x y) :
      |f n x| * |Z W n y| +
        |if (8 : ℝ)^x.card ≤ K then f n x else 0| * |Z (clip W K) n y| ≤
        12 * BoxDual.tail K x y := by
    have hf' : |if (8 : ℝ)^x.card ≤ K then f n x else 0| ≤ 6 * A := by
      split
      · exact hf
      · rw [abs_zero]
        positivity
    refine (add_le_add (mul_le_mul hf hz (abs_nonneg _) (by positivity))
      (mul_le_mul hf' hc (abs_nonneg _) (by positivity))).trans ?_
    rw [show 6 * A * B + 6 * A * B = 12 * (A * B) by ring]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  rcases hb with ⟨hf,_,hz⟩ | ⟨hf,hw⟩
  · refine aux (2^x.card) (8^y.card) (by positivity) (hf n x) ?_ (hz K n y)
      (powers_le_tail K x y h)
    rw [← Z_clip_eq W ((8 : ℝ)^y.card) n y le_rfl]
    exact hz _ n y
  · refine aux (8^x.card) (2^y.card) (by positivity) (hf n x)
      (Z_unit_bound W n y (hw n (fun x : ↥(mLabels y) => x.1.1))) ?_
      (powers_rev_le_tail K x y h)
    refine Z_unit_bound (clip W K) n y fun S => ?_
    unfold clip
    split
    · exact hw n (fun x : ↥(mLabels y) => x.1.1) S
    · norm_num

end Hat
