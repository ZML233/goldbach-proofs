import Mathlib

theorem Conjectures.Goldbach.Hpz57aMass : (by
  classical
  exact
    ∀ (n : ℕ) (g : Fin n → Fin n → ℝ),
      (∀ i j, -1 ≤ g i j ∧ g i j ≤ 1) →
      -(n : ℝ) ≤ (∑ i, ∑ j, g i j) →
      let W := fun i => ∑ j, (g i j)^2
      let D := max 0 ((n : ℝ) - ∑ i, W i)
      let P := ∑ i, ∑ j, max 0 (g i j)
      let F := fun i => Finset.univ.filter (fun j => g i j < -(3:ℝ)/4)
      (∑ i, ((F i).card : ℝ)) + 7*P + 4*D ≥ (n : ℝ)) := by
  classical
  intro n g hg ht W D P F
  have point (i j : Fin n) :
      4 * g i j ^ 2 + 3 * g i j ≤
      (if g i j < -(3:ℝ)/4 then 1 else 0) + 7 * max 0 (g i j) := by
    obtain ⟨hl, hu⟩ := hg i j
    split_ifs with h
    · rw [max_eq_left (by linarith : g i j ≤ 0)]
      nlinarith [mul_nonneg (show 0 ≤ g i j + 1 by linarith)
        (show 0 ≤ 1 - 4 * g i j by linarith)]
    · rcases le_total (g i j) 0 with hs | hs
      · rw [max_eq_left hs]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (show 0 ≤ 4 * g i j + 3 by linarith)]
      · rw [max_eq_right hs]
        nlinarith [mul_nonneg hs (sub_nonneg.mpr hu)]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one] at total
  have hd : (n : ℝ) - ∑ i, W i ≤ D := le_max_right _ _
  change 4 * (∑ i, W i) + 3 * (∑ i, ∑ j, g i j) ≤
    (∑ i, ((F i).card : ℝ)) + 7 * P at total
  linarith
