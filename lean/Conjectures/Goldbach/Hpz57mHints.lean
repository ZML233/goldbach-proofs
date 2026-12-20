import Mathlib

theorem Conjectures.Goldbach.Hpz57mHints : (by
  classical
  exact
    ∀ (M Y : Finset ℕ) (p b : ℕ → ℕ → ℝ) (K t : ℕ → ℝ) (h : ℝ),
      0 < h → (∀ i ∈ M, (∑ y ∈ Y, p i y) = 1) →
      (∀ i ∈ M, ∀ y ∈ Y, 0 ≤ p i y ∧ 0 ≤ b i y ∧ b i y ≤ 1) →
      (∀ y ∈ Y, 0 ≤ t y ∧ (∑ i ∈ M, (b i y)^2) ≤ K y) →
      let z := fun i => ∑ y ∈ Y, p i y * b i y
      ((M.filter (fun i => h ≤ z i)).card : ℝ) * h^2 +
        (∑ i ∈ M, ∑ y ∈ Y, p i y * (b i y - z i)^2) ≤
        ∑ y ∈ Y, (K y * t y + ∑ i ∈ M, max 0 (p i y - t y))) := by
  classical
  intro M Y p b K t h hh hp hpb hK z
  have threshold : ((M.filter (fun i => h ≤ z i)).card : ℝ) * h^2 ≤ ∑ i ∈ M, (z i)^2 := by
    calc
      _ = ∑ _i ∈ M.filter (fun i => h ≤ z i), h^2 := by simp
      _ ≤ ∑ i ∈ M.filter (fun i => h ≤ z i), (z i)^2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact pow_le_pow_left₀ hh.le (Finset.mem_filter.mp hi).2 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg (z i))
  have variance (i : ℕ) (hi : i ∈ M) :
      (z i)^2 + (∑ y ∈ Y, p i y * (b i y - z i)^2) = ∑ y ∈ Y, p i y * (b i y)^2 := by
    have linear : (∑ y ∈ Y, p i y * b i y) = z i := rfl
    have expand (y : ℕ) : p i y * (b i y - z i)^2 =
        p i y * (b i y)^2 - (p i y * b i y) * (2 * z i) + p i y * (z i)^2 := by ring
    simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hp i hi, linear]
    ring
  have column (y : ℕ) (hy : y ∈ Y) :
      (∑ i ∈ M, p i y * (b i y)^2) ≤ K y * t y + ∑ i ∈ M, max 0 (p i y - t y) := by
    calc
      _ ≤ ∑ i ∈ M, ((b i y)^2 * t y + max 0 (p i y - t y)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨_,hb,hb'⟩ := hpb i hi y hy
        have hsq : (b i y)^2 ≤ 1 := by nlinarith
        have hs := mul_le_mul_of_nonneg_right (le_max_right 0 (p i y - t y)) (sq_nonneg (b i y))
        have hm := mul_le_mul_of_nonneg_left hsq (le_max_left (0:ℝ) (p i y - t y))
        linarith only [hs, hm]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (hK y hy).2 (hK y hy).1) _
  refine (add_le_add_left threshold _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl variance, Finset.sum_comm]
  exact Finset.sum_le_sum column
