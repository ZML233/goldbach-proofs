import Mathlib

theorem Conjectures.Goldbach.LiurmtCriticalLayerWindow : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    ∀ t : ℝ, 2/3 ≤ t → t ≤ 4/3 → H t = -S N * D t) := by
  intro N _ _ W _ hW S J D H t ht _
  have hJ (y : ℝ) (hy : (2:ℝ)/3 ≤ y) : J y = 0 := by
    change (∫ x : ℝ, W (x+y) * W x) = 0
    have hi : (fun x : ℝ => W (x+y) * W x) = fun _ => 0 := by
      funext x
      by_cases hx : x ≤ 1/3
      · rw [hW x (.inl hx), mul_zero]
      · rw [hW (x+y) (.inr (by linarith)), zero_mul]
    rw [hi]
    simp
  have hD (y : ℝ) (hy : (4:ℝ)/3 ≤ y) : D y = 0 := by
    change (∫ x : ℝ, W (y-x) * W x) = 0
    have hi : (fun x : ℝ => W (y-x) * W x) = fun _ => 0 := by
      funext x
      by_cases hx : (2:ℝ)/3 ≤ x
      · rw [hW x (.inr hx), mul_zero]
      · rw [hW (y-x) (.inr (by linarith)), zero_mul]
    rw [hi]
    simp
  change (∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))) =
    -S N * D t
  rw [tsum_eq_single 0]
  · simp only [Nat.cast_zero, zero_add, one_mul, hJ t ht, mul_zero, zero_sub]
    ring
  · intro j hj
    have hj' : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hyt : (4:ℝ)/3 ≤ ((j:ℝ)+1)*t := by
      calc
        (4:ℝ)/3 = 2*((2:ℝ)/3) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) ht (by norm_num) (by linarith)
    rw [hJ _ (by linarith), hD _ hyt, mul_zero, sub_self, mul_zero]
