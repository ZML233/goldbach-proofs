import Mathlib

theorem Conjectures.Goldbach.LiurmtThirdLayerRecovery : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    S (2*N) = S N → ∀ t : ℝ, 1/3 ≤ t → t ≤ 4/9 →
      H t - H (2*t) = -S (3*N) * D (3*t)) := by
  intro N _ _ W _ hW S J D H eq t ht ht'

  have j (y : ℝ) (hy : 1/3 ≤ y) : J y = 0 := by
    have : (fun x : ℝ => W (x+y) * W x) = fun _ => 0 := by
      funext x
      by_cases h : x ≤ 1/3
      · rw [hW x (Or.inl h),mul_zero]
      rw [hW (x+y) (Or.inr (by linarith)),zero_mul]
    simp [J,this]
  have d (y : ℝ) (hy : y ≤ 2/3 ∨ 4/3 ≤ y) : D y = 0 := by
    have : (fun x : ℝ => W (y-x) * W x) = fun _ => 0 := by
      funext x
      by_cases h : x ≤ 1/3 ∨ 2/3 ≤ x
      · rw [hW x h,mul_zero]
      push Not at h
      rw [hW (y-x) (by rcases hy with a|a; left; linarith; right; linarith),zero_mul]
    simp [D,this]
  have edge (y : ℝ) (hy : 2/3 ≤ y) : H y = -S N * D y := by
    unfold H
    rw [tsum_eq_single 0]
    · simp [j y (by linarith)]
    intro b nb
    have l : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have a : 4/3 ≤ ((b:ℝ)+1)*y := by nlinarith
    simp [d _ (Or.inr a),j (((b:ℝ)+1)*y) (by linarith)]

  rw [edge (2*t) (by linarith)]
  unfold H
  rw [tsum_eq_sum (s := Finset.range 3)]
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
    norm_num [j t ht,d t (Or.inl (by linarith)),j (2*t) (by linarith),j (3*t) (by linarith),eq]
    <;> ring
  intro i ni
  simp at ni
  have l : (3:ℝ) ≤ i := by exact_mod_cast ni
  have a : 4/3 ≤ ((i:ℝ)+1)*t := by nlinarith
  simp [d _ (Or.inr a),j (((i:ℝ)+1)*t) (by linarith)]
