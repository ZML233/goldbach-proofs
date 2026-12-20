import Mathlib

private lemma weighted_sq_sum_le {α : Type*} (s : Finset α) (w b : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * b i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ k ∈ s, w i * w k * (b i - b k) ^ 2 := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg (mul_nonneg (hw i hi) (hw k hk)) (sq_nonneg _)
  have hexpand :
      (∑ i ∈ s, ∑ k ∈ s, w i * w k * (b i - b k) ^ 2) =
        2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (b i) ^ 2) - (∑ i ∈ s, w i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s,
        (∑ k ∈ s, w i * w k * (b i - b k) ^ 2) =
          w i * (b i) ^ 2 * (∑ k ∈ s, w k) -
          2 * (w i * b i) * (∑ k ∈ s, w k * b k) +
          w i * (∑ k ∈ s, w k * (b k) ^ 2) := by
      intro i _
      have hterm : ∀ k ∈ s,
          w i * w k * (b i - b k) ^ 2 =
            (w i * (b i) ^ 2 * w k - 2 * (w i * b i) * (w k * b k)) +
            w i * (w k * (b k) ^ 2) := by
        intro k _
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : (∑ i ∈ s, 2 * (w i * b i)) = 2 * ∑ i ∈ s, w i * b i := by
      rw [← Finset.mul_sum]
    rw [h2]
    ring
  linarith

theorem Conjectures.Goldbach.Hpz63sDiscord : (by
  classical
  exact
    ∀ (n m : ℕ) (x : Fin n → Fin m → ℝ) (w : Fin n → ℝ),
      0 < m → (∀ i, 0 ≤ w i) →
      let a := fun i => (∑ j, x i j) / (m : ℝ)
      let B := Finset.univ.filter (fun i => ¬ ∀ j, 0 < x i j)
      (m : ℝ) * (max 0 (∑ i ∈ B, w i * a i))^2 ≤
        ((m : ℝ) - 1) * (∑ i ∈ B, w i) *
          (∑ i, w i * ∑ j, (x i j - a i)^2)) := by
  classical
  intro n m x w hm hw a B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hrow : ∀ i ∈ B,
      (m : ℝ) * (max 0 (a i)) ^ 2 ≤ ((m : ℝ) - 1) * ∑ j : Fin m, (x i j - a i) ^ 2 := by
    intro i hi
    have hnot : ¬ ∀ j : Fin m, 0 < x i j := (Finset.mem_filter.mp hi).2
    rcases not_forall.mp hnot with ⟨j₀, hj₀'⟩
    have hj₀ : x i j₀ ≤ 0 := le_of_not_gt hj₀'
    set d : Fin m → ℝ := fun j => x i j - a i
    have hsum_d : (∑ j : Fin m, d j) = 0 := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, a]
      field_simp [hm_ne]
      ring
    set s : Finset (Fin m) := Finset.univ.erase j₀
    have hsplit_d : d j₀ + ∑ j ∈ s, d j = 0 := by
      rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₀)]
      exact hsum_d
    have hsum_s : (∑ j ∈ s, d j) = - d j₀ := by linarith
    have hcard_s : (s.card : ℝ) = (m : ℝ) - 1 := by
      have hc : s.card = m - 1 := by
        simp [s, Finset.card_erase_of_mem (Finset.mem_univ j₀)]
      rw [hc, Nat.cast_sub hm, Nat.cast_one]
    have hcs_s := weighted_sq_sum_le s (fun _ => (1 : ℝ)) d (fun _ _ => zero_le_one)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_s
    rw [hsum_s, hcard_s] at hcs_s
    have hsplit_sq : (d j₀) ^ 2 + ∑ j ∈ s, (d j) ^ 2 = ∑ j : Fin m, (d j) ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun j => (d j) ^ 2) (Finset.mem_univ j₀)
    have hdj₀_sq : (m : ℝ) * (d j₀) ^ 2 ≤ ((m : ℝ) - 1) * ∑ j : Fin m, (d j) ^ 2 := by
      rw [← hsplit_sq]
      nlinarith
    have hmax_le : (max 0 (a i)) ^ 2 ≤ (d j₀) ^ 2 := by
      have hd0 : d j₀ = x i j₀ - a i := rfl
      by_cases ha : 0 ≤ a i
      · rw [max_eq_right ha]
        nlinarith
      · rw [max_eq_left (le_of_not_ge ha)]
        nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hmax_le (le_of_lt hm_pos)) hdj₀_sq
  have hB_w : 0 ≤ ∑ i ∈ B, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hsum_le : max 0 (∑ i ∈ B, w i * a i) ≤ ∑ i ∈ B, w i * max 0 (a i) := by
    refine max_le ?_ ?_
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (le_max_left _ _))
    · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i))
  have hsq_le : (max 0 (∑ i ∈ B, w i * a i)) ^ 2 ≤ (∑ i ∈ B, w i * max 0 (a i)) ^ 2 := by
    have h0 : 0 ≤ max 0 (∑ i ∈ B, w i * a i) := le_max_left _ _
    nlinarith
  have hcs_B := weighted_sq_sum_le B w (fun i => max 0 (a i)) (fun i _ => hw i)
  have hsum_sub :
      (∑ i ∈ B, w i * ∑ j : Fin m, (x i j - a i) ^ 2) ≤
        ∑ i : Fin n, w i * ∑ j : Fin m, (x i j - a i) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) ?_
    intro i _ _
    exact mul_nonneg (hw i) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  calc
    (m : ℝ) * (max 0 (∑ i ∈ B, w i * a i)) ^ 2
        ≤ (m : ℝ) * (∑ i ∈ B, w i * max 0 (a i)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (le_of_lt hm_pos)
    _ ≤ (m : ℝ) * ((∑ i ∈ B, w i) * ∑ i ∈ B, w i * (max 0 (a i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_B (le_of_lt hm_pos)
    _ = (∑ i ∈ B, w i) * ∑ i ∈ B, w i * ((m : ℝ) * (max 0 (a i)) ^ 2) := by
          have hmul : ∀ i ∈ B, (m : ℝ) * (w i * (max 0 (a i)) ^ 2) = w i * ((m : ℝ) * (max 0 (a i)) ^ 2) := by
            intro i _
            ring
          rw [← mul_assoc, mul_comm (m : ℝ) (∑ i ∈ B, w i), mul_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl hmul
    _ ≤ (∑ i ∈ B, w i) * ∑ i ∈ B, w i * (((m : ℝ) - 1) * ∑ j : Fin m, (x i j - a i) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hB_w
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left (hrow i hi) (hw i)
    _ = ((m : ℝ) - 1) * (∑ i ∈ B, w i) * ∑ i ∈ B, w i * ∑ j : Fin m, (x i j - a i) ^ 2 := by
          have : ∀ i ∈ B, w i * (((m : ℝ) - 1) * ∑ j : Fin m, (x i j - a i) ^ 2) =
              ((m : ℝ) - 1) * (w i * ∑ j : Fin m, (x i j - a i) ^ 2) := by
            intro i _
            ring
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
          ring
    _ ≤ ((m : ℝ) - 1) * (∑ i ∈ B, w i) * ∑ i : Fin n, w i * ∑ j : Fin m, (x i j - a i) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsum_sub (mul_nonneg hm1_nonneg hB_w)
