import Mathlib

theorem Conjectures.CenterManuscripts.ElliottProgressionBound : (
by
  classical
  exact ∀ (N h l : ℕ) (b : ℤ) (f g : ℕ → ℂ), 0<l → (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖g n‖ ≤ 1) → ‖∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (l:ℤ) ∣ (n:ℤ)-b), f n * g (n+h)‖ ≤ (N:ℝ)) := by
  classical
  intro N h l b f g hl hf hg
  let S := (Finset.Icc 1 N).filter (fun n : ℕ => (l : ℤ) ∣ (n : ℤ) - b)
  change ‖∑ n ∈ S, f n * g (n + h)‖ ≤ (N : ℝ)
  calc ‖∑ n ∈ S, f n * g (n + h)‖ ≤ ∑ n ∈ S, ‖f n * g (n + h)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro n hn
        have hnI : n ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hn).1
        have hnpos : 0 < n := by
          have := (Finset.mem_Icc.mp hnI).1
          omega
        have hnhpos : 0 < n + h := by omega
        rw [norm_mul]
        calc ‖f n‖ * ‖g (n + h)‖ ≤ 1 * 1 := mul_le_mul (hf n hnpos) (hg (n + h) hnhpos) (norm_nonneg _) zero_le_one
          _ = 1 := by norm_num
    _ = (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (N : ℝ) := by
        have hcard : S.card ≤ N := by
          calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = N := by
              rw [Nat.card_Icc]
              omega
        exact_mod_cast hcard
