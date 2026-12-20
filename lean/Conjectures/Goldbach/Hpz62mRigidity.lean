import Mathlib

theorem Conjectures.Goldbach.Hpz62mRigidity : (by
  classical
  exact
    ∀ (n : ℕ) (x y p q : ℕ → ℚ) (b d e : ℚ), 2 ≤ n → 0 < d →
      let I := Finset.range n
      let L := I.erase 0
      let R := I.erase (n-1)
      let D := y (n-1) - x 0
      let G := ∑ i ∈ I, (y i - x i)
      (∀ i ∈ L, x 0 + d ≤ x i) → (∀ i ∈ R, y i + d ≤ y (n-1)) →
      (∀ i ∈ I, 0 ≤ p i ∧ p i ≤ b ∧ 0 ≤ q i ∧ q i ≤ b) →
      (∑ i ∈ I, p i) = 1 → (∑ i ∈ I, q i) = 1 →
      |∑ i ∈ I, (q i * y i - p i * x i)| ≤ e →
      d * ((∑ i ∈ L, (b - p i)) + ∑ i ∈ R, (b - q i)) ≤ b * (n * D - G) - D + e) := by
  classical
  intro n x y p q b d e hn hd I L R D G hx hy hb hp hq he
  have aux (a : ℕ) (ha : a ∈ I) (w f : ℕ → ℚ)
      (hf : f a = 0) (hw : ∀ i ∈ I, 0 ≤ w i)
      (h : ∀ i ∈ I.erase a, d ≤ f i) :
      d * (∑ i ∈ I.erase a, w i) ≤ ∑ i ∈ I, w i * f i := by
    rw [← Finset.sum_erase_add I (fun i => w i * f i) ha,
      hf, mul_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_left (h i hi)
      (hw i (Finset.mem_erase.mp hi).2)
  have h0 : 0 ∈ I := Finset.mem_range.mpr (by omega)
  have hn' : n - 1 ∈ I := Finset.mem_range.mpr (by omega)
  have hL := aux 0 h0 (fun i => b - p i) (fun i => x i - x 0)
    (sub_self _) (fun i hi => sub_nonneg.mpr (hb i hi).2.1)
    (by
      intro i hi
      exact le_sub_iff_add_le.mpr (by linarith [hx i hi]))
  have hR := aux (n - 1) hn' (fun i => b - q i)
    (fun i => y (n - 1) - y i)
    (sub_self _) (fun i hi => sub_nonneg.mpr (hb i hi).2.2.2)
    (by
      intro i hi
      exact le_sub_iff_add_le.mpr (by linarith [hy i hi]))
  have hc : I.card = n := Finset.card_range n
  have he' := (abs_le.mp he).2
  rw [mul_add]
  refine le_trans (add_le_add hL hR) ?_
  simp only [D, G, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul, hc, hp, hq] at he' ⊢
  linarith only [he']
