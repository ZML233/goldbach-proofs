import Mathlib

theorem Conjectures.Goldbach.RoughWeightedEndpointBoxes : (by
  classical
  exact ∀ (A T : Finset ℕ) (k : ℕ → ℕ) (i : (a : ℕ) → Fin (k a) → ℕ)
      (P : ℕ → Finset ℕ) (v c : ℕ → ℝ) (b : ℕ) (U L : ℝ),
    1 ≤ U → 1 ≤ L →
    (∀ a ∈ A, 3 ≤ k a ∧ 0 ≤ c a ∧
      (∑ j : Fin (k a), (i a j + 1)) ≤ b ∧
      (∀ j : Fin (k a), L * ((P (i a j)).card : ℝ) ≤ U ^ (i a j + 1))) →
    (∀ n ∈ T, 0 < v n →
      ∃ a ∈ A, v n ≤ c a ∧ ∃ p : Fin (k a) → ℕ,
        (∀ j, p j ∈ P (i a j)) ∧ n = ∏ j, p j) →
    L ^ 3 * (∑ n ∈ T, v n) ≤ U ^ b * (∑ a ∈ A, c a)) := by
  classical
  intro A T k i P v c b U L hU hL hA hT
  let Z (a : ℕ) := Fintype.piFinset (fun j : Fin (k a) => P (i a j))
  let W (a : ℕ) := (Z a).image (fun p => ∏ j, p j)
  have hL0 : 0 ≤ L := by linarith
  have hc : ∀ a ∈ A, 0 ≤ c a := fun a ha => (hA a ha).2.1
  have hsize : ∀ a ∈ A, L^3 * ((W a).card : ℝ) ≤ U^b := by
    intro a ha
    obtain ⟨hk, _, hb, hP⟩ := hA a ha
    calc
      _ ≤ L^(k a) * ((Z a).card : ℝ) := by
        apply mul_le_mul (pow_le_pow_right₀ hL hk) _ (by positivity) (by positivity)
        exact_mod_cast (show (W a).card ≤ (Z a).card from Finset.card_image_le)
      _ = ∏ j : Fin (k a), (L * ((P (i a j)).card : ℝ)) := by
        simp [Z, Fintype.card_piFinset, Finset.prod_mul_distrib]
      _ ≤ ∏ j : Fin (k a), U^(i a j + 1) :=
        Finset.prod_le_prod₀ (fun j _ => mul_nonneg hL0 (Nat.cast_nonneg _)) (fun j _ => hP j)
      _ = U^(∑ j : Fin (k a), (i a j + 1)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hU hb
  have hcover : ∀ n ∈ T, v n ≤ ∑ a ∈ A, if n ∈ W a then c a else 0 := by
    intro n hn
    have h0 : ∀ a ∈ A, 0 ≤ if n ∈ W a then c a else 0 := by
      intro a ha
      split
      · exact hc a ha
      · exact le_rfl
    by_cases hv : 0 < v n
    · obtain ⟨a, ha, hv', p, hp, he⟩ := hT n hn hv
      have hn' : n ∈ W a := Finset.mem_image.mpr ⟨p, Fintype.mem_piFinset.mpr hp, he.symm⟩
      apply le_trans _ (Finset.single_le_sum h0 ha)
      rw [ite_eq_left hn']
      exact hv'
    · exact (le_of_not_gt hv).trans (Finset.sum_nonneg h0)
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcover) (pow_nonneg hL0 3))
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hsub : T.filter (fun n => n ∈ W a) ⊆ W a := fun _ hn => (Finset.mem_filter.mp hn).2
  apply mul_le_mul_of_nonneg_right _ (hc a ha)
  apply le_trans _ (hsize a ha)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL0 3)
  exact_mod_cast Finset.card_le_card hsub
