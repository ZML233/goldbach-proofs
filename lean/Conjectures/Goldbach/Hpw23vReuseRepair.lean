import Mathlib

theorem Conjectures.Goldbach.Hpw23vReuseRepair : (by
  classical
  exact
    ∀ (Q : Finset ℕ) (D : Finset (Finset ℕ)), (∀ A ∈ D, A ⊆ Q) →

      (∀ A ∈ D, A.Nonempty) →
      ∀ (w : ℕ → ℚ) (m : ℕ), (∀ i ∈ Q, 0 ≤ w i) → (∑ i ∈ Q, w i) = 1 →
      ∃ S ⊆ Q, (∀ A ∈ D, ∃ i ∈ A, i ∈ S) ∧
        (S.card : ℚ) ≤ (m : ℚ) + ∑ A ∈ D, (∑ i ∈ Q \ A, w i)^m) := by
  classical
  intro Q D hsub hne w m hw hw1
  induction m generalizing D with
  | zero =>
    let S : Finset ℕ := D.attach.image (fun A => Classical.choose (hne A.1 A.2))
    refine ⟨S, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨A, _, rfl⟩
      exact hsub A.1 A.2 (Classical.choose_spec (hne A.1 A.2))
    · intro A hA
      refine ⟨Classical.choose (hne A hA), Classical.choose_spec (hne A hA), ?_⟩
      exact Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach D ⟨A, hA⟩, rfl⟩
    · have hcard : S.card ≤ D.card := by
        calc S.card
            ≤ D.attach.card := Finset.card_image_le
          _ = D.card := Finset.card_attach
      have hsum0 : (∑ A ∈ D, (∑ i ∈ Q \ A, w i) ^ 0) = (D.card : ℚ) := by
        simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum0]
      have hcardq : (S.card : ℚ) ≤ (D.card : ℚ) := Nat.cast_le.mpr hcard
      linarith
  | succ m ih =>
    let rem : ℕ → Finset (Finset ℕ) := fun i => D.filter (fun A => i ∉ A)
    let Φ : ℕ → ℚ := fun i => ∑ A ∈ rem i, (∑ j ∈ Q \ A, w j) ^ m
    let P : ℚ := ∑ A ∈ D, (∑ j ∈ Q \ A, w j) ^ (m + 1)
    have havg : ∑ i ∈ Q, w i * Φ i = P := by
      have h1 : ∀ i ∈ Q, w i * Φ i =
          ∑ A ∈ D, if i ∉ A then w i * (∑ j ∈ Q \ A, w j) ^ m else 0 := by
        intro i _
        dsimp only [Φ, rem]
        rw [Finset.mul_sum, Finset.sum_filter]
      calc ∑ i ∈ Q, w i * Φ i
          = ∑ i ∈ Q, ∑ A ∈ D, if i ∉ A then w i * (∑ j ∈ Q \ A, w j) ^ m else 0 :=
              Finset.sum_congr rfl h1
        _ = ∑ A ∈ D, ∑ i ∈ Q, if i ∉ A then w i * (∑ j ∈ Q \ A, w j) ^ m else 0 :=
              Finset.sum_comm
        _ = ∑ A ∈ D, (∑ j ∈ Q \ A, w j) ^ (m + 1) := by
              apply Finset.sum_congr rfl
              intro A _
              have hfilt : Q.filter (fun i => i ∉ A) = Q \ A := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_sdiff]
              rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← pow_succ']
    have hex_pos : ∃ i ∈ Q, 0 < w i := by
      by_contra h
      have h0 : ∀ i ∈ Q, w i = 0 := by
        intro i hi
        have hle : w i ≤ 0 := by
          by_contra hgt
          exact h ⟨i, hi, lt_of_not_ge hgt⟩
        exact le_antisymm hle (hw i hi)
      have hsum0 : ∑ i ∈ Q, w i = 0 := Finset.sum_eq_zero h0
      linarith
    have hex_good : ∃ i ∈ Q, Φ i ≤ P := by
      by_contra h
      have hgt : ∀ i ∈ Q, P < Φ i := by
        intro i hi
        by_contra hle
        exact h ⟨i, hi, le_of_not_gt hle⟩
      rcases hex_pos with ⟨i₁, hi₁Q, hwi₁⟩
      have hlt : ∑ i ∈ Q, w i * P < ∑ i ∈ Q, w i * Φ i := by
        apply Finset.sum_lt_sum
        · intro i hi
          exact mul_le_mul_of_nonneg_left (le_of_lt (hgt i hi)) (hw i hi)
        · exact ⟨i₁, hi₁Q, mul_lt_mul_of_pos_left (hgt i₁ hi₁Q) hwi₁⟩
      have hmulP : ∑ i ∈ Q, w i * P = P := by
        rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    rcases hex_good with ⟨i₀, hi₀Q, hΦi₀⟩
    have hsub' : ∀ A ∈ rem i₀, A ⊆ Q := fun A hA => hsub A (Finset.mem_filter.mp hA).1
    have hne' : ∀ A ∈ rem i₀, A.Nonempty := fun A hA => hne A (Finset.mem_filter.mp hA).1
    rcases ih (rem i₀) hsub' hne' with ⟨S', hS'Q, hS'hit, hS'card⟩
    refine ⟨insert i₀ S', Finset.insert_subset hi₀Q hS'Q, ?_, ?_⟩
    · intro A hA
      by_cases hi₀A : i₀ ∈ A
      · exact ⟨i₀, hi₀A, Finset.mem_insert_self i₀ S'⟩
      · rcases hS'hit A (Finset.mem_filter.mpr ⟨hA, hi₀A⟩) with ⟨j, hjA, hjS'⟩
        exact ⟨j, hjA, Finset.mem_insert_of_mem hjS'⟩
    · have hcard : ((insert i₀ S').card : ℚ) ≤ (S'.card : ℚ) + 1 := by
        have hnat : (insert i₀ S').card ≤ S'.card + 1 := Finset.card_insert_le i₀ S'
        exact_mod_cast hnat
      have hm1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
      have hS'card' : (S'.card : ℚ) ≤ (m : ℚ) + Φ i₀ := hS'card
      linarith
