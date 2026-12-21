import Mathlib

theorem Conjectures.Goldbach.RoughAlternatingSubsetBound : (by
  classical
  exact ∀ (P : Finset ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) (s C : ℝ),
    P.Nonempty → (∀ t : ℝ, 0 ≤ f t ∧ f t ≤ C) →
    |∑ I ∈ P.powerset, (-1:ℝ)^I.card * f (s - 2 * ∑ i ∈ I, w i)| ≤
      (2:ℝ)^(P.card-1) * C) := by
  classical
  intro P w f s C hP hf
  have h0 : ∑ I ∈ P.powerset, (-1:ℝ)^I.card = 0 := by
    have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty hP
    have h2 : ((∑ m ∈ P.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) = 0 := by rw [h]; simp
    push_cast at h2
    exact h2
  have h1 : ∑ I ∈ P.powerset, (-1:ℝ)^I.card * f (s - 2 * ∑ i ∈ I, w i)
      = ∑ I ∈ P.powerset, (-1:ℝ)^I.card * (f (s - 2 * ∑ i ∈ I, w i) - C/2) := by
    have h3 : ∑ I ∈ P.powerset, (-1:ℝ)^I.card * (f (s - 2 * ∑ i ∈ I, w i) - C/2)
        = ∑ I ∈ P.powerset, (-1:ℝ)^I.card * f (s - 2 * ∑ i ∈ I, w i)
          - (C/2) * ∑ I ∈ P.powerset, (-1:ℝ)^I.card := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro I _
      ring
    rw [h3, h0]; ring
  rw [h1]
  obtain ⟨n, hn⟩ : ∃ n, P.card = n + 1 := ⟨P.card - 1, by have := hP.card_pos; omega⟩
  calc |∑ I ∈ P.powerset, (-1:ℝ)^I.card * (f (s - 2 * ∑ i ∈ I, w i) - C/2)|
      ≤ ∑ I ∈ P.powerset, |(-1:ℝ)^I.card * (f (s - 2 * ∑ i ∈ I, w i) - C/2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ P.powerset, C/2 := by
      apply Finset.sum_le_sum
      intro I _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
      have h4 := hf (s - 2 * ∑ i ∈ I, w i)
      constructor <;> linarith [h4.1, h4.2]
    _ = (2:ℝ)^(P.card-1) * C := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, hn, Nat.add_sub_cancel]
      push_cast
      ring
