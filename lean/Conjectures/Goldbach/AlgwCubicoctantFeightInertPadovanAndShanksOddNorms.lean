import Mathlib

theorem Conjectures.Goldbach.AlgwCubicoctantFeightInertPadovanAndShanksOddNorms : (by
  classical
  exact
    let nmPad (a b c : ℤ) : ℤ :=
      a ^ 3 + 2 * a ^ 2 * c - a * b ^ 2 - 3 * a * b * c + a * c ^ 2 + b ^ 3 - b * c ^ 2 + c ^ 3
    let nmShk (a b c : ℤ) : ℤ :=
      a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c +
      6 * a * c ^ 2 + b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3
    (∀ a b c : ℤ, ¬ (Even a ∧ Even b ∧ Even c) ↔ Odd (nmPad a b c)) ∧
    (∀ a b c : ℤ, ¬ (Even a ∧ Even b ∧ Even c) ↔ Odd (nmShk a b c)) ∧
    (∀ u v w : ℤ, ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
      Odd (nmPad a₁ b₁ c₁) ∧ Odd (nmPad a₂ b₂ c₂) ∧
      a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w)) := by
  intro nmPad nmShk
  have hE : ∀ x : ℤ, Even x ↔ ((x : ZMod 2) = 0) := fun x => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    norm_cast
  have hO : ∀ x : ℤ, Odd x ↔ ((x : ZMod 2) ≠ 0) := fun x => by
    rw [← Int.not_even_iff_odd, hE]
  have oP : ∀ a b c : ℤ, ¬ (Even a ∧ Even b ∧ Even c) ↔ Odd (nmPad a b c) := by
    intro a b c
    rw [hO, hE, hE, hE]
    simp only [nmPad]
    push_cast
    generalize (a : ZMod 2) = x
    generalize (b : ZMod 2) = y
    generalize (c : ZMod 2) = z
    revert x y z
    decide
  have oS : ∀ a b c : ℤ, ¬ (Even a ∧ Even b ∧ Even c) ↔ Odd (nmShk a b c) := by
    intro a b c
    rw [hO, hE, hE, hE]
    simp only [nmShk]
    push_cast
    generalize (a : ZMod 2) = x
    generalize (b : ZMod 2) = y
    generalize (c : ZMod 2) = z
    revert x y z
    decide
  refine ⟨oP, oS, ?_⟩
  intro u v w
  rcases Int.even_or_odd u with hu | hu
  · refine ⟨1, 0, 0, u - 1, v, w, (oP _ _ _).mp ?_, (oP _ _ _).mp ?_, by ring, by ring, by ring⟩
    · rintro ⟨h, -, -⟩
      exact (Int.not_even_iff_odd.mpr odd_one) h
    · rintro ⟨h, -, -⟩
      exact (Int.not_even_iff_odd.mpr (hu.sub_odd odd_one)) h
  · refine ⟨0, 1, 0, u, v - 1, w, (oP _ _ _).mp ?_, (oP _ _ _).mp ?_, by ring, by ring, by ring⟩
    · rintro ⟨-, h, -⟩
      exact (Int.not_even_iff_odd.mpr odd_one) h
    · rintro ⟨h, -, -⟩
      exact (Int.not_even_iff_odd.mpr hu) h
