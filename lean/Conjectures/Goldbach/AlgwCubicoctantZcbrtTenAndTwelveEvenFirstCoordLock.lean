import Mathlib

theorem Conjectures.Goldbach.AlgwCubicoctantZcbrtTenAndTwelveEvenFirstCoordLock : (by
  classical
  exact
    let nm10 (a b c : ℤ) : ℤ := a ^ 3 + 10 * b ^ 3 + 100 * c ^ 3 - 30 * a * b * c
    let nm12 (a b c : ℤ) : ℤ := a ^ 3 + 12 * b ^ 3 + 144 * c ^ 3 - 36 * a * b * c
    (∀ a b c : ℤ, Odd (nm10 a b c) ↔ Odd a) ∧
    (∀ a b c : ℤ, Odd (nm12 a b c) ↔ Odd a) ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
      Odd (nm10 a₁ b₁ c₁) → Odd (nm10 a₂ b₂ c₂) → Even (a₁ + a₂))) := by
  intro nm10 nm12
  have hE : ∀ x : ℤ, Even x ↔ ((x : ZMod 2) = 0) := fun x => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    norm_cast
  have hO : ∀ x : ℤ, Odd x ↔ ((x : ZMod 2) ≠ 0) := fun x => by
    rw [← Int.not_even_iff_odd, hE]
  have o10 : ∀ a b c : ℤ, Odd (nm10 a b c) ↔ Odd a := by
    intro a b c
    rw [hO, hO]
    simp only [nm10]
    push_cast
    generalize (a : ZMod 2) = x
    generalize (b : ZMod 2) = y
    generalize (c : ZMod 2) = z
    revert x y z
    decide
  have o12 : ∀ a b c : ℤ, Odd (nm12 a b c) ↔ Odd a := by
    intro a b c
    rw [hO, hO]
    simp only [nm12]
    push_cast
    generalize (a : ZMod 2) = x
    generalize (b : ZMod 2) = y
    generalize (c : ZMod 2) = z
    revert x y z
    decide
  refine ⟨o10, o12, ?_⟩
  intro a₁ b₁ c₁ a₂ b₂ c₂ h1 h2
  exact ((o10 _ _ _).mp h1).add_odd ((o10 _ _ _).mp h2)
