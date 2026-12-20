import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.AlgwImaginertHeegnerSixtysevenAndEulerOnesixtythreeFfour : (by
  classical
  exact
    let R67 := QuadraticAlgebra ℤ (-17) 1
    let R163 := QuadraticAlgebra ℤ (-41) 1
    let nm67 (z : R67) : ℤ := z.re ^ 2 + z.re * z.im + 17 * z.im ^ 2
    let nm163 (z : R163) : ℤ := z.re ^ 2 + z.re * z.im + 41 * z.im ^ 2
    (∀ z : R67, z.im ≠ 0 → 17 ≤ nm67 z) ∧
    (∀ z : R163, z.im ≠ 0 → 41 ≤ nm163 z) ∧
    (∀ z : R163, ¬ (Even z.re ∧ Even z.im) ↔ Odd (nm163 z)) ∧
    (∀ u v : ℤ, ∃ a₁ b₁ a₂ b₂ : ℤ,
      ¬ (Even a₁ ∧ Even b₁) ∧ ¬ (Even a₂ ∧ Even b₂) ∧ a₁ + a₂ = u ∧ b₁ + b₂ = v)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have h : (1 : ℤ) ≤ z.im ^ 2 := by
      rcases lt_or_gt_of_ne hz with h|h
      · nlinarith
      · nlinarith
    have : 67 ≤ 4 * (z.re ^ 2 + z.re * z.im + 17 * z.im ^ 2) := by
      nlinarith [sq_nonneg (2*z.re+z.im)]
    omega
  · intro z hz
    have h : (1 : ℤ) ≤ z.im ^ 2 := by
      rcases lt_or_gt_of_ne hz with h|h
      · nlinarith
      · nlinarith
    have : 163 ≤ 4 * (z.re ^ 2 + z.re * z.im + 41 * z.im ^ 2) := by
      nlinarith [sq_nonneg (2*z.re+z.im)]
    omega
  · intro z
    rw [Int.even_iff, Int.even_iff, Int.odd_iff, pow_two, pow_two,
      Int.add_emod, Int.add_emod (z.re*z.re) (z.re*z.im), Int.mul_emod z.re z.re, Int.mul_emod z.re z.im,
      Int.mul_emod 41, Int.mul_emod z.im z.im]
    rcases (show z.re % 2 = 0 ∨ z.re % 2 = 1 by omega) with hx|hx <;>
      rcases (show z.im % 2 = 0 ∨ z.im % 2 = 1 by omega) with hy|hy <;>
      rw [hx,hy] <;> decide
  · intro u v
    by_cases hu : u % 2 = 0
    · refine ⟨1,0,u-1,v,?_⟩
      simp only [Int.even_iff]
      omega
    · refine ⟨0,1,u,v-1,?_⟩
      simp only [Int.even_iff]
      omega
