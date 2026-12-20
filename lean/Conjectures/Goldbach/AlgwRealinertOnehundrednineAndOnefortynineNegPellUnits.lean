import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.AlgwRealinertOnehundrednineAndOnefortynineNegPellUnits : (by
  classical
  exact
    let R109 := QuadraticAlgebra ℤ 27 1
    let R149 := QuadraticAlgebra ℤ 37 1
    let nm109 (z : R109) : ℤ := z.re ^ 2 + z.re * z.im - 27 * z.im ^ 2
    let nm149 (z : R149) : ℤ := z.re ^ 2 + z.re * z.im - 37 * z.im ^ 2
    (nm109 ⟨118, 25⟩ = -1 ∧ (⟨118, 25⟩ : R109) * ⟨-143, 25⟩ = 1) ∧
    (nm149 ⟨28, 5⟩ = -1 ∧ (⟨28, 5⟩ : R149) * ⟨-33, 5⟩ = 1) ∧
    (∀ z : R109, ¬ (Even z.re ∧ Even z.im) ↔ Odd (nm109 z))) := by
  dsimp
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  · rfl
  · rfl
  · intro z
    rw [Int.even_iff, Int.even_iff, Int.odd_iff, pow_two, pow_two,
      Int.sub_emod, Int.add_emod (z.re*z.re) (z.re*z.im), Int.mul_emod z.re z.re, Int.mul_emod z.re z.im,
      Int.mul_emod 27, Int.mul_emod z.im z.im]
    rcases (show z.re % 2 = 0 ∨ z.re % 2 = 1 by omega) with hx|hx <;>
      rcases (show z.im % 2 = 0 ∨ z.im % 2 = 1 by omega) with hy|hy <;>
      rw [hx,hy] <;> decide
