import Mathlib

theorem Conjectures.Goldbach.AlgwRealinertSeventysevenAndNinetythreeNarrowGapFfour : (by
  classical
  exact
    let R77 := QuadraticAlgebra ℤ 19 1
    let R93 := QuadraticAlgebra ℤ 23 1
    let nm77 (z : R77) : ℤ := z.re ^ 2 + z.re * z.im - 19 * z.im ^ 2
    let nm93 (z : R93) : ℤ := z.re ^ 2 + z.re * z.im - 23 * z.im ^ 2
    (∀ z : R77, nm77 z ≠ -1 ∧ nm77 z ≠ 2 ∧ nm77 z ≠ -2) ∧
    (nm77 ⟨4, 1⟩ = 1 ∧ (⟨4, 1⟩ : R77) * ⟨5, -1⟩ = 1) ∧
    (∀ z : R93, nm93 z ≠ -1 ∧ nm93 z ≠ 2 ∧ nm93 z ≠ -2) ∧
    (∀ z : R77, ¬ (Even z.re ∧ Even z.im) ↔ Odd (nm77 z))) := by
  have hmod_ne : ∀ (m : ℕ) (c d k x y : ℤ), (∀ u : ZMod m, u ^ 2 ≠ (d : ZMod m)) →
      (2 * x + y) ^ 2 = k * (m : ℤ) * y ^ 2 + c → (c : ZMod m) = (d : ZMod m) → False := by
    intro m c d k x y hnr h hcd
    have hc := congr_arg (fun t : ℤ => (t : ZMod m)) h
    push_cast at hc
    rw [ZMod.natCast_self, mul_zero, zero_mul, zero_add, hcd] at hc
    exact hnr _ hc
  have hsq7_3 : ∀ u : ZMod 7, u ^ 2 ≠ (3 : ℤ) := by decide
  have hsq7_6 : ∀ u : ZMod 7, u ^ 2 ≠ (6 : ℤ) := by decide
  have hsq11_8 : ∀ u : ZMod 11, u ^ 2 ≠ (8 : ℤ) := by decide
  have hsq3_2 : ∀ u : ZMod 3, u ^ 2 ≠ (2 : ℤ) := by decide
  have hsq31_23 : ∀ u : ZMod 31, u ^ 2 ≠ (23 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hmod_ne 7 (-4) 3 11 z.re z.im hsq7_3 (by dsimp only at h; linear_combination 4 * h) (by decide)
    · intro h
      exact hmod_ne 11 8 8 7 z.re z.im hsq11_8 (by dsimp only at h; linear_combination 4 * h) (by decide)
    · intro h
      exact hmod_ne 7 (-8) 6 11 z.re z.im hsq7_6 (by dsimp only at h; linear_combination 4 * h) (by decide)
  · refine ⟨by norm_num, ?_⟩
    ext <;> norm_num
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hmod_ne 3 (-4) 2 31 z.re z.im hsq3_2 (by dsimp only at h; linear_combination 4 * h) (by decide)
    · intro h
      exact hmod_ne 3 8 2 31 z.re z.im hsq3_2 (by dsimp only at h; linear_combination 4 * h) (by decide)
    · intro h
      exact hmod_ne 31 (-8) 23 3 z.re z.im hsq31_23 (by dsimp only at h; linear_combination 4 * h) (by decide)
  · intro z
    dsimp only
    rw [Int.even_iff, Int.even_iff, Int.odd_iff]
    have hre := Int.emod_two_eq_zero_or_one z.re
    have him := Int.emod_two_eq_zero_or_one z.im
    have hmod : (z.re ^ 2 + z.re * z.im - 19 * z.im ^ 2) % 2 =
        ((z.re % 2) ^ 2 + (z.re % 2) * (z.im % 2) - 19 * (z.im % 2) ^ 2) % 2 := by
      simp [sq, Int.sub_emod, Int.add_emod, Int.mul_emod]
    rcases hre with hre | hre <;> rcases him with him | him <;>
      rw [hmod, hre, him] <;> norm_num
