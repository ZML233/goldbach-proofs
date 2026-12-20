import Mathlib

theorem Conjectures.Goldbach.AlgwRealgenusNormTwoDichotomyThirtyfiveVsThirtyeightFiftyone : (by
  classical
  exact
    (∀ x y : ℤ, x ^ 2 - 35 * y ^ 2 ≠ 2 ∧ x ^ 2 - 35 * y ^ 2 ≠ -2) ∧
    (∀ x y : ℤ, x ^ 2 - 39 * y ^ 2 ≠ 2 ∧ x ^ 2 - 39 * y ^ 2 ≠ -2) ∧
    (∀ x y : ℤ, x ^ 2 - 42 * y ^ 2 ≠ 2 ∧ x ^ 2 - 42 * y ^ 2 ≠ -2) ∧
    ((6 : ℤ) ^ 2 - 38 * 1 ^ 2 = -2 ∧ (7 : ℤ) ^ 2 - 47 * 1 ^ 2 = 2 ∧ (7 : ℤ) ^ 2 - 51 * 1 ^ 2 = -2)) := by
  have hmod_ne : ∀ (m : ℕ) (c d k x y : ℤ), (∀ u : ZMod m, u ^ 2 ≠ (d : ZMod m)) →
      x ^ 2 = k * (m : ℤ) * y ^ 2 + c → (c : ZMod m) = (d : ZMod m) → False := by
    intro m c d k x y hnr h hcd
    have hc := congr_arg (fun t : ℤ => (t : ZMod m)) h
    push_cast at hc
    rw [ZMod.natCast_self, mul_zero, zero_mul, zero_add, hcd] at hc
    exact hnr _ hc
  have hsq5_2 : ∀ u : ZMod 5, u ^ 2 ≠ (2 : ℤ) := by decide
  have hsq5_3 : ∀ u : ZMod 5, u ^ 2 ≠ (3 : ℤ) := by decide
  have hsq13_2 : ∀ u : ZMod 13, u ^ 2 ≠ (2 : ℤ) := by decide
  have hsq13_11 : ∀ u : ZMod 13, u ^ 2 ≠ (11 : ℤ) := by decide
  have hsq3_2 : ∀ u : ZMod 3, u ^ 2 ≠ (2 : ℤ) := by decide
  have hsq7_5 : ∀ u : ZMod 7, u ^ 2 ≠ (5 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro x y
    exact ⟨fun h => hmod_ne 5 2 2 7 x y hsq5_2 (by linear_combination h) (by decide),
      fun h => hmod_ne 5 (-2) 3 7 x y hsq5_3 (by linear_combination h) (by decide)⟩
  · intro x y
    exact ⟨fun h => hmod_ne 13 2 2 3 x y hsq13_2 (by linear_combination h) (by decide),
      fun h => hmod_ne 13 (-2) 11 3 x y hsq13_11 (by linear_combination h) (by decide)⟩
  · intro x y
    exact ⟨fun h => hmod_ne 3 2 2 14 x y hsq3_2 (by linear_combination h) (by decide),
      fun h => hmod_ne 7 (-2) 5 6 x y hsq7_5 (by linear_combination h) (by decide)⟩
