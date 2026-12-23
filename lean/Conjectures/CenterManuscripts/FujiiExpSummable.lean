import Mathlib

theorem Conjectures.CenterManuscripts.FujiiExpSummable : (by
  classical
  exact ∀ x : ℝ, 0<x → Summable (fun n : ℕ => (fun n : ℕ => if n.Prime ∧ 2 < n then ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) else 0) n * Real.exp (-x*n))) := by
  intro x hx
  have hs : Summable (fun n : ℕ => Real.exp (-x * n)) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hx)
  apply hs.of_norm_bounded
  intro n
  have hc : |(if n.Prime ∧ 2 < n then ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) else 0)| ≤ 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four n]
    by_cases hp : n.Prime ∧ 2 < n <;> by_cases h₂ : n % 2 = 0 <;>
      by_cases h₄ : n % 4 = 1 <;> simp [hp, h₂, h₄]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (-x * n)))
