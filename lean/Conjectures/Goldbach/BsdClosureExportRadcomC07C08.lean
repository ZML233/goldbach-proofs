import Mathlib

theorem Conjectures.Goldbach.BsdClosureExportRadcomC07C08 : (by classical exact ∀ (p : Nat.Primes), 0 < Real.log p.val / p.val) := by
  intro p
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact div_pos (Real.log_pos hp) (lt_trans zero_lt_one hp)
