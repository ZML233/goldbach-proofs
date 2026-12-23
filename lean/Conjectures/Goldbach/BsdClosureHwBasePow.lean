import Mathlib

theorem Conjectures.Goldbach.BsdClosureHwBasePow : (by classical exact ∀ (p : Nat.Primes) (s : ℂ), ((p.val : ℂ) ^ (-s)) = Complex.exp ((Real.log p.val : ℂ) * -s)) := by
  intro p s
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp]
  congr 1
  rw [Complex.ofReal_log (by exact_mod_cast p.property.pos.le)]
  rfl
